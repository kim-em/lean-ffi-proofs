/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.BigTemp

/-!
# The boundary of the other threads' access at a paused acquisition

`OtherAccessible` leaves out the references a paused operation parks and
the results it has yet to commit (`GState.parkedHeld`, the
`incPending` entries): the other threads use their own references, not
a paused thread's. A multi-threaded box `a` (`0x40`) is the subject of
another thread's `lean_inc(a)`, paused after its guard (an
`acquire 0x40 1 (.parked 0x40)` in flight, one `incPending 0x40`), the
thread's own reference to `a` its lender.

- **Borrow only** (`borrow_not_other`): the box's count is that
  thread's reference and its pending result, nothing else. No step of
  another thread changes `a` but the paused acquisition's own
  (`PendStep`, its `commit`; `OtherStep.access` admits an operation's
  step on what it reaches, `GState.OpReach`), another thread's
  `lean_inc(a)` included: a thread that
  dereferences `a` here does so through a pointer lent across threads
  without an increment, a C/FFI pattern outside the claim
  (`docs/TRUST.md`, `OtherAccessible`). Compiled Lean shares across
  threads only through owned references and owning edges.
- **Its own reference** (`own_inc`): a second thread holds a reference
  of its own to `a`; its `lean_inc(a)` (count `-2` to `-3`) is an
  admitted `OtherStep`, beside the paused acquisition.
- **An owning edge** (`edge_accessible`): a second thread holds a forced
  thunk whose `m_value` is `a` (as `lean_task_get` and `lean_thunk_get`
  borrow the value from the object's slot): `a` is `OtherAccessible`
  through the slot, so the same increment is admitted by `access`.
- **What the acquisition exposes is no marking's** (`Discipline.pendPublic`):
  a marking that reserves the lender's node of an acquisition in
  flight, through a slot of a single-threaded object, is outside the
  discipline, though that object is not `OtherAccessible` (`exposed`):
  its one reference is parked.
-/

namespace LeanObjectModelTests.CrossBorrow

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.BigTempSticky (bx H V A setRc_H apart countWord H_only heldOf_ne heldOf_self)

def hf : Nat → Nat := fun _ => 0
abbrev Q : Nat → Prop := fun _ => False

/-- The bytes beside the box's count word: none. -/
def rd : ByteReader := fun _ => none

/-- The paused `lean_inc(a)`: its thread's own reference to `a` its lender. -/
def op : PendingOp := .acquire 0x40 1 (.parked 0x40)

theorem reach_false {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop}
    (h0 : ∀ r, ¬ roots r) {x : Nat} (h : OwnedReach H L P roots x) : False := by
  induction h with
  | root hr => exact h0 _ hr
  | edge _ _ _ _ ih => exact ih

/-! ## Borrow only -/

/-- `a` at count `-1`: the paused thread's reference, its result pending. -/
def b₀ : RunState :=
  ⟨⟨V (-1), setRcBytes rd (-1), heldOf [(0x40, 2)], [.incPending 0x40], [], [], [], [], [], [op]⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

example : b₀.g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx (-1))]) (hl := [(0x40, 2)]) (L := [.incPending 0x40])
    (by decide), fun _ h => by cases h⟩

/-- The box's references are the paused thread's: parked, and pending. -/
example :
    b₀.g.parkedHeld 0x40 + b₀.g.L.count (.incPending 0x40) = b₀.g.held 0x40 := by
  decide

theorem not_otherAccessible {x : Nat} : ¬ OtherAccessible hf b₀ x :=
  reach_false fun r hr => by
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · by_cases e : r = 0x40
      · subst e; exact absurd hr (by decide)
      · change _ < heldOf [(0x40, 2)] r at hr
        rw [heldOf_ne e] at hr; omega
    · have := H_only (-1) r (by rw [show H (-1) r = some o from ho]; rfl)
      subst this; cases ho; exact absurd h0 (by decide)

/-- **No step of another thread changes `a`** while its only references
are the paused thread's, but that thread's acquisition's own step
(`PendStep`: its `commit`): a `lean_inc(a)` by a thread that borrows
`a`'s pointer from it is outside the claim. -/
theorem borrow_not_other {c p : Nat → Nat} {s' : RunState}
    (h : OtherStep A [] Q hf c p b₀ s') (hs : s'.g.V.heap 0x40 ≠ b₀.g.V.heap 0x40) :
    PendStep A c p b₀.g s'.g := by
  rcases h.access 0x40 (.inl (.inl hs)) with h0 | ho | ⟨-, hd⟩ | ⟨-, hr⟩ | ⟨-, hp⟩ | ⟨hps, -⟩
  · cases h0
  · exact (not_otherAccessible ho).elim
  · exact (reach_false (fun r hr => List.not_mem_nil hr) hd).elim
  · exact (GState.not_reserved_nil rfl _ hr).elim
  · exact (reach_false (fun r hr => Nat.lt_irrefl 0 hr) hp).elim
  · exact hps

/-! ## Its own reference -/

/-- A second thread holds a reference of its own: count `-2`. -/
def o₀ : RunState :=
  ⟨⟨V (-2), setRcBytes rd (-2), heldOf [(0x40, 3)], [.incPending 0x40], [], [], [], [], [], [op]⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- After its `lean_inc(a)`: count `-3`. -/
def o₁ : RunState :=
  ⟨⟨V (-3), setRcBytes (setRcBytes rd (-2)) (-3), heldOf [(0x40, 4)], [.incPending 0x40], [], [],
    [], [], [], [op]⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

def pInc : Nat → Nat := fun q => if q = 0x40 then 1 else 0

theorem inv₁ : o₁.g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx (-3))]) (hl := [(0x40, 4)]) (L := [.incPending 0x40])
    (by decide), fun _ h => by cases h⟩

theorem only {x : Nat} (hx : o₀.g.Changed o₁.g x ∨ 0 < pInc x) :
    x = 0x40 := by
  by_cases e : x = 0x40
  · exact e
  rcases hx with (hx | ⟨o, ho, -⟩) | hx
  · exact absurd (H_only (-3) x (by
      cases h : H (-3) x with
      | some _ => rfl
      | none =>
        have h' : H (-2) x = none := by
          cases h2 : H (-2) x with
          | none => rfl
          | some _ => exact absurd (H_only (-2) x (by rw [h2]; rfl)) e
        exact absurd (by show H (-3) x = H (-2) x; rw [h, h']) hx)) e
  · exact absurd (H_only (-2) x (by rw [show H (-2) x = some o from ho]; rfl)) e
  · simp [pInc, e] at hx

/-- **The second thread's `lean_inc(a)` is another thread's step**: it
increments through its own reference, which `OtherAccessible` counts,
while the paused acquisition stays as it was. -/
theorem own_inc : OtherStep A [] Q hf (fun _ => 0) pInc o₀ o₁ := by
  have hI : IncRefN 0x40 1 (V (-2)) (setRcBytes rd (-2))
      (.ok (V (-3), setRcBytes (setRcBytes rd (-2)) (-3))) := by
    refine ⟨bx (-2), rfl, ?_, setRcBytes_writes _ _, ?_⟩
    · show V (-3) = { V (-2) with heap := (H (-2)).setRc 0x40 (incRefN (-2) 1) }
      rw [show incRefN (-2) 1 = -3 by decide, setRc_H]; rfl
    · show BytesAt _ _ (rcBytes (incRefN (-2) 1))
      rw [show incRefN (-2) 1 = -3 by decide]; exact setRcBytes_at _ _
  have hp := Prim.incRefN (A := A) (s := o₀.g) (fun h => by cases h) rfl (by unfold RcRange; decide)
    (countWord rd (-2) (by unfold RcRange; decide)) (fun _ _ _ => apart (-2)) (by decide) hI
  have hL : o₀.g.L ++ List.replicate (incSkipped (bx (-2)).1.rc 1) (.skippedInc 0x40) =
      [.incPending 0x40] := by decide
  rw [hL] at hp
  refine ⟨.prim ⟨hp, ?_, rfl, inv₁, rfl, rfl, rfl, rfl, rfl⟩, fun q => ?_, fun q => ?_, rfl,
    fun x hx => ?_, fun x o' y hx hy => ?_, fun x o ho hu _ => ?_,
    fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> exact h.elim), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => by simp [o₀, op, GState.writers, PendingOp.writer?] at hw, rfl, .inl rfl,
    fun op' hop y hy => ?_, fun _ _ => rfl⟩
  · funext q
    show heldOf [(0x40, 4)] q = heldOf [(0x40, 3)] q + pInc q - 0
    by_cases e : q = 0x40
    · subst e; decide
    · rw [heldOf_ne e, heldOf_ne e]; simp [pInc, e]
  · show 0 + 0 + 0 + 0 ≤ heldOf [(0x40, 3)] q; exact Nat.zero_le _
  · by_cases e : q = 0x40
    · subst e; decide
    · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      show 0 + 0 + 0 + 0 + (([op].map fun op => op.parked q).sum) +
        List.count (InFlight.incPending q) [.incPending 0x40] ≤ heldOf [(0x40, 3)] q
      simp [op, PendingOp.parked, Lender.parkedAt, e, Ne.symm e, heldOf_ne e]
  · -- the second thread's own reference is a root of `OtherAccessible`
    obtain rfl := only hx
    exact .inr (.inl (.root (.inl (by decide))))
  · obtain rfl := H_only (-3) x (by rw [show H (-3) x = some o' from hx]; rfl)
    cases hx; simp [bx, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields] at hy
  · obtain rfl := H_only (-2) x (by rw [show H (-2) x = some o from ho]; rfl)
    cases ho; exact absurd hu (by decide)
  · obtain rfl := H_only (-3) x (by rw [show H (-3) x = some o' from ho']; rfl)
    cases ho'; simp [bx, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt
  · simp only [o₀, List.mem_singleton] at hop; subst hop
    simp [op, PendingOp.keptAt, PendingOp.nodes, Lender.nodes] at hy

/-! ## An owning edge -/

/-- A forced thunk at `0x80` whose `m_value` is `a`, which a second
thread holds; `a` at count `-2`: the slot's reference and the paused
thread's, its result pending (the paused thread's reference, parked, and
its result are `held`'s two). -/
def th : Obj := (⟨-1, 24, 0, OpaqueKind.thunk.tag⟩, .sealed .thunk 24 [0x40, 0])

def e₀ : RunState :=
  ⟨⟨⟨.ofList [(0x40, bx (-2)), (0x80, th)], [], [(0x40, 16), (0x80, 24)]⟩, fun _ => none,
    heldOf [(0x40, 2), (0x80, 1)], [.incPending 0x40], [], [], [], [], [], [op]⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

example : e₀.g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx (-2)), (0x80, th)]) (hl := [(0x40, 2), (0x80, 1)])
    (L := [.incPending 0x40]) (by decide), fun _ h => by cases h⟩

/-- The thunk is forced: `lean_thunk_get` reads `a` from its `m_value`. -/
example : ThunkGetPre 0x80 e₀.g.V := ⟨_, 24, 0x40, 0, rfl, by decide⟩

/-- `a`'s own references are the paused thread's and the slot's: not a root. -/
example : ¬ (e₀.mine 0x40 + hf 0x40 + e₀.g.parkedHeld 0x40 + e₀.g.L.count (.incPending 0x40) <
    e₀.g.held 0x40) := by decide

/-- **`a` is reached through the thunk's `m_value`**, which the second
thread holds: a step of it on `a` passes `access`. -/
theorem edge_accessible : OtherAccessible hf e₀ 0x40 :=
  .edge (y := 0x80) (.root (.inl (show 0 + 0 + e₀.g.parkedHeld 0x80 + 0 < 1 by decide))) (o := th) rfl
    (by decide) trivial

/-! ## What the acquisition exposes is no marking's -/

/-- A single-threaded constructor `P` (`0x100`) whose field is `a`, held
once, the thread's reference parked as the lender of its `lean_inc` of
the field (a slot, `Lender.slot [0x100]`; `a` at count `-1`, the slot's
reference, its result pending); a marking in progress reserves `P`. -/
def P : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def mk : Marking := ⟨0x100, [0x100], [0x100], markWorklistInline, [], [], false, fun _ => 0, false, none⟩

def x₀ : RunState :=
  ⟨⟨⟨.ofList [(0x40, bx (-1)), (0x100, P)], [], [(0x40, 16), (0x100, 16)]⟩, fun _ => none,
    heldOf [(0x40, 1), (0x100, 1)], [.incPending 0x40], [], [], [], [], [mk],
    [.acquire 0x40 1 (.slot [0x100])]⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- The state is in the global invariant: what excludes it is `pendPublic` alone. -/
example : x₀.g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx (-1)), (0x100, P)]) (hl := [(0x40, 1), (0x100, 1)])
    (L := [.incPending 0x40]) (by decide), fun _ h => by cases h⟩

/-- `P` is not `OtherAccessible`: its one reference is the lender's,
parked; so `Discipline.reservedPrivate` admits the reservation. -/
theorem exposed : ¬ OtherAccessible hf x₀ 0x100 ∧ x₀.g.PendReach 0x100 ∧ x₀.g.Reserved 0x100 := by
  refine ⟨fun h => ?_, .root (.inr (.inr ⟨_, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩)),
    ⟨mk, List.mem_singleton_self _, List.mem_singleton_self _⟩⟩
  -- every root is spent: `a`'s references are the slot's and its pending result, `P`'s the
  -- lender's
  refine reach_false (fun r hr => ?_) h
  rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
  · by_cases e1 : r = 0x40
    · subst e1; exact absurd hr (by decide)
    by_cases e2 : r = 0x100
    · subst e2; exact absurd hr (by decide)
    · change _ < heldOf [(0x40, 1), (0x100, 1)] r at hr
      simp [heldOf, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2] at hr
  · by_cases e1 : r = 0x40
    · subst e1; cases ho; exact absurd h0 (by decide)
    by_cases e2 : r = 0x100
    · subst e2; cases ho; exact absurd h0 (by decide)
    · change (LeanHeap.ofList _) r = some o at ho
      simp [LeanHeap.ofList, List.lookup, beq_false_of_ne e1, beq_false_of_ne e2] at ho

/-- **`Discipline.reservedPrivate` holds at `x₀`**, in full: the one
reserved object, `P`, is neither `OtherAccessible` nor reached from the
(empty) deletion list. -/
theorem reservedPrivate : ∀ x, x₀.g.Reserved x → ¬ OtherAccessible hf x₀ x ∧ ¬ DelAccess x₀ x := by
  rintro x ⟨r, hr, hx⟩
  simp only [x₀, List.mem_singleton] at hr; subst hr
  simp only [mk, List.mem_singleton] at hx; subst hx
  exact ⟨exposed.1, reach_false (fun r hr => List.not_mem_nil hr)⟩

/-- **The state is outside the discipline**: the reservation is of what
the paused acquisition exposes (`pendPublic`).

`x₀` is an abstract witness of independence, not a state a run reaches:
it is in the global invariant and satisfies `reservedPrivate`, so
`pendPublic` is not implied by these two. Its marking parks nothing
(`mk.parked = 0`), so no `MarkSplit.start` creates it: a marking that
parked `P`'s one reference would park it twice, the lender's too, which
`Discipline.committed` excludes. -/
theorem not_discipline : ¬ Discipline Q hf x₀ := fun hd =>
  (hd.pendPublic 0x100 exposed.2.1).2 exposed.2.2

end LeanObjectModelTests.CrossBorrow
