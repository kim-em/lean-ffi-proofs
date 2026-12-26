/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps

/-!
# A big-number call's temporaries, erased at call granularity

`BigTemp.lean`'s projection on a small heap:
- an argument at the frozen count `LEAN_RC_STICKY`, with the call's
  temporary increment open (its `skippedInc` and the reference it
  acquired): a window the interference assumption admits
  (`BigTempQuiet`), each of whose states projects onto the call-level
  state, which satisfies the invariant;
- the regression: from a state within the headroom bound, another
  thread's checked drop legally commits the count from `LEAN_RC_STICKY`
  to `LEAN_RC_STICKY + 1` mid-call (`RCEnvStep.commitDec`,
  `Headroom.commitDec`); there the call's next temporary pair no longer
  leaves the count as it was (its increment writes, its drop skips), and
  the assumption rejects any window with that state;
- why the frozen band: above it, an open `skippedInc` makes the headroom
  bound reject pending drops that the erased state admits;
- a live argument (`BigTempLive.lean`): its count carried into the
  sticky-drop band between a temporary's increment (which writes) and its
  drop (which skips), a window `BigTempLive` admits and `BigTempQuiet`
  rejects, whose residue, one `skippedDrop` for the leaked increment, the
  invariant needs; a snapshot after a thaw back to a live count still
  balances with the residue;
- a labelled run (`TempRun`) of the call's increment of a live box among
  another thread's paused deletion, from which `BigTempLive` follows;
- a labelled run whose increment carries a live count into the
  sticky-drop band and whose drop then skips (`TempRun.dec`), its
  boundary residue (`TempRun.boundary`) one `skippedDrop` the invariant
  needs;
- a labelled run of two temporary pairs from `LEAN_RC_STICKY + 1`, the
  first a leak, the second skipped both ways: the boundary reduces its
  three entries to one `skippedDrop`, the cancelled pair erased, and the
  sign (`TempRun.boundary_sign`) holds with a skipped increment, `i = 1`,
  `d = 2`;
- a labelled run that stores the call's temporary in a new constructor
  of its own (`TempRun.store`), another thread's step, and the call's
  drop of the constructor (`TempRun.dropStored`): its window with the
  holder list `[P]`, and its boundary;
- a stored temporary whose drop, the deletion's decrement of the box at
  `LEAN_RC_STICKY_DROP`, skips: the boundary residue (`TempRun.boundary_sign`)
  one `skippedDrop`, which the invariant needs;
- a stored temporary whose holder also holds an object of the call's
  with its own edge to the box: the holder's drop frees both and moves
  the box's count by two, one logged (`TempRun.dropStored`'s descendant
  drops).
-/

namespace LeanObjectModelTests.BigTemp

open LeanObjectModel LeanObjectModelTests.GlobalInv

/-! ## A frozen argument -/

/-- An object at the frozen count `LEAN_RC_STICKY`. -/
def fz : Obj := (⟨Layout.rcSticky, 8, 0, 0⟩, .ctor [] [])

def fzList : List (Nat × Obj) := [(0x40, fz)]

def fzView : AllocView := ⟨.ofList fzList, [], [(0x40, 8)]⟩

/-- The references the threads hold to it: its raw count. -/
def N : Nat := 2 ^ 31 - 2 ^ 28

example : rcKind fz.1.rc = .mtFrozen := by decide

/-- The call-level state: the threads hold `N`, nothing in flight. -/
theorem call_inv : GlobalInv fzView (heldOf [(0x40, N)]) [] [] :=
  ⟨globalCount_of_check (l := fzList) (by decide), fun _ h => nomatch h⟩

/-- The call's entry. -/
def s₀ : RunState := ⟨⟨fzView, fun _ => none, heldOf [(0x40, N)], [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

/-- The call's temporary increment, open: the call holds one more
reference, and the ledger its skip. -/
def s₁ : RunState :=
  ⟨⟨fzView, fun _ => none, heldOf [(0x40, N + 1)], [.skippedInc 0x40], [], [], [], [], [], []⟩, single 0x40,
      fun _ => False, fun _ => False, none⟩

/-- Its drop, done: the reference released, the drop's skip recorded. -/
def s₂ : RunState :=
  ⟨⟨fzView, fun _ => none, heldOf [(0x40, N)], [.skippedInc 0x40, .skippedDrop 0x40], [], [], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

def win : List (RunState × List Bool) := [(s₀, []), (s₁, [true]), (s₂, [true, false])]

/-- The interference assumption admits the window. -/
theorem tempWord_small {w : List Bool} (hw : w = [] ∨ w = [true] ∨ w = [true, false]) :
    TempWord w := fun k => by
  rcases hw with rfl | rfl | rfl <;> rcases k with _ | _ | k <;>
    simp [tempExcess, tempDepth] <;> decide

/-- Nothing stored: no object of the call's own (`P = []`). -/
theorem ownedEdgesFrom_nil (H : LeanHeap) (L : List InFlight) (a : Nat) :
    ownedEdgesFrom H L [] a = 0 := rfl

theorem quiet : BigTempQuiet 0x40 win (fun _ => []) := by
  intro p hp
  simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inl rfl),
      ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
      ⟨[], by simp [s₀, tempSkips]⟩⟩
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inl rfl)),
      ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
      ⟨[], by simp [s₁, tempSkips]⟩⟩
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inr rfl)),
      ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
      ⟨[], by simp [s₂, tempSkips]⟩⟩

theorem fzView_heap {c : Nat} {o : Obj} (h : fzView.heap c = some o) : c = 0x40 ∧ o = fz := by
  simp only [fzView, fzList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

/-- Each state of the window satisfies the invariant with its
temporaries, since the call-level state does without them
(`BigTempQuiet.project`). -/
example {p : RunState × List Bool} (hp : p ∈ win) : p.1.g.Inv := by
  have hmine : p.1.mine 0x40 ≤ p.1.g.held 0x40 := by
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨L₀, P, -, hL, -, -, hP, -, -, hG, -⟩ := quiet.project hp hmine
  have hV : p.1.g.V = fzView := by
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  -- the call holds no object of its own: the only object is the argument
  have hP0 : P = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
    obtain ⟨⟨o, ho, h1⟩, -⟩ := hP q hq
    rw [hV] at ho
    obtain ⟨-, rfl⟩ := fzView_heap ho
    exact absurd h1 (by decide)
  subst hP0
  apply hG.mpr
  have hn : L₀ = [] := by
    have := hL.length_eq
    simp only [List.length_append, tempSkips, List.length_map] at this
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact List.eq_nil_of_length_eq_zero (by
        simp only [s₀, s₁, s₂, List.length_cons, List.length_nil] at this; omega)
  subst hn
  have he : (fun c => p.1.g.held c -
      if c = 0x40 then (tempExcess p.2).toNat - ownedEdgesFrom p.1.g.V.heap p.1.g.L [] 0x40 else 0) =
      heldOf [(0x40, N)] := funext fun c => by
    rw [ownedEdgesFrom_nil, Nat.sub_zero]
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    by_cases h : c = 0x40
    · subst h; rcases hp with rfl | rfl | rfl <;> decide
    · have hb : (c == 0x40) = false := by simpa using h
      rcases hp with rfl | rfl | rfl <;> simp [s₀, s₁, s₂, heldOf, List.lookup, h, hb]
  have hD : p.1.g.D = [] ∧ p.1.g.V = fzView := by
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  show GlobalInv p.1.g.V _ ([] ++ List.replicate (ownedEdgesFrom p.1.g.V.heap p.1.g.L [] 0x40) _) p.1.g.D
  rw [he, ownedEdgesFrom_nil, hD.1, hD.2]
  exact call_inv

/-! ## The regression: a legal mid-call commit out of the frozen band -/

/-- The count after another thread's checked drop commits from
`LEAN_RC_STICKY`: in the sticky-drop band, no longer frozen. -/
def sd : Int := Layout.rcSticky + 1

example : rcKind sd = .mtStickyDrop := by decide

/-- Before the commit: the argument at `LEAN_RC_STICKY`, another
thread's drop checked and pending, the call's temporary increment open
(its skip). -/
def preHeap : LeanHeap := .ofList [(0x40, fz)]

def preL : List InFlight := [.decPending 0x40, .skippedInc 0x40]

theorem preHeap_eq {c : Nat} {o : Obj} (h : preHeap c = some o) : c = 0x40 ∧ o = fz := by
  simp only [preHeap, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

/-- The state before the commit is within the headroom bound. -/
theorem pre_headroom : Headroom preHeap preL [] (fun _ => 0) := by
  intro c o hc _ _ _
  obtain ⟨rfl, rfl⟩ := preHeap_eq hc
  exact ⟨by decide, fun _ => by decide⟩

/-- The commit is another thread's legal step (`RCEnvStep.commitDec`),
and keeps the bound (`Headroom.commitDec`), -/
example (Q : Nat → Prop) : RCEnvStep Q preL preHeap (preHeap.setRc 0x40 sd) :=
  .commitDec (L₀ := [.skippedInc 0x40]) (o := fz) (List.Perm.refl _) rfl (by decide) (by decide)

example : Headroom (preHeap.setRc 0x40 sd) [.skippedInc 0x40] [] (fun _ => 0) :=
  pre_headroom.commitDec (o := fz) rfl (by decide)

/-- but leaves the argument in the sticky-drop band, where the call's
next temporary pair no longer leaves the count as it was: its increment
writes, its drop skips. So the call-level contract (the count as it
was) and the erasure fail there, -/
example : tempRun sd [true, false] = some Layout.rcSticky := by decide

/-- and the interference assumption rejects any window with that
state. -/
example (s : RunState) (w : List Bool) (h : s.g.V.heap = preHeap.setRc 0x40 sd)
    (win : List (RunState × List Bool)) (hm : (s, w) ∈ win) (stored : RunState × List Bool → List Nat) :
    ¬ BigTempQuiet 0x40 win stored := by
  intro hq
  obtain ⟨⟨o, ho, hf⟩, -⟩ := hq _ hm
  rw [h] at ho
  simp only [LeanHeap.setRc, ite_true, preHeap, LeanHeap.ofList, List.lookup, fz, beq_self_eq_true,
    Option.map_some, Option.some.injEq] at ho
  subst ho
  exact absurd hf (by decide)

/-! ## Why the frozen band: the headroom bound above it -/

def sdHeap : LeanHeap := .ofList [(0x40, (⟨sd, 8, 0, 0⟩, .ctor [] []))]

theorem sdHeap_eq {c : Nat} {o : Obj} (h : sdHeap c = some o) :
    c = 0x40 ∧ o = (⟨sd, 8, 0, 0⟩, .ctor [] []) := by
  simp only [sdHeap, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

/-- Above `LEAN_RC_STICKY`, without an open skip, the headroom bound
admits any number of other threads' pending drops: nothing undercounts
the argument. -/
example (n : Nat) : Headroom sdHeap (List.replicate n (.decPending 0x40)) [] (fun _ => 0) := by
  intro c o hc _ _ _
  obtain ⟨rfl, rfl⟩ := sdHeap_eq hc
  refine ⟨?_, fun h => ?_⟩
  · have h0 : (List.replicate n (InFlight.decPending 0x40)).count (.incPending 0x40) = 0 :=
      List.count_eq_zero_of_not_mem (by simp [List.mem_replicate])
    rw [h0]; decide
  · rcases h with h | h
    · exact absurd h (by decide)
    · rcases h with h | ⟨d, -, h⟩ <;> simp only [List.mem_replicate] at h <;> cases h.2

/-- With one, the bound rejects `2 ^ 28` of them (enough to cross
`LEAN_RC_STICKY_DROP`): above the frozen band, erasing an open skip
changes which states the bound admits. (A state with that many pending
drops is not reached by a commit from a state within the bound; the
legal mid-call commit is above.) -/
example (n : Nat) (hn : 2 ^ 28 ≤ n) :
    ¬ Headroom sdHeap (List.replicate n (.decPending 0x40) ++ [.skippedInc 0x40]) [] (fun _ => 0) := by
  intro hH
  obtain ⟨-, h2⟩ := hH 0x40 _ rfl (by simp) (by decide) (by decide)
  have := h2 (.inr (.inl (List.mem_append_right _ (List.mem_singleton_self _))))
  have hc : (List.replicate n (InFlight.decPending 0x40) ++ [InFlight.skippedInc 0x40]).count
      (.decPending 0x40) = n := by
    rw [List.count_append, List.count_replicate_self]
    simp
  rw [hc] at this
  have hsd : sd + 2 ^ 28 > Layout.rcStickyDrop := by decide
  simp only at this
  omega

/-- And the interference assumption rejects every window with that
state. -/
example (s : RunState) (w : List Bool) (h : s.g.V.heap = sdHeap) (win : List (RunState × List Bool))
    (hm : (s, w) ∈ win) (stored : RunState × List Bool → List Nat) : ¬ BigTempQuiet 0x40 win stored := by
  intro hq
  obtain ⟨⟨o, ho, hf⟩, -⟩ := hq _ hm
  rw [h] at ho
  obtain ⟨-, rfl⟩ := sdHeap_eq ho
  exact absurd hf (by decide)

/-! ## A temporary stored in an object of the call's own

`lean_nat_big_div` of a frozen `a < b` builds a private pair holding its
reference to `a`. While the pair holds it, the temporary is the pair's
edge to `a`, with its `skippedInc`, and no thread's reference: the
window admits the state (the pair is the call's, `GlobalExclusive`),
and the projection keeps the stored temporary. -/

/-- The private pair, at the single-threaded count 1, holding the
call's temporary reference to the argument. -/
def pair : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def pairList : List (Nat × Obj) := [(0x40, fz), (0x80, pair)]

def pairView : AllocView := ⟨.ofList pairList, [], [(0x40, 8), (0x80, 16)]⟩

/-- The call has moved its temporary increment's reference into the
pair: the threads hold `N` references to the argument and the pair's
one, the call the pair's. -/
def t₁ : RunState :=
  ⟨⟨pairView, fun _ => none, heldOf [(0x40, N), (0x80, 1)], [.skippedInc 0x40], [], [], [], [], [], []⟩,
    heldOf [(0x80, 1)], fun _ => False, fun _ => False, none⟩

theorem t₁_inv : t₁.g.Inv :=
  ⟨globalCount_of_check (l := pairList) (by decide), fun _ h => nomatch h⟩

theorem pairView_heap {c : Nat} {o : Obj} (h : pairView.heap c = some o) :
    (c = 0x40 ∧ o = fz) ∨ (c = 0x80 ∧ o = pair) := by
  simp only [pairView, pairList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

/-- The pair is the call's alone. -/
theorem pair_exclusive : GlobalExclusive t₁.g.V.heap t₁.g.held t₁.mine t₁.g.L 0x80 := by
  refine ⟨⟨pair, rfl, rfl⟩, by decide, by decide, by decide, fun x hx hxt => ?_, fun c oc hc => ?_⟩
  · simp only [t₁, List.mem_singleton] at hx; subst hx; simp [InFlight.target] at hxt
  · rcases pairView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The window of that state: its temporary is stored (`P = [0x80]`). -/
theorem quiet_stored : BigTempQuiet 0x40 [(t₁, [true])] (fun _ => [0x80]) := by
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inl rfl)),
    ⟨by simp, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact pair_exclusive,
      by decide, by decide⟩,
    ⟨[], by simp [t₁, tempSkips]⟩⟩

/-- The projection keeps the stored temporary: nothing is erased from
the references, and the projected ledger is the window's, its
`skippedInc` kept. -/
example : ∃ L₀ P, t₁.g.L.Perm (L₀ ++ tempSkips 0x40 [true]) ∧
    ownedEdgesFrom t₁.g.V.heap t₁.g.L P 0x40 = 1 ∧
    L₀ ++ List.replicate (ownedEdgesFrom t₁.g.V.heap t₁.g.L P 0x40) (.skippedInc 0x40) = t₁.g.L ∧
    (tempExcess [true]).toNat - ownedEdgesFrom t₁.g.V.heap t₁.g.L P 0x40 = 0 := by
  obtain ⟨L₀, P, -, hL, -, -, -, hk, hk2, -⟩ :=
    quiet_stored.project (List.mem_singleton_self _) (by decide)
  have h1 : (tempExcess [true]).toNat = 1 := by decide
  have h0 : t₁.mine 0x40 = 0 := by decide
  simp only at hk hk2
  rw [h1] at hk hk2; rw [h0] at hk2
  have hk1 : ownedEdgesFrom t₁.g.V.heap t₁.g.L P 0x40 = 1 := by omega
  have hn : L₀ = [] := by
    rcases L₀ with _ | ⟨x, l⟩
    · rfl
    · exfalso; have := hL.length_eq; simp [t₁, tempSkips] at this <;> omega
  subst hn
  exact ⟨[], P, hL, hk1, by rw [hk1]; rfl, by rw [h1, hk1]⟩

/-! ### One temporary held and one stored -/

theorem tempWord_two : TempWord [true, true] := fun k => by
  rcases k with _ | _ | _ | k <;> simp [tempExcess, tempDepth] <;> decide

/-- Two open temporaries: one moved into the pair, one the call's own
reference. -/
def t₂ : RunState :=
  ⟨⟨pairView, fun _ => none, heldOf [(0x40, N + 1), (0x80, 1)], [.skippedInc 0x40, .skippedInc 0x40], [], [], [], [], [], []⟩,
    heldOf [(0x40, 1), (0x80, 1)], fun _ => False, fun _ => False, none⟩

theorem t₂_inv : t₂.g.Inv :=
  ⟨globalCount_of_check (l := pairList) (by decide), fun _ h => nomatch h⟩

theorem pair_exclusive₂ : GlobalExclusive t₂.g.V.heap t₂.g.held t₂.mine t₂.g.L 0x80 := by
  refine ⟨⟨pair, rfl, rfl⟩, by decide, by decide, by decide, fun x hx hxt => ?_, fun c oc hc => ?_⟩
  · simp only [t₂, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [InFlight.target] at hxt
  · rcases pairView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem quiet_two : BigTempQuiet 0x40 [(t₂, [true, true])] (fun _ => [0x80]) := by
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_two,
    ⟨by simp, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact pair_exclusive₂,
      by decide, by decide⟩,
    ⟨[], by simp [t₂, tempSkips]⟩⟩

/-- The projection erases the held one, from the threads' references,
the call's and the ledger, and keeps the stored one's `skippedInc`. -/
example : ∃ L₀ P, t₂.g.L.Perm (L₀ ++ tempSkips 0x40 [true, true]) ∧
    L₀ ++ List.replicate (ownedEdgesFrom t₂.g.V.heap t₂.g.L P 0x40) (.skippedInc 0x40) =
      [.skippedInc 0x40] ∧
    (tempExcess [true, true]).toNat - ownedEdgesFrom t₂.g.V.heap t₂.g.L P 0x40 = 1 := by
  obtain ⟨L₀, P, -, hL, -, hnd, hex, hk, hk2, -⟩ :=
    quiet_two.project (List.mem_singleton_self _) (by decide)
  have h2 : (tempExcess [true, true]).toNat = 2 := by decide
  have h1 : t₂.mine 0x40 = 1 := by decide
  simp only at hk hk2
  rw [h2] at hk hk2; rw [h1] at hk2
  have hn : L₀ = [] := by
    rcases L₀ with _ | ⟨x, l⟩
    · rfl
    · exfalso; have := hL.length_eq; simp [t₂, tempSkips] at this <;> omega
  subst hn
  -- the pair is the only object the call can hold exclusively
  have hP : ∀ q ∈ P, q = 0x80 := fun q hq => by
    obtain ⟨⟨o, ho, h1⟩, -⟩ := hex q hq
    rcases pairView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact absurd h1 (by decide)
    · rfl
  have hk1 : ownedEdgesFrom t₂.g.V.heap t₂.g.L P 0x40 = 1 := by
    rcases P with _ | ⟨q, P'⟩
    · simp only [ownedEdgesFrom_nil] at hk2; omega
    · have hq := hP q List.mem_cons_self; subst hq
      have hP' : P' = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr =>
        (List.nodup_cons.mp hnd).1 (hP r (List.mem_cons_of_mem _ hr) ▸ hr)
      subst hP'; decide
  exact ⟨[], P, hL, by rw [hk1]; rfl, by rw [h2, hk1]⟩

/-! ### The attribution decides the projection -/

/-- One open temporary, with the call holding a reference to the
argument and the pair an edge to it: the state alone does not say which
is the temporary. -/
def t₄ : RunState :=
  ⟨⟨pairView, fun _ => none, heldOf [(0x40, N), (0x80, 1)], [.skippedInc 0x40], [], [], [], [], [], []⟩,
    heldOf [(0x40, 1), (0x80, 1)], fun _ => False, fun _ => False, none⟩

theorem pair_exclusive₄ : GlobalExclusive t₄.g.V.heap t₄.g.held t₄.mine t₄.g.L 0x80 := by
  refine ⟨⟨pair, rfl, rfl⟩, by decide, by decide, by decide, fun x hx hxt => ?_, fun c oc hc => ?_⟩
  · simp only [t₄, List.mem_singleton] at hx; subst hx; simp [InFlight.target] at hxt
  · rcases pairView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Both attributions are admissible. -/
theorem quiet_held : BigTempQuiet 0x40 [(t₄, [true])] (fun _ => []) := by
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inl rfl)),
    ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
    ⟨[], by simp [t₄, tempSkips]⟩⟩

theorem quiet_pair : BigTempQuiet 0x40 [(t₄, [true])] (fun _ => [0x80]) := by
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inl rfl)),
    ⟨by simp, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact pair_exclusive₄,
      by decide, by decide⟩,
    ⟨[], by simp [t₄, tempSkips]⟩⟩

/-- Held: the projection erases the call's reference and the skip. -/
example : ∃ L₀ P, L₀ ++ List.replicate (ownedEdgesFrom t₄.g.V.heap t₄.g.L P 0x40) (InFlight.skippedInc 0x40) = [] ∧
    (tempExcess [true]).toNat - ownedEdgesFrom t₄.g.V.heap t₄.g.L P 0x40 = 1 := by
  obtain ⟨L₀, P, hP, hL, -⟩ := quiet_held.project (List.mem_singleton_self _) (by decide)
  subst hP
  have hn : L₀ = [] := by
    rcases L₀ with _ | ⟨x, l⟩
    · rfl
    · exfalso; have := hL.length_eq; simp [t₄, tempSkips] at this <;> omega
  subst hn
  exact ⟨[], [], rfl, by decide⟩

/-- Stored: it keeps both, the skip with the pair's edge. -/
example : ∃ L₀ P, L₀ ++ List.replicate (ownedEdgesFrom t₄.g.V.heap t₄.g.L P 0x40) (InFlight.skippedInc 0x40) =
      [InFlight.skippedInc 0x40] ∧
    (tempExcess [true]).toNat - ownedEdgesFrom t₄.g.V.heap t₄.g.L P 0x40 = 0 := by
  obtain ⟨L₀, P, hP, hL, -⟩ := quiet_pair.project (List.mem_singleton_self _) (by decide)
  subst hP
  have hn : L₀ = [] := by
    rcases L₀ with _ | ⟨x, l⟩
    · rfl
    · exfalso; have := hL.length_eq; simp [t₄, tempSkips] at this <;> omega
  subst hn
  exact ⟨[], [0x80], by decide, by decide⟩

/-! ### A stale slot is no stored temporary -/

/-- The pair's slot to the argument is a `stale` edge (its ownership
elsewhere): with the call holding no reference to the argument, the
open temporary is neither held nor stored, and the window is rejected. -/
def t₃ : RunState :=
  ⟨⟨pairView, fun _ => none, heldOf [(0x40, N + 1), (0x80, 1)],
    [.skippedInc 0x40, .stale 0x80 0x40], [], [], [], [], [], []⟩, heldOf [(0x80, 1)],
        fun _ => False, fun _ => False, none⟩

theorem t₃_inv : t₃.g.Inv :=
  ⟨globalCount_of_check (l := pairList) (by decide), fun _ h => nomatch h⟩

theorem ownedEdges_t₃ (P : List Nat) : ownedEdgesFrom t₃.g.V.heap t₃.g.L P 0x40 = 0 := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    have hb0 : ((t₃.g.V.heap b).map fun o => o.2.refs.count 0x40).getD 0 -
        t₃.g.L.count (.stale b 0x40) = 0 := by
      cases hb : t₃.g.V.heap b with
      | none => simp
      | some o =>
        rcases pairView_heap hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [fz]; decide
        · decide
    unfold ownedEdgesFrom at ih ⊢
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

example (stored : RunState × List Bool → List Nat) : ¬ BigTempQuiet 0x40 [(t₃, [true])] stored :=
    fun hq => by
  obtain ⟨-, -, -, ⟨-, -, -, h⟩, -⟩ := hq _ (List.mem_singleton_self _)
  rw [ownedEdges_t₃] at h
  have : (tempExcess [true]).toNat = 1 := by decide
  have h0 : t₃.mine 0x40 = 0 := by decide
  simp only at h; rw [this, h0] at h; omega

/-! ## A live argument carried into the sticky-drop band

The argument at the live count `-3` (three references, the threads'),
the call's temporary increment writes (`-4`), other threads' increments
carry the count to `LEAN_RC_STICKY_DROP`, and the call's drop finds it
there and skips: the count keeps the increment, the drop's `skippedDrop`
accounts for it. -/

/-- The argument at the count `rc`. -/
def lv (rc : Int) : Obj := (⟨rc, 8, 0, 0⟩, .ctor [] [])

def lvView (rc : Int) : AllocView := ⟨.ofList [(0x40, lv rc)], [], [(0x40, 8)]⟩

/-- The references at `LEAN_RC_STICKY_DROP`: its raw count. -/
def M : Nat := 2 ^ 31 - 2 ^ 29

example : rcKind (-3) = .mt 3 := by decide
example : rcKind Layout.rcStickyDrop = .mtStickyDrop := by decide

def u₀ : RunState := ⟨⟨lvView (-3), fun _ => none, heldOf [(0x40, 3)], [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩
/-- The temporary increment, open; it wrote. -/
def u₁ : RunState := ⟨⟨lvView (-4), fun _ => none, heldOf [(0x40, 4)], [], [], [], [], [], [], []⟩, single 0x40,
    fun _ => False, fun _ => False, none⟩
/-- Other threads' increments carry the count into the sticky-drop band. -/
def u₂ : RunState := ⟨⟨lvView Layout.rcStickyDrop, fun _ => none, heldOf [(0x40, M)], [], [], [], [], [], [], []⟩,
    single 0x40, fun _ => False, fun _ => False, none⟩
/-- The temporary drop finds the count there and skips. -/
def u₃ : RunState := ⟨⟨lvView Layout.rcStickyDrop, fun _ => none, heldOf [(0x40, M - 1)],
    [.skippedDrop 0x40], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

def log₁ : List (Bool × Int) := [(true, -3)]
def log₃ : List (Bool × Int) := [(true, -3), (false, Layout.rcStickyDrop)]

def winL : List (RunState × List (Bool × Int)) := [(u₀, []), (u₁, log₁), (u₂, log₁), (u₃, log₃)]

/-- The increment at `-3` records nothing; the drop at
`LEAN_RC_STICKY_DROP` a `skippedDrop`. -/
theorem skips₃ : tempLogSkips 0x40 log₃ = [.skippedDrop 0x40] := by decide

example : tempLogSkips 0x40 log₁ = [] := by decide

theorem u_inv : u₀.g.Inv ∧ u₁.g.Inv ∧ u₂.g.Inv ∧ u₃.g.Inv :=
  ⟨⟨globalCount_of_check (l := [(0x40, lv (-3))]) (by decide), fun _ h => nomatch h⟩,
    ⟨globalCount_of_check (l := [(0x40, lv (-4))]) (by decide), fun _ h => nomatch h⟩,
    ⟨globalCount_of_check (l := [(0x40, lv Layout.rcStickyDrop)]) (by decide), fun _ h => nomatch h⟩,
    ⟨globalCount_of_check (l := [(0x40, lv Layout.rcStickyDrop)]) (by decide), fun _ h => nomatch h⟩⟩

/-- The window assumption at any count admits the window. -/
theorem live : BigTempLive 0x40 winL (fun _ => []) := by
  intro p hp
  simp only [winL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨rfl, nofun, tempWord_small (.inl rfl),
      ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
      ⟨[], by simp [u₀, tempLogSkips]⟩⟩
  · exact ⟨rfl, nofun, tempWord_small (.inr (.inl rfl)),
      ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
      ⟨[], by rw [show tempLogSkips 0x40 log₁ = [] by decide]; exact List.Perm.refl _⟩⟩
  · exact ⟨rfl, nofun, tempWord_small (.inr (.inl rfl)),
      ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
      ⟨[], by rw [show tempLogSkips 0x40 log₁ = [] by decide]; exact List.Perm.refl _⟩⟩
  · exact ⟨rfl, nofun, tempWord_small (.inr (.inr rfl)),
      ⟨List.nodup_nil, nofun, by rw [ownedEdgesFrom_nil]; decide, by rw [ownedEdgesFrom_nil]; decide⟩,
      ⟨[], by rw [skips₃]; exact List.Perm.refl _⟩⟩

/-- The frozen assumption rejects it: the argument is live at the
call's entry. -/
example (stored : RunState × List Bool → List Nat) (win : List (RunState × List Bool))
    (hm : (u₀, []) ∈ win) : ¬ BigTempQuiet 0x40 win stored := fun hq => by
  obtain ⟨⟨o, ho, hf⟩, -⟩ := hq _ hm
  simp only [u₀, lvView, LeanHeap.ofList, List.lookup, beq_self_eq_true, Option.some.injEq] at ho
  subst ho; exact absurd hf (by decide)

theorem lvHeap_edges (rc : Int) (S : List Nat) : edgesFrom (lvView rc).heap S 0x40 = 0 := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    rw [edgesFrom_cons, ih]
    simp only [lvView, LeanHeap.ofList, List.lookup]
    split <;> simp [lv, ObjBody.refs, ObjBody.fields]

/-- **The residue is needed**: the call's boundary state satisfies the
invariant with the drop's `skippedDrop`, the leaked increment's account;
erasing it breaks the invariant. -/
example : u₃.g.Inv ∧ ¬ GlobalInv u₃.g.V u₃.g.held [] u₃.g.D := by
  refine ⟨u_inv.2.2.2, fun h => ?_⟩
  obtain ⟨⟨S, -, heq, -⟩, -⟩ := h
  have := heq 0x40 (lv Layout.rcStickyDrop) M rfl nofun (by decide)
  rw [show u₃.g.V.heap = (lvView Layout.rcStickyDrop).heap from rfl, lvHeap_edges] at this
  simp [u₃, heldOf, ledgerAt_nil, M] at this

/-- The boundary theorem finds that residue: `T`'s one `skippedDrop`, no
`skippedInc` to cancel it, net `+1`. -/
example : ∃ L₀, u₃.g.L.Perm (L₀ ++ tempLogSkips 0x40 log₃) ∧
    (u₃.g.Inv ↔ GlobalInv u₃.g.V u₃.g.held (L₀ ++ [.skippedDrop 0x40]) u₃.g.D) := by
  obtain ⟨L₀, hL, hI, -, -, -, -⟩ := live.boundary (p := (u₃, log₃)) (by simp [winL]) (by decide)
  refine ⟨L₀, hL, ?_⟩
  have e : (List.replicate ((tempLogSkips 0x40 log₃).count (.skippedInc 0x40) -
      min ((tempLogSkips 0x40 log₃).count (.skippedInc 0x40))
        ((tempLogSkips 0x40 log₃).count (.skippedDrop 0x40))) (InFlight.skippedInc 0x40) ++
      List.replicate ((tempLogSkips 0x40 log₃).count (.skippedDrop 0x40) -
        min ((tempLogSkips 0x40 log₃).count (.skippedInc 0x40))
          ((tempLogSkips 0x40 log₃).count (.skippedDrop 0x40))) (InFlight.skippedDrop 0x40)) =
      [.skippedDrop 0x40] := by rw [skips₃]; decide
  rw [← e]; exact hI

/-- The same leak from the frozen-band regression: the increment finds
`LEAN_RC_STICKY + 1` (another thread's checked drop committed there) and
writes, the drop finds `LEAN_RC_STICKY` and skips. -/
example : tempLogSkips 0x40 [(true, sd), (false, Layout.rcSticky)] = [.skippedDrop 0x40] := by decide

/-- A snapshot after the skip and a thaw: another thread's drop, checked
above the band, has committed and left the count a live one (the
transition, `RCEnvStep.commitDec`, is not exercised here: `u₃` has no
`decPending` for it to consume). The state balances with the residue,
which names a live count (so it is not an untracked skip,
`UntrackedSkips`). -/
def u₄ : RunState := ⟨⟨lvView (Layout.rcStickyDrop + 1), fun _ => none, heldOf [(0x40, M - 2)],
    [.skippedDrop 0x40], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

example : u₄.g.Inv ∧ (rcKind (Layout.rcStickyDrop + 1)).logical ≠ none :=
  ⟨⟨globalCount_of_check (l := [(0x40, lv (Layout.rcStickyDrop + 1))]) (by decide), fun _ h => nomatch h⟩,
    by decide⟩


end LeanObjectModelTests.BigTemp

/-! ## The window from a labelled run

`RelySteps.lean`'s paused deletion: another thread's drop of `P` deletes
it step by step, and between the drop of its field (the box from `-3` to
`-2`) and its free, the call increments the box. Labelled as the call's
temporary increment, at the live count `-2`, the run is a `TempRun`, and
`BigTempLive` follows (`TempRun.bigTempLive`). -/

namespace LeanObjectModelTests.BigTempLabelled

open LeanObjectModel

open LeanObjectModelTests.RelySteps (P box V₀ held₀ mine caller Q footprint s₀ discipline₀ wf₀)
open LeanObjectModelTests.RelySteps.PausedDeletion

abbrev A : AddrProfile := .aarch64_va48

theorem run₃ {rd : ByteReader} (hV : V₀.WF A rd) :
    TempRun A [] Q caller 0x40 (s₀ rd) [] 0 [(true, (box (-2)).1.rc)] [] 1 (t₃ rd) := by
  have hinv₀ := (discipline₀ rd).inv
  have hsh₀ : (s₀ rd).g.DelShape := .empty rfl rfl
  have hinv₁ := (start rd hV).inv hinv₀ hsh₀
  have hsh₁ := (start rd hV).shape hinv₀ hsh₀
  have hl₀ : (s₀ rd).g.V.LaidOff A (fun _ => True) (s₀ rd).g.rd := hV.laid.laidOff
  have hl₁ := (start rd hV).laid hl₀
  have h₁ : TempRun A [] Q caller 0x40 (s₀ rd) [] 0 [] [] 0 (t₁ rd) := by
    refine .env .done ((start rd hV).otherStep hinv₀ hsh₀ hl₀ (RunState.consumed_of_nil rfl fun q => ?_) (RunState.pending_of_nil rfl fun q => ?_) rfl
      (fun x o ho hpos _ => no_st (.inl rfl) (show mine 0x400 = 0 by decide) x o ho hpos)
      rfl rfl rfl rfl (fun _ h => by rcases h with h | h <;> cases h) rfl
      (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
      (.of_nil rfl fun _ _ => by simp [s₀])
      (discipline₀ rd).callDone)
    · have := le₁ q
      simp only [s₀, held₁] at this ⊢
      by_cases e : q = 0x400
      · subst e; decide
      · rw [single_ne e] at this ⊢; omega
    · have := le₁ q
      simp only [s₀, held₁] at this ⊢
      by_cases e : q = 0x400
      · subst e; decide
      · rw [single_ne e] at this ⊢; omega
  have h₂ : TempRun A [] Q caller 0x40 (s₀ rd) [] 0 [] [] 0 (t₂ rd) := by
    refine .env h₁ ((scan rd hV).otherStep hinv₁ hsh₁ hl₁ (RunState.consumed_of_nil rfl fun q => le₁ q) (RunState.pending_of_nil rfl fun q => le₁ q) rfl
      (fun x o ho hpos _ => no_st (.inl rfl) (show mine 0x400 = 0 by decide) x o ho hpos)
      rfl rfl rfl rfl (fun _ h => by rcases h with h | h <;> cases h) rfl
      (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (fun _ h => absurd h (GState.not_reserved_nil rfl _))
      (.of_nil rfl fun _ _ => by simp [t₁])
      (fun _ h => absurd h (by simp [t₁])))
  have e : [(true, (box (-2)).1.rc)] = ([] : List (Bool × Int)) ++ [(true, (box (-2)).1.rc)] := rfl
  rw [e]
  exact .inc h₂ (ownStep hV) (fun _ => rfl) (fun _ => rfl) rfl rfl
    (by show L₃ = [.stale 0x400 0x40] ++ _; rw [tempEntry_inc]; rfl)

/-- The window of the labelled run's end, the box live at `-3` with the
call's temporary open, is in `BigTempLive`: derived, not assumed. -/
example : ∃ rd, BigTempLive 0x40 [(t₃ rd, [(true, (box (-2)).1.rc)])] (fun _ => []) := by
  obtain ⟨rd, hV⟩ := wf₀
  refine ⟨rd, TempRun.bigTempLive (Ψ := []) (A := A) (fun p hp => ?_) (discipline₀ rd) (show Q 0x40 from ?_)
    (fun p hp => ?_)⟩
  · simp only [List.mem_singleton] at hp; subst hp; exact ⟨1, run₃ hV⟩
  · exact Reachable.root (show (0x40 : Nat) = 0x40 ∧ ¬ IsScalar 0x40 from ⟨rfl, by decide⟩)
  · simp only [List.mem_singleton] at hp; subst hp; exact LeanObjectModelTests.BigTemp.tempWord_small (.inr (.inl rfl))

end LeanObjectModelTests.BigTempLabelled

/-! ## A skipped drop in a labelled run

The call's temporary increment of a box at `LEAN_RC_STICKY_DROP + 1`, a
live count, writes and carries the count to `LEAN_RC_STICKY_DROP`; the
call's drop then finds it there and skips. The run is a `TempRun` of
two labelled steps (`TempRun.inc`, then `TempRun.dec` with the drop's
count unchanged), and `TempRun.boundary` finds the residue: one
`skippedDrop`, net `+1`, which the invariant needs. -/

namespace LeanObjectModelTests.BigTempSticky

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)

/-- `RelySteps`' box of `7`, with the count `rc`. -/
abbrev bx (rc : Int) : Obj := LeanObjectModelTests.RelySteps.box rc

abbrev A : AddrProfile := .aarch64_va48

/-- The box's count at entry, live, and after the increment. -/
def r₀ : Int := Layout.rcStickyDrop + 1
def r₁ : Int := Layout.rcStickyDrop

/-- The references at `LEAN_RC_STICKY_DROP`. -/
def N : Nat := 2 ^ 31 - 2 ^ 29

example : rcKind r₀ = .mt (N - 1) ∧ rcKind r₁ = .mtStickyDrop := by decide

def H (rc : Int) : LeanHeap := .ofList [(0x40, bx rc)]
def V (rc : Int) : AllocView := ⟨H rc, [], [(0x40, 16)]⟩

def caller : Nat → Nat := heldOf [(0x40, 1)]
abbrev Q : Nat → Prop := (· = 0x40)

theorem H_only (rc : Int) (a : Nat) (h : (H rc a).isSome) : a = 0x40 := by
  by_cases e : a = 0x40
  · exact e
  · have hb : (a == 0x40) = false := beq_false_of_ne e
    simp [H, LeanHeap.ofList, List.lookup, hb] at h

theorem setRc_H (rc rc' : Int) : (H rc).setRc 0x40 rc' = H rc' := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, H, LeanHeap.ofList, bx, LeanObjectModelTests.RelySteps.box]
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, H, LeanHeap.ofList, h, List.lookup, hb]

theorem apart (rc : Int) : (V rc).CountApart 0x40 := by
  refine ⟨fun d od hd hne => absurd (H_only rc d (by rw [show H rc d = some od from hd]; rfl)) hne,
    fun q hq => ?_, fun b hb hne => ?_⟩
  · simp [V] at hq
  · simp [V] at hb; subst hb; exact absurd rfl hne

theorem countWord (rd : ByteReader) (rc : Int) (hr : RcRange rc) :
    CountWordAt A (V rc) (setRcBytes rd rc) 0x40 :=
  ⟨bx rc, rfl, by decide, hr, setRcBytes_at rd rc, show Layout.hdrSize ≤ (bx 0).extent by decide,
    fun _ => apart rc⟩

theorem range₀ : RcRange r₀ := by unfold RcRange r₀; decide
theorem range₁ : RcRange r₁ := by unfold RcRange r₁; decide

theorem H_edges (rc : Int) (S : List Nat) : edgesFrom (H rc) S 0x40 = 0 := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    rw [edgesFrom_cons, ih]
    simp only [H, LeanHeap.ofList, List.lookup]
    split <;> simp [bx, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields]

/-- The states: entry (the caller's reference and `N - 2` others'), after
the increment (the call's temporary), after the skipped drop. -/
def t₀ (rd : ByteReader) : RunState :=
  ⟨⟨V r₀, setRcBytes rd r₀, heldOf [(0x40, N - 1)], [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩
def t₁ (rd : ByteReader) : RunState :=
  ⟨⟨V r₁, setRcBytes (setRcBytes rd r₀) r₁, heldOf [(0x40, N)], [], [], [], [], [], [], []⟩, single 0x40,
    fun _ => False, fun _ => False, none⟩
def t₂ (rd : ByteReader) : RunState :=
  ⟨⟨V r₁, setRcBytes (setRcBytes rd r₀) r₁, heldOf [(0x40, N - 1)], [.skippedDrop 0x40], [], [], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem inv₀ (rd : ByteReader) : (t₀ rd).g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx r₀)]) (hl := [(0x40, N - 1)]) (L := []) (D := [])
    (by decide), fun _ h => nomatch h⟩
theorem inv₁ (rd : ByteReader) : (t₁ rd).g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx r₁)]) (hl := [(0x40, N)]) (L := []) (D := [])
    (by decide), fun _ h => nomatch h⟩
theorem inv₂ (rd : ByteReader) : (t₂ rd).g.Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx r₁)]) (hl := [(0x40, N - 1)]) (L := [.skippedDrop 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩

theorem heldOf_ne {n q : Nat} (h : q ≠ 0x40) : heldOf [(0x40, n)] q = 0 := by
  have hb : (q == 0x40) = false := beq_false_of_ne h
  simp [heldOf, List.lookup, hb]

theorem heldOf_self (n : Nat) : heldOf [(0x40, n)] 0x40 = n := by simp [heldOf, List.lookup]

theorem discipline₀ (rd : ByteReader) : Discipline Q caller (t₀ rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv₀ rd
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, N - 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, N - 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [t₀])
  deletions := .empty rfl rfl
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [t₀]) fun _ _ => by simp [t₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩

theorem incr : incRefN r₀ 1 = r₁ := by decide

/-- The call's increment: a primitive `lean_inc_ref`, which writes. -/
theorem incStep (rd : ByteReader) :
    OwnStep A [] Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (t₀ rd) (t₁ rd) := by
  have hI : IncRefN 0x40 1 (V r₀) (setRcBytes rd r₀) (.ok (V r₁, setRcBytes (setRcBytes rd r₀) r₁)) := by
    refine ⟨bx r₀, rfl, ?_, setRcBytes_writes _ _, ?_⟩
    · show V r₁ = { V r₀ with heap := (H r₀).setRc 0x40 (incRefN r₀ 1) }
      rw [incr, setRc_H]; rfl
    · show BytesAt _ _ (rcBytes (incRefN r₀ 1)); rw [incr]; exact setRcBytes_at _ _
  have hp := Prim.incRefN (A := A) (s := (t₀ rd).g) (fun h => by cases h) rfl range₀
    (countWord rd r₀ range₀) (fun _ _ _ => apart r₀) (by decide) hI
  have hL : (t₀ rd).g.L ++ List.replicate (incSkipped (bx r₀).1.rc 1) (.skippedInc 0x40) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, inv₁ rd, rfl, rfl, rfl, rfl, rfl⟩ (fun _ o hx ho h => ?_) (fun _ => Nat.zero_le _)
    ?_ (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · funext q
    show heldOf [(0x40, N)] q = heldOf [(0x40, N - 1)] q + (if q = 0x40 then 1 else 0) - 0
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; simp [h]
  · subst hx; cases ho; exact absurd h (by decide)
  · funext q; show single 0x40 q = 0 + (if q = 0x40 then 1 else 0) - 0; simp [single]
  · have : x = 0x40 := by
      rcases hx with hx | hx
      · by_cases e : x = 0x40
        · exact e
        · simp [t₀, t₁, V, H, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at hx
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst this
    exact .inr (.root (.inl (show 0 < 0 + caller 0x40 by decide)))

theorem decr : decRef r₁ = some r₁ := by decide

/-- The call's drop: a primitive `lean_dec_ref` at `LEAN_RC_STICKY_DROP`,
which skips, recording a `skippedDrop`. -/
theorem decStep (rd : ByteReader) :
    OwnStep A [] Q caller (single 0x40) (fun _ => 0) (t₁ rd) (t₂ rd) := by
  have hD : DecRefLive 0x40 (V r₁) (setRcBytes (setRcBytes rd r₀) r₁)
      (.ok (V r₁, setRcBytes (setRcBytes rd r₀) r₁)) := by
    refine ⟨bx r₁, r₁, rfl, decr, bx r₁, rfl, ?_, fun _ _ => rfl, setRcBytes_at _ _⟩
    show V r₁ = { V r₁ with heap := (H r₁).setRc 0x40 r₁ }
    rw [setRc_H]; rfl
  have hp := Prim.decRefLive (A := A) (s := (t₁ rd).g) (by show 1 ≤ heldOf [(0x40, N)] 0x40; decide)
    rfl decr (countWord _ r₁ range₁) hD
  have hL : ((t₁ rd).g.L ++ if (rawCount (bx r₁).1.rc).isSome ∧ r₁ = (bx r₁).1.rc then
      [.skippedDrop 0x40] else []) = [.skippedDrop 0x40] := by
    show ([] : List InFlight) ++ _ = _; decide
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, inv₂ rd, rfl, rfl, rfl, rfl, rfl⟩ (fun _ o hx ho h => ?_) (fun q => ?_)
    ?_ (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · funext q
    show heldOf [(0x40, N - 1)] q = heldOf [(0x40, N)] q + 0 - single 0x40 q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self, single_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; simp [single, h]
  · subst hx; cases ho; exact absurd h (by decide)
  · exact Nat.le_refl _
  · funext q; show (0 : Nat) = single 0x40 q + 0 - single 0x40 q; omega
  · have : x = 0x40 := by
      rcases hx with hx | hx
      · exact absurd rfl hx
      · simp at hx
    subst this
    exact .inr (.root (.inl (show 0 < single 0x40 0x40 + caller 0x40 by decide)))

def logS : List (Bool × Int) := [(true, r₀), (false, r₁)]

theorem skipsS : tempLogSkips 0x40 logS = [.skippedDrop 0x40] := by decide

/-- The run: the increment, then the drop that skips. -/
theorem run (rd : ByteReader) : TempRun A [] Q caller 0x40 (t₀ rd) [] 0 logS [] 0 (t₂ rd) := by
  have h₁ : TempRun A [] Q caller 0x40 (t₀ rd) [] 0 [(true, r₀)] [] 1 (t₁ rd) :=
    .inc (log := []) .done (incStep rd) (fun _ => rfl) (fun _ => rfl) rfl
      (by show (V r₁).heap = (H r₀).setRc 0x40 (incRefN r₀ 1); rw [incr, setRc_H]; rfl)
      (by show ([] : List InFlight) = [] ++ tempEntry 0x40 r₀ true; decide)
  exact .dec (log := [(true, r₀)]) h₁ (decStep rd) (fun _ => rfl) (fun _ => rfl) rfl
    ⟨r₁, decr, by show H r₁ = (H r₁).setRc 0x40 r₁; rw [setRc_H]⟩
    (by show [InFlight.skippedDrop 0x40] = [] ++ tempEntry 0x40 r₁ false; decide)

/-- The boundary of the labelled run: its residue is the one
`skippedDrop`, net `+1`; the invariant holds with it, and not without
it. -/
example (rd : ByteReader) : ∃ L₀, (t₂ rd).g.L.Perm (L₀ ++ [.skippedDrop 0x40]) ∧
    GlobalInv (t₂ rd).g.V (t₂ rd).g.held (L₀ ++ [.skippedDrop 0x40]) (t₂ rd).g.D ∧
    ¬ GlobalInv (t₂ rd).g.V (t₂ rd).g.held L₀ (t₂ rd).g.D := by
  obtain ⟨L₀, hL, hI, -, -, -⟩ := (run rd).boundary (discipline₀ rd) rfl
    (LeanObjectModelTests.BigTemp.tempWord_small (.inr (.inr rfl)))
  rw [skipsS] at hL hI
  have e : ∀ n m : Nat, n = 0 → m = 1 →
      List.replicate (n - min n m) (InFlight.skippedInc 0x40) ++
        List.replicate (m - min n m) (InFlight.skippedDrop 0x40) = [.skippedDrop 0x40] := by
    rintro _ _ rfl rfl; rfl
  have hi : ([InFlight.skippedDrop 0x40]).count (.skippedInc 0x40) = 0 := by decide
  have hd : ([InFlight.skippedDrop 0x40]).count (.skippedDrop 0x40) = 1 := by decide
  rw [e _ _ hi hd] at hI
  have hL₀ : L₀ = [] := by
    have := hL.length_eq
    simp only [t₂, List.length_append, List.length_cons, List.length_nil] at this
    exact List.length_eq_zero_iff.mp (by omega)
  subst hL₀
  refine ⟨[], hL, hI.mp (inv₂ rd), fun h => ?_⟩
  obtain ⟨⟨S, -, heq, -⟩, -⟩ := h
  have := heq 0x40 (bx r₁) N rfl nofun (by decide)
  rw [show (t₂ rd).g.V.heap = H r₁ from rfl, H_edges] at this
  simp [t₂, heldOf, ledgerAt_nil, N] at this

end LeanObjectModelTests.BigTempSticky

/-! ## A release checked before the count froze, committed after (OPSPLIT)

Another thread's `lean_dec_ref` of the box, split at its test
(`PendStep.relCheck`, `relCommit`): the test passed while the count was
above `LEAN_RC_STICKY_DROP`, and the add lands after the count froze, at
`LEAN_RC_STICKY`, with one increment skipped (`skippedInc`) and the
caller holding every reference the count records. The commit is a
`PendStep` from a well-formed state (`GlobalInv`, `LedgerWF`,
`PendingWF`). It is no `MtMove` (it raises a frozen count), the caller's
references are one more than the count after it (`RelyCount`'s floor in
its transitive form), and the count it leaves is in the sticky-drop
band, not frozen (`FrozenStays`, the band form). At
`LEAN_RC_STICKY_DROP` the same commit thaws an undercounted count: the
old `LedgerWF` (no undercounted object with a logical count) holds
before it and fails after it, and the new one excludes the state before
it (`rc + pendRel ≤ LEAN_RC_STICKY_DROP`). -/

namespace LeanObjectModelTests.BigTempRelease

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.BigTempSticky (bx A H V setRc_H apart countWord heldOf_self heldOf_ne H_only)

/-- The frozen count, and the references it records. -/
def rF : Int := Layout.rcSticky
def NF : Nat := 2 ^ 31 - 2 ^ 28

theorem rangeF : RcRange rF := by unfold RcRange rF; decide

/-- Before the commit: the count frozen at `NF` references, the ledger's
skipped increment one more, held by the caller (`NF`) and the releasing
thread (one, parked by its release record). -/
def gF (rd : ByteReader) : GState :=
  ⟨V rF, setRcBytes rd rF, heldOf [(0x40, NF + 1)], [.skippedInc 0x40], [], [], [], [], [],
    [.release 0 0x40]⟩

/-- After it: the count one higher, the releaser's reference spent. -/
def gF' (rd : ByteReader) : GState :=
  ⟨V (rF + 1), setRcBytes (setRcBytes rd rF) (rF + 1), heldOf [(0x40, NF)], [.skippedInc 0x40], [], [],
    [], [], [], []⟩

theorem invF (rd : ByteReader) : (gF rd).Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx rF)]) (hl := [(0x40, NF + 1)]) (L := [.skippedInc 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩

theorem invF' (rd : ByteReader) : (gF' rd).Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx (rF + 1))]) (hl := [(0x40, NF)]) (L := [.skippedInc 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩

theorem pendWF_F (rd : ByteReader) : (gF rd).PendingWF :=
  ⟨fun a => by simp [gF, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [gF, List.mem_singleton] at h; subst h; show 0 < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩

theorem ledgerWF_F (rd : ByteReader) : (gF rd).LedgerWF :=
  ⟨fun a o ho _ => by
    have e := H_only rF a (by rw [show H rF a = some o from ho]; rfl); subst e
    cases ho; rw [show (gF rd).pendRel 0x40 = 1 from rfl]; exact .inr (by decide),
   fun _ _ h => by simp [gF] at h⟩

/-- **The commit is a `PendStep`** (`relCommit`): the count is above
`LEAN_RC_STUCK_ST` and below `-1`, with no sticky test. -/
theorem commit_step (rd : ByteReader) :
    PendStep A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) (gF rd) (gF' rd) :=
  .relCommit (t := 0) (a := 0x40) (o := bx rF) (List.mem_singleton_self _)
    (by show 1 ≤ heldOf [(0x40, NF + 1)] 0x40; rw [heldOf_self]; omega) List.not_mem_nil rfl
    (by decide) (by decide) (countWord rd rF rangeF) (apart rF)
    ⟨bx rF, rfl, by show V (rF + 1) = { V rF with heap := (H rF).setRc 0x40 (rF + 1) }; rw [setRc_H]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (funext fun q => by
      show heldOf [(0x40, NF)] q = heldOf [(0x40, NF + 1)] q - if q = 0x40 then 1 else 0
      by_cases h : q = 0x40
      · subst h; rw [heldOf_self, heldOf_self]; simp
      · rw [heldOf_ne h, heldOf_ne h]; simp [h])
    rfl rfl rfl rfl rfl rfl (by simp [gF, gF'])

/-- **(i) The commit is no `MtMove`**: it raises a count at or below
`LEAN_RC_STICKY_DROP`, so another thread's step moves a protected count
by `CountMove`, not `MtMove` (`OtherStep.frame`, `Discipline.step`). -/
theorem commit_not_mtMove : RelMove rF (rF + 1) ∧ ¬ MtMove rF (rF + 1) :=
  ⟨⟨by decide, by decide, rfl⟩, fun h => by
    have := (h (by decide)).2.2 (by decide)
    omega⟩

/-- `RelyCount`'s floor before OPSPLIT. -/
def OldRelyCount (held : Nat) (rc rc' : Int) : Prop :=
  if Layout.rcStuckSt < rc ∧ rc < 0 then
    Layout.rcStuckSt < rc' ∧ rc' < 0 ∧ ((held : Int) ≤ -rc → (held : Int) ≤ -rc')
  else rc' = rc

/-- **(ii) The caller's references outnumber the count after the
commit**: the caller holds `NF`, the count records `NF` before and
`NF - 1` after, so the old floor fails, and the capped one holds, the
count staying at or below `LEAN_RC_STICKY_DROP`. -/
theorem commit_floor :
    (NF : Int) ≤ -rF ∧ ¬ OldRelyCount NF rF (rF + 1) ∧ RelyCount NF rF (rF + 1) := by
  refine ⟨by decide, fun h => ?_, ?_⟩
  · unfold OldRelyCount at h; revert h; decide
  · unfold RelyCount; decide

/-- `FrozenStays` before OPSPLIT. -/
def OldFrozenStays (log : List (Bool × Int)) : Prop :=
  ∀ l₁ l₂, log = l₁ ++ l₂ → (∃ e ∈ l₁, rcKind e.2 = .mtFrozen) → ∀ e ∈ l₂, rcKind e.2 = .mtFrozen

/-- Two drops of the box, around the commit. -/
def logR : List (Bool × Int) := [(false, rF), (false, rF + 1)]

/-- **The stale commit leaves the frozen band**: the count after it is in
the sticky-drop band, so the old `FrozenStays` fails on the drops around
it, and the band form holds. -/
theorem stale_commit : ¬ OldFrozenStays logR ∧ FrozenStays logR := by
  refine ⟨fun h => ?_, fun l₁ l₂ e _ x hx => ?_⟩
  · have := h [(false, rF)] [(false, rF + 1)] rfl ⟨_, List.mem_singleton_self _, by decide⟩ _
      (List.mem_singleton_self _)
    revert this; decide
  · have hx' : x ∈ logR := by rw [e]; exact List.mem_append_right _ hx
    simp only [logR, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ### At `LEAN_RC_STICKY_DROP`: the ledger's bound -/

def rS : Int := Layout.rcStickyDrop
def NS : Nat := 2 ^ 31 - 2 ^ 29

theorem rangeS : RcRange rS := by unfold RcRange rS; decide

def gS (rd : ByteReader) : GState :=
  ⟨V rS, setRcBytes rd rS, heldOf [(0x40, NS + 1)], [.skippedInc 0x40], [], [], [], [], [],
    [.release 0 0x40]⟩

def gS' (rd : ByteReader) : GState :=
  ⟨V (rS + 1), setRcBytes (setRcBytes rd rS) (rS + 1), heldOf [(0x40, NS)], [.skippedInc 0x40], [], [],
    [], [], [], []⟩

theorem invS (rd : ByteReader) : (gS rd).Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx rS)]) (hl := [(0x40, NS + 1)]) (L := [.skippedInc 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩

theorem commitS (rd : ByteReader) :
    PendStep A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) (gS rd) (gS' rd) :=
  .relCommit (t := 0) (a := 0x40) (o := bx rS) (List.mem_singleton_self _)
    (by show 1 ≤ heldOf [(0x40, NS + 1)] 0x40; rw [heldOf_self]; omega) List.not_mem_nil rfl
    (by decide) (by decide) (countWord rd rS rangeS) (apart rS)
    ⟨bx rS, rfl, by show V (rS + 1) = { V rS with heap := (H rS).setRc 0x40 (rS + 1) }; rw [setRc_H]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (funext fun q => by
      show heldOf [(0x40, NS)] q = heldOf [(0x40, NS + 1)] q - if q = 0x40 then 1 else 0
      by_cases h : q = 0x40
      · subst h; rw [heldOf_self, heldOf_self]; simp
      · rw [heldOf_ne h, heldOf_ne h]; simp [h])
    rfl rfl rfl rfl rfl rfl (by simp [gS, gS'])

/-- `LedgerWF`'s undercount clause before OPSPLIT. -/
def OldUndercount (g : GState) : Prop :=
  ∀ a o, g.V.heap a = some o → Undercounts g.L a → (rcKind o.1.rc).logical = none

/-- **The commit at `LEAN_RC_STICKY_DROP` thaws the undercounted count**:
the old clause holds before it and fails after it, so no step lemma keeps
it; the new clause (`GState.LedgerWF.bound`) excludes the state before
it, whose count with its release in flight exceeds
`LEAN_RC_STICKY_DROP`. -/
theorem commitS_ledger (rd : ByteReader) :
    OldUndercount (gS rd) ∧ ¬ OldUndercount (gS' rd) ∧ ¬ (gS rd).LedgerWF := by
  refine ⟨fun a o ho _ => ?_, fun h => ?_, fun h => ?_⟩
  · have e := H_only rS a (by rw [show H rS a = some o from ho]; rfl); subst e
    cases ho; decide
  · have := h 0x40 (bx (rS + 1)) rfl (.inl (List.mem_singleton_self _))
    revert this; decide
  · have := h.bound 0x40 (bx rS) rfl (.inl (List.mem_singleton_self _))
    rw [show (gS rd).pendRel 0x40 = 1 from rfl] at this
    revert this; decide

/-! ### (ii) in a run of the global state: `GRun.valueAt`'s guard

The commit above as another thread's step (`OtherStep`, `EnvStepP.pending`)
from a state of the discipline, the caller holding the `NF` references
the frozen count records: a one-step `GRun`. `GRun.valueAt` applies,
and the floor without its guard fails on it, the caller's references
being `-LEAN_RC_STICKY`'s, more than `-LEAN_RC_STICKY_DROP`'s. -/

open LeanObjectModelTests.BigTempSticky (Q)

def callerF : Nat → Nat := heldOf [(0x40, NF)]

def tF (rd : ByteReader) : RunState := ⟨gF rd, fun _ => 0, fun _ => False, fun _ => False, none⟩
def tF' (rd : ByteReader) : RunState := ⟨gF' rd, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem heapF_ne (rc : Int) {x : Nat} (h : x ≠ 0x40) : H rc x = none := by
  cases e : H rc x with
  | none => rfl
  | some o => exact absurd (H_only rc x (by rw [e]; rfl)) h

theorem disciplineF (rd : ByteReader) : Discipline Q callerF (tF rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := invF rd
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + heldOf [(0x40, NF)] q ≤ heldOf [(0x40, NF + 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; omega
    · rw [heldOf_ne h, heldOf_ne h]; omega
  committed q := by
    rw [GState.markHeld_nil rfl]
    show 0 + heldOf [(0x40, NF)] q + 0 + (if q = 0x40 then 1 else 0 : Nat) + 0 + 0 ≤
      heldOf [(0x40, NF + 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; simp
    · rw [heldOf_ne h, heldOf_ne h]; simp [h]
  pendWF := pendWF_F rd
  pendPublic := GState.pendPublic_of_marks
  ledgerWF := ledgerWF_F rd
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [tF, gF])
  deletions := .empty rfl rfl
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [tF, gF]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  winNotQ _ _ _ _ h := by simp [tF, gF] at h
  sharedClosed := GState.sharedClosed_of_ofList _

/-- The commit, another thread's step. -/
theorem envStepF (rd : ByteReader) :
    OtherStep A [] Q callerF (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) (tF rd) (tF' rd) where
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, tF, tF', gF, gF'] at hl ⊢
  step := .pending (commit_step rd) fun _ _ _ _ h => by simp [tF, tF', gF, gF'] at h
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    show (if q = 0x40 then 1 else 0 : Nat) + 0 + heldOf [(0x40, NF)] q ≤ heldOf [(0x40, NF + 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; split <;> omega
    · rw [heldOf_ne h, heldOf_ne h]; simp [h]
  notPending := RunState.notPending_of_nil rfl rfl fun q => by
    show (if q = 0x40 then 1 else 0 : Nat) + 0 + heldOf [(0x40, NF)] q ≤ heldOf [(0x40, NF + 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; split <;> omega
    · rw [heldOf_ne h, heldOf_ne h]; simp [h]
  mine_eq := rfl
  access x _ := by
    by_cases h : x = 0x40
    · subst h
      refine .inr (.inr (.inr (.inr (.inr ⟨commit_step rd, .release 0 0x40, List.mem_singleton_self _,
        by simp [tF, tF', gF, gF'], .root (.inl (by decide))⟩))))
    · exact .inl (heapF_ne rF h)
  stores x o' y hx' hlt := by
    by_cases h : x = 0x40
    · subst h; change H (rF + 1) 0x40 = some o' at hx'; cases hx'
      simp [bx, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt
    · change H (rF + 1) x = some o' at hx'; rw [heapF_ne _ h] at hx'; cases hx'
  notHeld x o ho h _ := by
    change H rF x = some o at ho
    have e := H_only rF x (by rw [ho]; rfl); subst e; cases ho; exact absurd h (by decide)
  visibleGain x o _ _ ho _ _ h _ := by
    change H rF x = some o at ho
    have e := H_only rF x (by rw [ho]; rfl); subst e; cases ho; exact absurd h (by decide)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule := OtherStep.staleRule_of fun _ _ _ _ => rfl
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame w hw _ := by change w ∈ ([] : List EdgeWriter) at hw; cases hw
  callMarks := rfl
  pend_eq := .inr (.inl (commit_step rd))
  pendFrame op hop y hy := by
    simp only [tF, gF, List.mem_singleton] at hop; subst hop
    simp [PendingOp.keptAt, PendingOp.nodes] at hy

/-- The one-step run. -/
theorem runF (rd : ByteReader) :
    GRun (OwnStep A [] Q callerF) (OtherStep A [] Q callerF) (fun _ => 0) (fun _ => 0) (tF rd) (tF' rd) :=
  .env (envStepF rd) (.done _)

theorem footprintF {a : Nat} (h : Footprint (H rF) 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    change H rF 0x40 = some _ at ho; cases ho
    simp [bx, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields, IsScalar] at hb

theorem footprintF' {a : Nat} (h : Footprint (H (rF + 1)) 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    change H (rF + 1) 0x40 = some _ at ho; cases ho
    simp [bx, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields, IsScalar] at hb

theorem footOfF : (H (rF + 1)).footOf 0x40 = H (rF + 1) := by
  funext a
  unfold LeanHeap.footOf
  by_cases h : a = 0x40
  · subst h
    have hf : Footprint (H (rF + 1)) 0x40 0x40 := Reachable.root ⟨rfl, by decide⟩
    simp [hf]
  · rw [heapF_ne _ h]; split <;> rfl

theorem publishedF : SafelyPublished A (H (rF + 1)) 0x40 LeanObjectModelTests.RelySteps.view := by
  unfold SafelyPublished; rw [footOfF]
  exact EncodesViewList.toView (S := [0x40]) (by decide) (by decide) fun _ h => .inl (by simp [h])

theorem boxedF : LeanRepr.boxed (H rF) (7 : UInt64) 0x40 :=
  ⟨by decide, (bx rF).1, rfl, rfl, rfl⟩

/-- **`GRun.valueAt` on the run**, and the old floor failing there: the
caller's `NF` references are the count's at the start and one more than
it at the end; what the run keeps is the capped floor, the count at or
below `LEAN_RC_STICKY_DROP` (`NF` being more than `-LEAN_RC_STICKY_DROP`). -/
theorem runF_valueAt (rd : ByteReader) :
    ValueAt A LeanObjectModelTests.RelySteps.view 0x40 (7 : UInt64) ∧
      (callerF 0x40 : Int) ≤ -(bx rF).1.rc ∧ ¬ (callerF 0x40 : Int) ≤ -(bx (rF + 1)).1.rc ∧
      ¬ (callerF 0x40 : Int) ≤ -Layout.rcStickyDrop ∧ (bx (rF + 1)).1.rc ≤ Layout.rcStickyDrop := by
  obtain ⟨hv, -, hk⟩ := (runF rd).valueAt (disciplineF rd) (fun _ h => footprintF h) boxedF publishedF
  obtain ⟨-, -, hfl⟩ := hk (by decide) _ _ rfl rfl (by decide) (by decide)
  have h1 : ¬ (callerF 0x40 : Int) ≤ -(bx (rF + 1)).1.rc := by decide
  exact ⟨hv, by decide, h1, by decide, hfl.resolve_left h1⟩

/-- `RelyCount`'s floor is capped, not dropped: a count at or below
`LEAN_RC_STICKY_DROP` (here one below it, recording all of the
`-LEAN_RC_STICKY_DROP + 1` references the call holds) stays there or
covers the references; it does not climb to `-1`. -/
example : ¬ RelyCount 1610612737 (-1610612737) (-1) := by unfold RelyCount; decide

/-! ### The release's life from no operation in flight: check, then abort at `-1`

At `-2`, held by thread `0` and one other: thread `0`'s drop tests the
count, which is above `LEAN_RC_STICKY_DROP`, and parks its reference
(`relCheck`, from an empty `pend`). The other reference is dropped
(`-1`, `drop_step`, the record kept); the commit's count premise fails
there (no `relCommit`), and the
abort closes the record, its reference the last, unconsumed, for the
thread's whole drop to free (`relAbort`). -/

def gC₀ (rd : ByteReader) : GState :=
  ⟨V (-2), setRcBytes rd (-2), heldOf [(0x40, 2)], [], [], [], [], [], [], []⟩
def gC₁ (rd : ByteReader) : GState :=
  ⟨V (-2), setRcBytes rd (-2), heldOf [(0x40, 2)], [], [], [], [], [], [], [.release 0 0x40]⟩
def gA₀ (rd : ByteReader) : GState :=
  ⟨V (-1), setRcBytes (setRcBytes rd (-2)) (-1), heldOf [(0x40, 1)], [], [], [], [], [], [],
    [.release 0 0x40]⟩
def gA₁ (rd : ByteReader) : GState :=
  ⟨V (-1), setRcBytes (setRcBytes rd (-2)) (-1), heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

theorem range₂ : RcRange (-2) := by unfold RcRange; decide

theorem invC (rd : ByteReader) : (gC₁ rd).Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx (-2))]) (hl := [(0x40, 2)]) (L := []) (D := [])
    (by decide), fun _ h => nomatch h⟩

theorem invA (rd : ByteReader) : (gA₀ rd).Inv ∧ (gA₁ rd).Inv :=
  ⟨⟨globalCount_of_check (l := [(0x40, bx (-1))]) (hl := [(0x40, 1)]) (L := []) (D := [])
    (by decide), fun _ h => nomatch h⟩,
   ⟨globalCount_of_check (l := [(0x40, bx (-1))]) (hl := [(0x40, 1)]) (L := []) (D := [])
    (by decide), fun _ h => nomatch h⟩⟩

theorem pendWF_C (rd : ByteReader) : (gC₁ rd).PendingWF :=
  ⟨fun a => by simp [gC₁, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [gC₁, List.mem_singleton] at h; subst h; show 0 < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩

/-- **The check opens the record** from no operation in flight. -/
theorem check_step (rd : ByteReader) : PendStep A (fun _ => 0) (fun _ => 0) (gC₀ rd) (gC₁ rd) :=
  .relCheck (t := 0) (a := 0x40) (o := bx (-2)) (by decide) (fun h => nomatch h) List.not_mem_nil rfl
    (countWord rd (-2) range₂) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The other reference is dropped while the first stays parked**: a
primitive `lean_dec_ref` of the other thread's reference, `-2` to `-1`,
which writes and skips nothing, the record kept (`EnvPrim`). -/
theorem drop_step (rd : ByteReader) : EnvPrim A (single 0x40) (fun _ => 0) (gC₁ rd) (gA₀ rd) := by
  have hD : DecRefLive 0x40 (V (-2)) (setRcBytes rd (-2))
      (.ok (V (-1), setRcBytes (setRcBytes rd (-2)) (-1))) := by
    refine ⟨bx (-2), -1, rfl, by decide, bx (-2), rfl, ?_, setRcBytes_writes _ _, setRcBytes_at _ _⟩
    show V (-1) = { V (-2) with heap := (H (-2)).setRc 0x40 (-1) }
    rw [setRc_H]; rfl
  have hp := Prim.decRefLive (A := A) (s := gC₁ rd) (a := 0x40)
    (by show 1 ≤ heldOf [(0x40, 2)] 0x40; rw [heldOf_self]; omega) rfl (show decRef (bx (-2)).1.rc = some (-1) by decide)
    (countWord rd (-2) range₂) hD
  have hL : ((gC₁ rd).L ++ if (rawCount (bx (-2)).1.rc).isSome ∧ (-1 : Int) = (bx (-2)).1.rc then
      [InFlight.skippedDrop 0x40] else []) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  refine ⟨hp, ?_, rfl, (invA rd).1, rfl, rfl, rfl, rfl, rfl⟩
  funext q
  show heldOf [(0x40, 1)] q = heldOf [(0x40, 2)] q + 0 - single 0x40 q
  by_cases e : q = 0x40
  · subst e; rw [heldOf_self, heldOf_self]; decide
  · rw [heldOf_ne e, heldOf_ne e]; simp [single, e]

/-- At `-1` no commit applies (its count premise fails), and the abort
closes the record, leaving the thread's reference, the last, held. -/
theorem abort_step (rd : ByteReader) :
    (¬ ∃ o, (gA₀ rd).V.heap 0x40 = some o ∧ Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1) ∧
      PendStep A (fun _ => 0) (fun _ => 0) (gA₀ rd) (gA₁ rd) ∧ (gA₁ rd).held 0x40 = 1 ∧
      (gA₁ rd).pend = [] := by
  refine ⟨fun ⟨o, ho, _, h⟩ => ?_, .relAbort (t := 0) (a := 0x40) (List.mem_singleton_self _)
    (fun o ho h => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, heldOf_self 1, rfl⟩
  · change H (-1) 0x40 = some o at ho; cases ho; exact absurd h (by decide)
  · change H (-1) 0x40 = some o at ho; cases ho; exact absurd h.2 (by decide)

end LeanObjectModelTests.BigTempRelease

/-! ## Two temporary pairs: a leak and a cancelled pair

From `LEAN_RC_STICKY + 1` (the sticky-drop band) the call's first
increment writes, carrying the count to `LEAN_RC_STICKY` (frozen), and
its drop skips; its second increment and drop both skip. The log's
three entries, a `skippedDrop`, a `skippedInc` and a `skippedDrop`,
reduce at the boundary (`TempRun.boundary`) to one `skippedDrop`: the
second pair cancels, the first's leak stays. -/

namespace LeanObjectModelTests.BigTempCancel

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at)
open LeanObjectModelTests.BigTempSticky (A bx H V caller Q apart countWord setRc_H heldOf_ne heldOf_self)

/-- The bytes with the box's count `rc`, nothing else. -/
def rdOf (rc : Int) : ByteReader := setRcBytes (fun _ => none) rc

theorem rdOf_writes (rc rc' : Int) : WritesOnly (rdOf rc) (rdOf rc') 0x40 4 := by
  intro x hx
  have hc : ¬(0x40 ≤ x ∧ x < 0x44) := by omega
  simp [rdOf, setRcBytes, hc]

def st (rc : Int) (h : Nat) (m : Nat → Nat) (L : List InFlight) : RunState :=
  ⟨⟨V rc, rdOf rc, heldOf [(0x40, h)], L, [], [], [], [], [], []⟩, m, fun _ => False, fun _ => False, none⟩

theorem only {rc rc' : Int} {x : Nat} (hx : (V rc').heap x ≠ (V rc).heap x) : x = 0x40 := by
  by_cases e : x = 0x40
  · exact e
  · simp [V, H, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at hx

/-- The call's temporary increment, as a primitive step. -/
theorem incG {rc : Int} {h : Nat} {L : List InFlight} (hr : RcRange rc) (hneg : rc < 0)
    (hinv : (st (incRefN rc 1) (h + 1) (single 0x40)
      (L ++ List.replicate (incSkipped rc 1) (.skippedInc 0x40))).g.Inv) :
    OwnStep A [] Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (st rc h (fun _ => 0) L)
      (st (incRefN rc 1) (h + 1) (single 0x40)
        (L ++ List.replicate (incSkipped rc 1) (.skippedInc 0x40))) := by
  have hI : IncRefN 0x40 1 (V rc) (rdOf rc) (.ok (V (incRefN rc 1), rdOf (incRefN rc 1))) := by
    refine ⟨bx rc, rfl, ?_, rdOf_writes _ _, setRcBytes_at _ _⟩
    show V (incRefN rc 1) = { V rc with heap := (H rc).setRc 0x40 (incRefN rc 1) }
    rw [setRc_H]; rfl
  have hp := Prim.incRefN (A := A) (s := (st rc h (fun _ => 0) L).g) (fun h => by cases h) rfl hr
    (countWord _ rc hr) (fun _ _ _ => apart rc) (by decide) hI
  refine .prim ⟨hp, ?_, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩ (fun _ o hx ho h => ?_) (fun _ => Nat.zero_le _)
    ?_ (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · funext q
    show heldOf [(0x40, h + 1)] q = heldOf [(0x40, h)] q + (if q = 0x40 then 1 else 0) - 0
    by_cases e : q = 0x40
    · subst e; rw [heldOf_self, heldOf_self]; simp
    · rw [heldOf_ne e, heldOf_ne e]; simp [e]
  · subst hx; cases ho; exact absurd h (show ¬ 0 < rc by omega)
  · funext q; show single 0x40 q = 0 + (if q = 0x40 then 1 else 0) - 0; simp [single]
  · have : x = 0x40 := by
      rcases hx with hx | hx
      · exact only hx
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst this
    exact .inr (.root (.inl (show 0 < 0 + caller 0x40 by decide)))

/-- The call's temporary drop, freeing nothing, as a primitive step. -/
theorem decG {rc rc' : Int} {h : Nat} {L : List InFlight} (hr : RcRange rc) (hneg : rc < 0)
    (hd : decRef rc = some rc')
    (hinv : (st rc' h (fun _ => 0)
      (L ++ if (rawCount rc).isSome ∧ rc' = rc then [.skippedDrop 0x40] else [])).g.Inv) :
    OwnStep A [] Q caller (single 0x40) (fun _ => 0) (st rc (h + 1) (single 0x40) L)
      (st rc' h (fun _ => 0)
        (L ++ if (rawCount rc).isSome ∧ rc' = rc then [.skippedDrop 0x40] else [])) := by
  have hD : DecRefLive 0x40 (V rc) (rdOf rc) (.ok (V rc', rdOf rc')) := by
    refine ⟨bx rc, rc', rfl, hd, bx rc, rfl, ?_, rdOf_writes _ _, setRcBytes_at _ _⟩
    show V rc' = { V rc with heap := (H rc).setRc 0x40 rc' }
    rw [setRc_H]; rfl
  have hp := Prim.decRefLive (A := A) (s := (st rc (h + 1) (single 0x40) L).g)
    (by show 1 ≤ heldOf [(0x40, h + 1)] 0x40; rw [heldOf_self]; omega) rfl hd (countWord _ rc hr) hD
  refine .prim ⟨hp, ?_, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩ (fun _ o hx ho h => ?_) (fun q => Nat.le_refl _)
    ?_ (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · funext q
    show heldOf [(0x40, h)] q = heldOf [(0x40, h + 1)] q + 0 - single 0x40 q
    by_cases e : q = 0x40
    · subst e; rw [heldOf_self, heldOf_self, single_self]; omega
    · rw [heldOf_ne e, heldOf_ne e]; simp [single, e]
  · subst hx; cases ho; exact absurd h (show ¬ 0 < rc by omega)
  · funext q; show (0 : Nat) = single 0x40 q + 0 - single 0x40 q; omega
  · have : x = 0x40 := by
      rcases hx with hx | hx
      · exact only hx
      · simp at hx
    subst this
    exact .inr (.root (.inl (show 0 < single 0x40 0x40 + caller 0x40 by decide)))

def c₀ : Int := Layout.rcSticky + 1
def c₁ : Int := Layout.rcSticky

/-- The references at `LEAN_RC_STICKY`. -/
def K : Nat := 2 ^ 31 - 2 ^ 28

example : rcKind c₀ = .mtStickyDrop ∧ rcKind c₁ = .mtFrozen := by decide

theorem inc₀ : incRefN c₀ 1 = c₁ := by decide
theorem inc₁ : incRefN c₁ 1 = c₁ := by decide
theorem dec₁ : decRef c₁ = some c₁ := by decide
theorem range₀ : RcRange c₀ := by unfold RcRange c₀; decide
theorem range₁ : RcRange c₁ := by unfold RcRange c₁; decide

def sD : InFlight := .skippedDrop 0x40
def sI : InFlight := .skippedInc 0x40

theorem inv (rc : Int) (h : Nat) (m : Nat → Nat) (L : List InFlight)
    (hc : Check [(0x40, bx rc)] [(0x40, h)] L []) : (st rc h m L).g.Inv :=
  ⟨globalCount_of_check hc, fun _ h => nomatch h⟩

theorem discipline₀ : Discipline Q caller (st c₀ (K - 1) (fun _ => 0) []) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv _ _ _ _ (by decide)
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, K - 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, K - 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [st])
  deletions := .empty rfl rfl
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [st]) fun _ _ => by simp [st]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩

def logC : List (Bool × Int) := [(true, c₀), (false, c₁), (true, c₁), (false, c₁)]

theorem skipsC : tempLogSkips 0x40 logC = [sD, sI, sD] := by decide

/-- The run of the two pairs. -/
theorem run : TempRun A [] Q caller 0x40 (st c₀ (K - 1) (fun _ => 0) []) [] 0 logC [] 0
    (st c₁ (K - 1) (fun _ => 0) [sD, sI, sD]) := by
  have hs₁ := incG (h := K - 1) (L := []) range₀ (by decide) (by rw [inc₀]; exact inv _ _ _ _ (by decide))
  rw [inc₀, show K - 1 + 1 = K by decide,
    show ([] : List InFlight) ++ List.replicate (incSkipped c₀ 1) (.skippedInc 0x40) = [] by decide] at hs₁
  have hs₂ := decG (h := K - 1) (L := []) range₁ (by decide) dec₁ (inv _ _ _ _ (by decide))
  rw [show K - 1 + 1 = K by decide,
    show (([] : List InFlight) ++ if (rawCount c₁).isSome ∧ c₁ = c₁ then [.skippedDrop 0x40] else []) =
      [sD] by decide] at hs₂
  have hs₃ := incG (h := K - 1) (L := [sD]) range₁ (by decide) (by rw [inc₁]; exact inv _ _ _ _ (by decide))
  rw [inc₁, show K - 1 + 1 = K by decide,
    show [sD] ++ List.replicate (incSkipped c₁ 1) (.skippedInc 0x40) = [sD, sI] by decide] at hs₃
  have hs₄ := decG (h := K - 1) (L := [sD, sI]) range₁ (by decide) dec₁ (inv _ _ _ _ (by decide))
  rw [show K - 1 + 1 = K by decide,
    show ([sD, sI] ++ if (rawCount c₁).isSome ∧ c₁ = c₁ then [.skippedDrop 0x40] else []) =
      [sD, sI, sD] by decide] at hs₄
  have r₁ : TempRun A [] Q caller 0x40 (st c₀ (K - 1) (fun _ => 0) []) [] 0 [(true, c₀)] [] 1
      (st c₁ K (single 0x40) []) :=
    .inc (log := []) .done hs₁ (fun _ => rfl) (fun _ => rfl) rfl (by show (V c₁).heap = (H c₀).setRc 0x40 (incRefN c₀ 1); rw [inc₀, setRc_H]; rfl)
      (by decide)
  have r₂ : TempRun A [] Q caller 0x40 (st c₀ (K - 1) (fun _ => 0) []) [] 0 [(true, c₀), (false, c₁)]
      [] 0 (st c₁ (K - 1) (fun _ => 0) [sD]) :=
    .dec (log := [(true, c₀)]) r₁ hs₂ (fun _ => rfl) (fun _ => rfl) rfl ⟨c₁, dec₁, by show (V c₁).heap = (H c₁).setRc 0x40 c₁; rw [setRc_H]; rfl⟩ (by decide)
  have r₃ : TempRun A [] Q caller 0x40 (st c₀ (K - 1) (fun _ => 0) []) [] 0
      [(true, c₀), (false, c₁), (true, c₁)] [] 1 (st c₁ K (single 0x40) [sD, sI]) :=
    .inc (log := [(true, c₀), (false, c₁)]) r₂ hs₃ (fun _ => rfl) (fun _ => rfl) rfl
      (by show (V c₁).heap = (H c₁).setRc 0x40 (incRefN c₁ 1); rw [inc₁, setRc_H]; rfl) (by decide)
  exact .dec (log := [(true, c₀), (false, c₁), (true, c₁)]) r₃ hs₄ (fun _ => rfl) (fun _ => rfl) rfl
    ⟨c₁, dec₁, by show (V c₁).heap = (H c₁).setRc 0x40 c₁; rw [setRc_H]; rfl⟩ (by decide)

theorem tempWordC : TempWord (logC.map Prod.fst) := fun k => by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [logC, tempExcess, tempDepth] <;> decide

/-- **The cancellation**: the boundary's residue of the three entries is
one `skippedDrop` (the second pair erased), and the invariant holds with
it in their place. -/
example : ∃ L₀, L₀ = [] ∧
    GlobalInv (V c₁) (heldOf [(0x40, K - 1)]) (L₀ ++ [sD]) [] := by
  obtain ⟨L₀, hL, hI, -, -, hR⟩ := run.boundary discipline₀ rfl tempWordC
  rw [skipsC] at hL hI hR
  have hL₀ : L₀ = [] := by
    have := hL.length_eq
    simp only [st, List.length_append, List.length_cons, List.length_nil] at this
    exact List.length_eq_zero_iff.mp (by omega)
  have e : List.replicate ([sD, sI, sD].count (.skippedInc 0x40) -
      min ([sD, sI, sD].count (.skippedInc 0x40)) ([sD, sI, sD].count (.skippedDrop 0x40)))
      (InFlight.skippedInc 0x40) ++
      List.replicate ([sD, sI, sD].count (.skippedDrop 0x40) -
        min ([sD, sI, sD].count (.skippedInc 0x40)) ([sD, sI, sD].count (.skippedDrop 0x40)))
        (InFlight.skippedDrop 0x40) = [sD] := by decide
  rw [e] at hI
  exact ⟨L₀, hL₀, hI.mp (inv _ _ _ _ (by decide))⟩

/-- **The sign with a skipped increment** (`TempRun.boundary_sign`):
`i = 1`, `d = 2`; the log is `SkipsOrdered` (the second pair's skipped
increment followed by a skipped drop), `i ≤ d`, and the residue `d - i`
is the one `skippedDrop`, the skipped pair cancelled. -/
example : SkipsOrdered 0x40 logC ∧ (tempLogSkips 0x40 logC).count (.skippedInc 0x40) = 1 ∧
    (tempLogSkips 0x40 logC).count (.skippedDrop 0x40) = 2 ∧ ∃ L₀, L₀ = [] ∧
      GlobalInv (V c₁) (heldOf [(0x40, K - 1)]) (L₀ ++ [sD]) [] := by
  obtain ⟨hSO, -, L₀, hL, hI, -⟩ := run.boundary_sign discipline₀ rfl tempWordC (by decide)
  refine ⟨hSO, by rw [skipsC]; decide, by rw [skipsC]; decide, ?_⟩
  rw [skipsC] at hL hI
  have hL₀ : L₀ = [] := by
    have := hL.length_eq
    simp only [st, List.length_append, List.length_cons, List.length_nil] at this
    exact List.length_eq_zero_iff.mp (by omega)
  have e : List.replicate ([sD, sI, sD].count (.skippedDrop 0x40) - [sD, sI, sD].count (.skippedInc 0x40))
      (InFlight.skippedDrop 0x40) = [sD] := by decide
  rw [e] at hI
  exact ⟨L₀, hL₀, hI.mp (inv _ _ _ _ (by decide))⟩

end LeanObjectModelTests.BigTempCancel

/-! ## A temporary stored in an object of the call's own

The call increments the box (`RelySteps`' box of `7`, at the live count
`-3`), stores that temporary in a new constructor `P` of its own
(`TempRun.store`: `AllocStep.adopt` of a block the call allocated, `P`
holding the box's reference and the call the one to `P`), another
thread drops a reference of its own to the box (`TempRun.env`), and the
call drops `P` (`TempRun.dropStored`: one `Prim.decRef` deleting `P`
and decrementing the box, logged as the stored temporary's drop). While
`P` holds it, the window has the non-empty holder list `[P]`
(`TempRun.bigTempLive`: `P` the call's exclusively, its edge to the box
the open temporary); at the end the log is closed and the residue is
empty, every step at a live count (`TempRun.boundary_sign`). -/

namespace LeanObjectModelTests.BigTempStored

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box P l₀ V₀ held₀ caller other Q footprint setRcBytes
  setRcBytes_at setRcBytes_writes pre drop skips wf₀ H₁ V₁ held₁)

abbrev A : AddrProfile := .aarch64_va48

/-- The block the call allocated for `P`. -/
def blk : Nat × Nat := (0x400, 16)

theorem P_extent : P.extent = 16 := by decide

/-- The box alone, at the count `rc`, the block pending. -/
def Hb (rc : Int) : LeanHeap := .ofList [(0x40, box rc)]
def Wp (rc : Int) : AllocView := ⟨Hb rc, [blk], [(0x40, 16)]⟩

/-- After the store: `P` published over the block. -/
def V₂ : AllocView := (Wp (-4)).publish 0x400 P

theorem Hb_ne (rc : Int) {x : Nat} (h : x ≠ 0x40) : Hb rc x = none := by
  have hb : (x == 0x40) = false := beq_false_of_ne h
  simp [Hb, LeanHeap.ofList, List.lookup, hb]

theorem setRc_Hb (rc rc' : Int) : (Hb rc).setRc 0x40 rc' = Hb rc' := by
  funext x
  by_cases h : x = 0x40
  · subst h; simp [LeanHeap.setRc, Hb, LeanHeap.ofList, LeanObjectModelTests.RelySteps.box]
  · simp [LeanHeap.setRc, h, Hb_ne _ h]

theorem V₂_heap (x : Nat) : V₂.heap x = if x = 0x400 then some P else Hb (-4) x := rfl

/-- The other thread's drop of the box leaves `RelySteps`' entry view. -/
theorem V₃_eq : { V₂ with heap := V₂.heap.setRc 0x40 (-3) } = V₀ := by
  have hH : V₂.heap.setRc 0x40 (-3) = V₀.heap := by
    funext x
    by_cases h1 : x = 0x400
    · subst h1; rfl
    by_cases h2 : x = 0x40
    · subst h2; rfl
    · have e1 : (x == 0x400) = false := beq_false_of_ne h1
      have e2 : (x == 0x40) = false := beq_false_of_ne h2
      simp [LeanHeap.setRc, V₂_heap, h1, h2, Hb_ne _ h2, V₀, l₀, LeanHeap.ofList, List.lookup, e1, e2]
  show AllocView.mk (V₂.heap.setRc 0x40 (-3)) V₂.pending V₂.blocks =
    ⟨V₀.heap, [], [(0x400, 16), (0x40, 16)]⟩
  rw [hH, show V₂.pending = [] by decide, show V₂.blocks = [(0x400, 16), (0x40, 16)] by decide]

/-- The states: entry (the caller's and two other threads' references to
the box, the block the call's), after the increment, after the store,
after the other thread's drop (`RelySteps`' entry, the call holding
`P`), after the call's drop of `P`. -/
def u₀ (rd : ByteReader) : RunState :=
  ⟨⟨Wp (-3), rd, heldOf [(0x40, 3)], [], [], [], [blk], [], [], []⟩, fun _ => 0, (· = blk), fun _ => False, none⟩
def u₁ (rd : ByteReader) : RunState :=
  ⟨⟨Wp (-4), setRcBytes rd (-4), heldOf [(0x40, 4)], [], [], [], [blk], [], [], []⟩, heldOf [(0x40, 1)],
    (· = blk), fun _ => False, none⟩
def u₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd (-4), heldOf [(0x400, 1), (0x40, 3)], [], [], [], [], [], [], []⟩, other,
    fun _ => False, fun _ => False, none⟩
def u₃ (rd : ByteReader) : RunState :=
  ⟨⟨V₀, rd, held₀, [], [], [], [], [], [], []⟩, other, fun _ => False, fun _ => False, none⟩
def u₄ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, setRcBytes rd (-2), fun q => held₀ q + (fun _ => 0) q - single 0x400 q, [] ++ [], [], [], [],
    [], [], []⟩, fun q => other q + (fun _ => 0) q - single 0x400 q,
        fun _ => False, fun _ => False, none⟩

theorem heldOf1 {a n q : Nat} (h : q ≠ a) : heldOf [(a, n)] q = 0 := by
  have hb : (q == a) = false := beq_false_of_ne h
  simp [heldOf, List.lookup, hb]

theorem heldOf1_self (a n : Nat) : heldOf [(a, n)] a = n := by simp [heldOf, List.lookup]

theorem heldOf2 {n m q : Nat} (h1 : q ≠ 0x400) (h2 : q ≠ 0x40) :
    heldOf [(0x400, n), (0x40, m)] q = 0 := by
  have e1 : (q == 0x400) = false := beq_false_of_ne h1
  have e2 : (q == 0x40) = false := beq_false_of_ne h2
  simp [heldOf, List.lookup, e1, e2]

theorem rcBytes₀ {rd : ByteReader} (hV : V₀.WF A rd) : BytesAt rd 0x40 (rcBytes (-3)) :=
  (hV.1.objAt (show V₀.heap 0x40 = some (box (-3)) from rfl)).rcBytes

theorem apart (rc : Int) : (Wp rc).CountApart 0x40 := by
  refine ⟨fun d od hd hne => absurd hd (by show ¬ Hb rc d = some od; rw [Hb_ne _ hne]; simp), fun q hq => ?_,
    fun b hb hne => ?_⟩
  · simp [Wp, blk] at hq; subst hq; omega
  · simp [Wp] at hb; subst hb; exact absurd rfl hne

theorem apart₂ : V₂.CountApart 0x40 := by
  refine ⟨fun d od hd hne => ?_, fun q hq => ?_, fun b hb hne => ?_⟩
  · rw [V₂_heap] at hd
    split at hd
    · subst_vars; cases hd; omega
    · exact absurd hd (by show ¬ Hb (-4) d = some od; rw [Hb_ne _ hne]; simp)
  · simp [V₂, AllocView.publish, Wp, P_extent, blk] at hq
  · simp [V₂, AllocView.publish, Wp, P_extent] at hb
    rcases hb with rfl | rfl
    · omega
    · exact absurd rfl hne

theorem discipline₀ (rd : ByteReader) : Discipline Q caller (u₀ rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := [(0x40, box (-3))]) (hl := [(0x40, 3)]) (L := []) (D := [])
    (by decide), fun _ h => nomatch h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ heldOf [(0x40, 3)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp only [caller, heldOf1 h]; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ heldOf [(0x40, 3)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp only [caller, heldOf1 h]; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by obtain rfl := footprint ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by obtain rfl := footprint ha; exact .root (by decide)
  owned a o ha ho h := by obtain rfl := footprint ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [u₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · subst h; simp [u₀]
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [u₀]) fun _ _ => by simp [u₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The call's increment of the box: `-3` to `-4`, a write, no skip. -/
theorem incStep {rd : ByteReader} (hV : V₀.WF A rd) :
    OwnStep A [] Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (u₀ rd) (u₁ rd) := by
  have hI : IncRefN 0x40 1 (Wp (-3)) rd (.ok (Wp (-4), setRcBytes rd (-4))) := by
    refine ⟨box (-3), rfl, ?_, setRcBytes_writes _ _, ?_⟩
    · show Wp (-4) = { Wp (-3) with heap := (Hb (-3)).setRc 0x40 (incRefN (-3) 1) }
      rw [show incRefN (-3) 1 = -4 by decide, setRc_Hb]; rfl
    · show BytesAt _ _ (rcBytes (incRefN (-3) 1)); rw [show incRefN (-3) 1 = -4 by decide]
      exact setRcBytes_at _ _
  have hp := Prim.incRefN (A := A) (s := (u₀ rd).g) (a := 0x40) (fun h => by cases h) rfl
    (by unfold RcRange; decide)
    ⟨box (-3), rfl, by decide, by unfold RcRange; decide, rcBytes₀ hV, by decide, fun _ => apart _⟩
    (fun _ _ _ => apart _) (by decide) hI
  have hL : (u₀ rd).g.L ++ List.replicate (incSkipped (box (-3)).1.rc 1) (.skippedInc 0x40) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, ⟨globalCount_of_check (l := [(0x40, box (-4))]) (hl := [(0x40, 4)])
      (L := []) (D := []) (by decide), fun _ h => nomatch h⟩, rfl, rfl, rfl, rfl, rfl⟩
    (fun x o hx ho h => ?_) (fun _ => Nat.zero_le _) ?_ (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · funext q
    show heldOf [(0x40, 4)] q = heldOf [(0x40, 3)] q + (if q = 0x40 then 1 else 0) - 0
    by_cases h : q = 0x40
    · subst h; decide
    · simp [heldOf1 h, h]
  · obtain rfl := footprint hx; cases ho; exact absurd h (by decide)
  · funext q
    show heldOf [(0x40, 1)] q = 0 + (if q = 0x40 then 1 else 0) - 0
    by_cases h : q = 0x40
    · subst h; decide
    · simp [heldOf1 h, h]
  · have : x = 0x40 := by
      rcases hx with hx | hx
      · by_cases e : x = 0x40
        · exact e
        · exact absurd (show (u₁ rd).g.V.heap x = (u₀ rd).g.V.heap x by
            show Hb (-4) x = Hb (-3) x; rw [Hb_ne _ e, Hb_ne _ e]) hx
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst this
    exact .inr (.root (.inl (show 0 < 0 + caller 0x40 by decide)))

/-- The adoption of the block as `P`. -/
theorem adoptStep {rd : ByteReader} (hV : V₀.WF A rd) :
    AllocStep A (fun q => P.2.refs.count q) (single 0x400) (u₁ rd).g (u₂ rd).g := by
  have hobj : ObjAt A rd 0x400 P := hV.1.objAt (show V₀.heap 0x400 = some P from rfl)
  have hobj' : ObjAt A (setRcBytes rd (-4)) 0x400 P := hobj.frame fun x h1 _ => by
    simp only [setRcBytes]; split
    · omega
    · rfl
  have hcnt : ∀ q, P.2.refs.count q = if q = 0x40 then 1 else 0 := fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · rw [show P.2.refs = [0x40] by decide, ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact List.count_eq_zero.mpr fun hm => h (List.mem_singleton.mp hm)
  refine .adopt (p := 0x400) (o := P) (by simp [u₁, P_extent, blk]) (by simp [u₁, Wp, P_extent, blk])
      (show Hb (-4) 0x400 = none from Hb_ne _ (by decide)) hobj.2.1 rfl (fun q => ?_) rfl rfl ?_ rfl rfl
      rfl (show ([] : List (Nat × Nat)) = [blk].erase (0x400, P.extent) by rw [P_extent]; decide)
      rfl trivial
  · rw [hcnt]; show _ ≤ heldOf [(0x40, 4)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [h]
  · funext q
    show heldOf [(0x400, 1), (0x40, 3)] q = heldOf [(0x40, 4)] q + single 0x400 q - P.2.refs.count q
    rw [hcnt]
    by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [heldOf2 h1 h2, heldOf1 h2, single_ne h1, h2]

/-- The store: the block adopted as `P`, holding the call's temporary. -/
theorem storeStep {rd : ByteReader} (hV : V₀.WF A rd) :
    OwnStep A [] Q caller (fun q => P.2.refs.count q) (single 0x400) (u₁ rd) (u₂ rd) := by
  have hobj : ObjAt A rd 0x400 P := hV.1.objAt (show V₀.heap 0x400 = some P from rfl)
  have hobj' : ObjAt A (setRcBytes rd (-4)) 0x400 P := hobj.frame fun x h1 _ => by
    simp only [setRcBytes]; split
    · omega
    · rfl
  have hcnt : ∀ q, P.2.refs.count q = if q = 0x40 then 1 else 0 := fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · rw [show P.2.refs = [0x40] by decide, ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact List.count_eq_zero.mpr fun hm => h (List.mem_singleton.mp hm)
  refine .alloc (adoptStep hV)
    (fun q => ?_) ?_ (fun b hb hnm => ?_) ?_ rfl (fun x o hx hx' => ?_) (fun x o hq _ _ => ?_) rfl (GState.callIdle_nil rfl) rfl
  · rw [hcnt]; show _ ≤ heldOf [(0x40, 1)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [h]
  · funext q
    show other q = heldOf [(0x40, 1)] q + single 0x400 q - P.2.refs.count q
    rw [hcnt]
    by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [other, heldOf1 h1, heldOf1 h2, single_ne h1, h2]
  · simp [u₁] at hb; exact absurd hb hnm
  · funext b; simp [u₁, u₂]
  · show ObjAt A (setRcBytes rd (-4)) x o ∧ ZeroPadded (setRcBytes rd (-4)) x o
    change V₂.heap x = some o at hx'
    rw [V₂_heap] at hx'
    split at hx'
    · subst_vars; cases hx'
      refine ⟨hobj', fun objs sc h y h1 h2 => ?_⟩
      cases h; simp [P_extent, Layout.ctorObjsOff] at h1 h2; omega
    · exact absurd hx' (by rw [show (u₁ rd).g.V.heap x = Hb (-4) x from rfl] at hx; rw [hx]; simp)
  · obtain rfl := footprint hq; rfl

/-- The other thread's drop of a reference of its own to the box: `-4` to
`-3`, a write, no skip; it cannot reach `P`, which the call holds. -/
theorem envStep {rd : ByteReader} (hV : V₀.WF A rd) :
    OtherStep A [] Q caller (single 0x40) (fun _ => 0) (u₂ rd) (u₃ rd) := by
  have hD : DecRefLive 0x40 V₂ (setRcBytes rd (-4)) (.ok (V₀, rd)) := by
    refine ⟨box (-4), -3, rfl, by decide, box (-4), rfl, V₃_eq.symm, fun x hx => ?_, rcBytes₀ hV⟩
    simp only [setRcBytes]; split
    · omega
    · rfl
  have hp := Prim.decRefLive (A := A) (s := (u₂ rd).g) (a := 0x40)
    (show 1 ≤ heldOf [(0x400, 1), (0x40, 3)] 0x40 by decide) rfl
    (show decRef (box (-4)).1.rc = some (-3) by decide)
    ⟨box (-4), rfl, by decide, by unfold RcRange; decide, setRcBytes_at _ _, by decide, fun _ => apart₂⟩ hD
  have hL : ((u₂ rd).g.L ++ if (rawCount (box (-4)).1.rc).isSome ∧ (-3 : Int) = (box (-4)).1.rc then
      [InFlight.skippedDrop 0x40] else []) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  have hheap : ∀ x, x ≠ 0x40 → V₀.heap x = V₂.heap x := fun x hx => by
    rw [← V₃_eq]; simp [LeanHeap.setRc, hx]
  have hw : WritesOnly (setRcBytes rd (-4)) rd 0x40 4 := fun x hx => by
    simp only [setRcBytes]; split
    · omega
    · rfl
  have hch : ∀ x, (u₂ rd).g.Changed (u₃ rd).g x → x = 0x40 := fun x hx =>
    hx.elim (fun h => Classical.byContradiction fun e => h (hheap x e)) fun hb =>
      hb.eq_of_writes hw apart₂.1
  refine ⟨.prim ⟨hp, ?_, rfl, show GlobalInv V₀ held₀ [] [] from
      ⟨globalCount_of_check (l := l₀) (by decide), fun _ h => nomatch h⟩,
      rfl, rfl, rfl, rfl, rfl⟩, RunState.notCall_of_nil rfl rfl fun q => ?_,
    RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl, fun _ h => by
      rcases h with h | h <;> exact h.elim, OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · funext q
    show held₀ q = heldOf [(0x400, 1), (0x40, 3)] q + 0 - single 0x40 q
    by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [held₀, heldOf2 h1 h2, single_ne h2]
  · show single 0x40 q + other q + caller q ≤ heldOf [(0x400, 1), (0x40, 3)] q
    by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [heldOf2 h1 h2, single_ne h2, other, caller, heldOf1 h1, heldOf1 h2]
  · show single 0x40 q + other q + caller q ≤ heldOf [(0x400, 1), (0x40, 3)] q
    by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [heldOf2 h1 h2, single_ne h2, other, caller, heldOf1 h1, heldOf1 h2]
  · -- it changes only the box, which the other threads hold
    have : x = 0x40 := by
      rcases hx with hx | hx
      · exact hch x hx
      · simp at hx
    subst this
    exact .inr (.inl (Accessible.other_of_nil rfl rfl (fun _ => rfl) (.root (.inl (show other 0x40 + caller 0x40 <
      heldOf [(0x400, 1), (0x40, 3)] 0x40 by decide)))))
  · -- it gains no slot
    cases h : V₂.heap x with
    | none =>
      have : x ≠ 0x40 := fun e => by subst e; cases h
      rw [show (u₃ rd).g.V.heap x = V₂.heap x from hheap x this, h] at hx; cases hx
    | some o =>
      rw [show (u₂ rd).g.V.heap x = some o from h, Prim.no_gain hp h hx y] at hy
      simp at hy
  · -- the only single-threaded object it could change, `P`, it leaves
    have : x = 0x40 := hch x hx
    subst this; cases ho; exact absurd hrc (by decide)
  · rw [Prim.no_gain hp ho ho' y] at hlt; exact absurd hlt (Nat.lt_irrefl _)

/-- The call's drop of `P`: `P` freed, the box at `-2`, the stored
temporary's drop recorded as such (no skip at a live count). -/
theorem dropStep {rd : ByteReader} (hV : V₀.WF A rd) :
    OwnStep A [] Q caller (single 0x400) (fun _ => 0) (u₃ rd) (u₄ rd) :=
  OwnPrimStep.ownStep ⟨⟨.decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips, rfl, rfl,
      show GlobalInv V₁ (fun q => held₀ q + 0 - single 0x400 q) [] [] by
        rw [show (fun q => held₀ q + 0 - single 0x400 q) = heldOf [(0x40, 2)] from held₁]
        exact ⟨globalCount_of_check (l := LeanObjectModelTests.RelySteps.l₁) (by decide), fun _ h => by cases h⟩,
      rfl, rfl, rfl, rfl, rfl⟩,
    fun x _ hq hx hpos => by
      obtain rfl := footprint hq
      have : (u₃ rd).g.V.heap 0x40 = some (box (-3)) := show V₀.heap 0x40 = _ by decide
      rw [this] at hx; cases hx; exact absurd hpos (by decide),
    fun q => by
      show single 0x400 q ≤ other q
      by_cases h : q = 0x400
      · subst h; decide
      · simp [single_ne h],
    rfl, fun h0 => absurd (h0 0x400) (by simp), rfl, rfl, GState.callIdle_nil rfl⟩

def log₁ : List (Bool × Int) := [(true, -3)]
def log : List (Bool × Int) := [(true, -3), (false, -3)]

/-- The labelled run to the other thread's drop: the increment, the
store, the other thread's step; `P` the one holder, no temporary held
directly. -/
theorem run₃ {rd : ByteReader} (hV : V₀.WF A rd) :
    TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log₁ [0x400] 0 (u₃ rd) := by
  have r₁ : TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log₁ [] 1 (u₁ rd) :=
    .inc (log := []) (o := box (-3)) .done (incStep hV) (fun _ => rfl) (fun _ => rfl) rfl
      (by show Hb (-4) = (Hb (-3)).setRc 0x40 (incRefN (-3) 1)
          rw [show incRefN (-3) 1 = -4 by decide, setRc_Hb])
      (by show ([] : List InFlight) = [] ++ tempEntry 0x40 (-3) true; decide)
  have r₂ : TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log₁ [0x400] 0 (u₂ rd) :=
    .store (n := 0) (k := 1) (o' := P) r₁ (storeStep hV) (adoptStep hV) (by decide)
      (show Hb (-4) 0x400 = none from Hb_ne _ (by decide)) rfl rfl
      (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
      (fun x hx => by show V₂.heap x = Hb (-4) x; rw [V₂_heap, ite_eq_right_of_eq_false _ _ (eq_false hx)])
      rfl (fun _ h => nomatch h)
  exact .env r₂ (envStep hV)

/-- The whole run: the call's drop of `P` closes the log. -/
theorem run {rd : ByteReader} (hV : V₀.WF A rd) :
    TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log [] 0 (u₄ rd) := by
  have h := TempRun.dropStored (q := 0x400) (o := P) (oa := box (-3)) (run₃ hV) (dropStep hV)
    (List.mem_singleton_self _) (fun _ => rfl) (fun _ => rfl) rfl
    (show H₁ 0x400 = none by decide) (by decide) (fun _ h1 h2 => absurd (List.mem_singleton.mp h1) h2) rfl
    ⟨box (-2), 0, show H₁ 0x40 = _ by decide, by decide⟩
    ⟨[], by simp [u₄, u₃], fun y => by
      rw [show tempLogSkips 0x40 (decLog (box (-3)).1.rc (P.2.refs.count 0x40)) = [] by decide]
      simp⟩
  rw [show log₁ ++ decLog (box (-3)).1.rc (P.2.refs.count 0x40) = log by decide] at h
  exact h

theorem tempWord₁ : TempWord (log₁.map Prod.fst) :=
  LeanObjectModelTests.BigTemp.tempWord_small (.inr (.inl rfl))
theorem tempWord : TempWord (log.map Prod.fst) :=
  LeanObjectModelTests.BigTemp.tempWord_small (.inr (.inr rfl))

/-- **The holder in the window**: with the temporary stored in `P`, the
state after the other thread's drop is in `BigTempLive` with the stored
list `[P]`: `P` the call's exclusively, its edge to the box the open
temporary, derived from the run. -/
example : ∃ rd, BigTempLive 0x40 [(u₃ rd, log₁)] (fun _ => [0x400]) := by
  obtain ⟨rd, hV⟩ := wf₀
  refine ⟨rd, TempRun.bigTempLive (Ψ := []) (A := A) (fun p hp => ?_) (discipline₀ rd)
    (show Q 0x40 from Reachable.root (show (0x40 : Nat) = 0x40 ∧ ¬ IsScalar 0x40 from ⟨rfl, by decide⟩))
    (fun p hp => ?_)⟩
  · simp only [List.mem_singleton] at hp; subst hp; exact ⟨0, run₃ hV⟩
  · simp only [List.mem_singleton] at hp; subst hp; exact tempWord₁

/-- **The boundary after the holder's drop**: the log closed, the
residue empty (no skip: every step found a live count), and the
invariant holds of the end state with the residue. -/
example : ∃ rd, ∃ L₀, (u₄ rd).g.L.Perm (L₀ ++ tempLogSkips 0x40 log) ∧ tempLogSkips 0x40 log = [] ∧
    GlobalInv (u₄ rd).g.V (u₄ rd).g.held (L₀ ++ []) (u₄ rd).g.D := by
  obtain ⟨rd, hV⟩ := wf₀
  have hT : tempLogSkips 0x40 log = [] := by decide
  obtain ⟨-, -, L₀, hL, hI, -⟩ := (run hV).boundary_sign (discipline₀ rd)
    (Reachable.root (show (0x40 : Nat) = 0x40 ∧ ¬ IsScalar 0x40 from ⟨rfl, by decide⟩)) tempWord
    (by decide)
  simp only [hT, List.count_nil, Nat.sub_zero, List.replicate_zero] at hL hI
  refine ⟨rd, L₀, by rw [hT]; exact hL, hT, hI.mp ?_⟩
  show GlobalInv V₁ (fun q => held₀ q + 0 - single 0x400 q) [] []
  rw [show (fun q => held₀ q + 0 - single 0x400 q) = heldOf [(0x40, 2)] from held₁]
  exact ⟨globalCount_of_check (l := LeanObjectModelTests.RelySteps.l₁) (by decide), fun _ h => by cases h⟩

/-! ## An acquisition in flight, begun and committed (`PendStep`)

Another thread's `lean_inc_ref` of the box, which it holds, apart: the check
finds the count multi-threaded (`begin`, the record parking the thread's
reference as its lender, one `incPending` entry), then the atomic add moves
it from `-3` to `-4` (`commit`). -/

def gB (rd : ByteReader) : GState :=
  ⟨Wp (-3), rd, fun q => heldOf [(0x40, 3)] q + if q = 0x40 then 1 else 0,
    [] ++ List.replicate 1 (.incPending 0x40), [], [], [blk], [], [], [.acquire 0x40 1 (.parked 0x40)]⟩

def gC (rd : ByteReader) : GState :=
  ⟨Wp (-4), setRcBytes rd ((box (-3)).1.rc - (1 : Nat)), fun q => heldOf [(0x40, 3)] q + if q = 0x40 then 1 else 0,
    [], [], [], [blk], [], [], [.acquire 0x40 1 (.parked 0x40)].erase (.acquire 0x40 1 (.parked 0x40))⟩

theorem countWord {rd : ByteReader} (hV : V₀.WF A rd) : CountWordAt A (Wp (-3)) rd 0x40 :=
  ⟨box (-3), rfl, by decide, by unfold RcRange; decide, rcBytes₀ hV, by decide, fun _ => apart _⟩

/-- **The check is the acquisition's first step** (`PendStep.begin`). -/
theorem begin_step {rd : ByteReader} (hV : V₀.WF A rd) :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (u₀ rd).g (gB rd) :=
  .begin (a := 0x40) (n := 1) (l := .parked 0x40) (o := box (-3)) (Nat.le_refl _) (by decide) rfl
    List.not_mem_nil rfl (countWord hV) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ h => by cases h) (fun _ h => by cases h)

/-- **The atomic add commits it** (`PendStep.commit`), the count well above
`LEAN_RC_STUCK_ST` (the headroom premise). -/
theorem commit_step {rd : ByteReader} (hV : V₀.WF A rd) : PendStep A (fun _ => 0) (fun _ => 0) (gB rd) (gC rd) :=
  .commit (a := 0x40) (n := 1) (l := .parked 0x40) (o := box (-3)) (L₀ := []) (List.mem_singleton_self _)
    List.not_mem_nil rfl (by decide) (by decide) (countWord hV) (apart _)
    ⟨box (-3), rfl, by
        show Wp (-4) = { Wp (-3) with heap := (Hb (-3)).setRc 0x40 ((box (-3)).1.rc - (1 : Nat)) }
        rw [show (box (-3)).1.rc - (1 : Nat) = -4 by decide, setRc_Hb]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl rfl

/-- The operations in flight are well formed at the check and after the add. -/
example {rd : ByteReader} (hV : V₀.WF A rd) : (gC rd).PendingWF :=
  (commit_step hV).pendWF ((begin_step hV).pendWF (GState.PendingWF.nil rfl fun _ => rfl)
    fun _ _ _ h => nomatch h) fun _ _ _ h => nomatch h

end LeanObjectModelTests.BigTempStored

/-! ## A stored temporary whose drop skips

The call increments the box at `LEAN_RC_STICKY_DROP + 1`, a live count,
which writes and carries it to `LEAN_RC_STICKY_DROP`; it stores that
temporary in a new constructor `P` of its own (`TempRun.store`); and it
drops `P` (`TempRun.dropStored`), one `Prim.decRef` freeing `P` whose
decrement of the box, at `LEAN_RC_STICKY_DROP`, skips, recording a
`skippedDrop`. The stored temporary's drop is logged at the count it
found, and the boundary (`TempRun.boundary_sign`) finds the residue: one
`skippedDrop`, net `+1`, which the invariant needs. -/

namespace LeanObjectModelTests.BigTempStoredSticky

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (P setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.BigTempSticky (A bx r₀ r₁ N caller Q range₀ range₁ incr heldOf_ne
  heldOf_self)
open LeanObjectModelTests.BigTempStored (blk P_extent Hb Wp Hb_ne setRc_Hb apart heldOf1 heldOf2)

def ld : List (Nat × Obj) := [(0x400, P), (0x40, bx r₁)]

/-- After the store: `P` and the box, at `LEAN_RC_STICKY_DROP`. -/
def Vd : AllocView := ⟨.ofList ld, [], [(0x400, 16), (0x40, 16)]⟩

theorem wfd : ∃ rd, Vd.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := ld) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [Vd], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ Vd.blocks, ((LeanHeap.ofList ld b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ ld, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList ld b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [Vd] at hq

theorem publish_eq : (Wp r₁).publish 0x400 P = Vd := by
  have hH : (fun x => if x = 0x400 then some P else Hb r₁ x) = Vd.heap := by
    funext x
    by_cases h1 : x = 0x400
    · subst h1; rfl
    by_cases h2 : x = 0x40
    · subst h2; rfl
    · have e1 : (x == 0x400) = false := beq_false_of_ne h1
      have e2 : (x == 0x40) = false := beq_false_of_ne h2
      simp [h1, Hb_ne _ h2, Vd, ld, LeanHeap.ofList, List.lookup, e1, e2]
  show AllocView.mk (fun x => if x = 0x400 then some P else Hb r₁ x) ([blk].erase (0x400, P.extent))
    ((0x400, P.extent) :: [(0x40, 16)]) = ⟨Vd.heap, [], [(0x400, 16), (0x40, 16)]⟩
  rw [hH, P_extent]; rfl

theorem Vd_heap (x : Nat) : Vd.heap x = if x = 0x400 then some P else Hb r₁ x := by
  rw [← publish_eq]; rfl

/-- The box's count bytes of `r₁`, written again, change nothing. -/
theorem setRcBytes_self {rd : ByteReader} (h : BytesAt rd 0x40 (rcBytes r₁)) :
    setRcBytes rd r₁ = rd := by
  funext x
  simp only [setRcBytes]
  split
  · rename_i hx
    have hi : x - 0x40 < (rcBytes r₁).length := by simp [rcBytes, leBytes]; omega
    have := h (x - 0x40) hi
    rw [show 0x40 + (x - 0x40) = x by omega] at this
    rw [this]; exact List.getElem?_eq_getElem hi
  · rfl

theorem setRcBytes_twice (rd : ByteReader) (rc rc' : Int) :
    setRcBytes (setRcBytes rd rc) rc' = setRcBytes rd rc' := by
  funext x
  by_cases h : 0x40 ≤ x ∧ x < 0x44 <;> simp [setRcBytes, h]

theorem rcBytes₁ {rd : ByteReader} (hV : Vd.WF A rd) : BytesAt rd 0x40 (rcBytes r₁) :=
  (hV.1.objAt (show Vd.heap 0x40 = some (bx r₁) from rfl)).rcBytes

/-- The states: entry (the caller's reference to the box and `N - 2`
other threads', the block the call's), after the increment, after the
store, after the call's drop of `P`. -/
def u₀ (rd : ByteReader) : RunState :=
  ⟨⟨Wp r₀, setRcBytes rd r₀, heldOf [(0x40, N - 1)], [], [], [], [blk], [], [], []⟩, fun _ => 0,
    (· = blk), fun _ => False, none⟩
def u₁ (rd : ByteReader) : RunState :=
  ⟨⟨Wp r₁, rd, heldOf [(0x40, N)], [], [], [], [blk], [], [], []⟩, heldOf [(0x40, 1)], (· = blk),
    fun _ => False, none⟩
def u₂ (rd : ByteReader) : RunState :=
  ⟨⟨Vd, rd, heldOf [(0x400, 1), (0x40, N - 1)], [], [], [], [], [], [], []⟩, heldOf [(0x400, 1)],
    fun _ => False, fun _ => False, none⟩
def V₃ : AllocView := { Vd with heap := Hb r₁, blocks := Vd.blocks.filter fun b => b.1 ∉ [0x400] }
def u₃ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, rd, fun q => heldOf [(0x400, 1), (0x40, N - 1)] q + (fun _ => 0) q - single 0x400 q,
    [] ++ [.skippedDrop 0x40], [], [], [], [], [], []⟩,
    fun q => heldOf [(0x400, 1)] q + (fun _ => 0) q - single 0x400 q, fun _ => False, fun _ => False, none⟩

theorem held₃ : (fun q => heldOf [(0x400, 1), (0x40, N - 1)] q + (fun _ => 0) q - single 0x400 q) =
    heldOf [(0x40, N - 1)] := by
  funext q
  by_cases h1 : q = 0x400
  · subst h1; decide
  by_cases h2 : q = 0x40
  · subst h2; decide
  · simp [heldOf2 h1 h2, heldOf_ne h2]

theorem inv₃ : GlobalInv V₃ (heldOf [(0x40, N - 1)]) [.skippedDrop 0x40] [] :=
  ⟨globalCount_of_check (l := [(0x40, bx r₁)]) (hl := [(0x40, N - 1)]) (L := [.skippedDrop 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩

theorem discipline₀ (rd : ByteReader) : Discipline Q caller (u₀ rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := [(0x40, bx r₀)]) (hl := [(0x40, N - 1)]) (L := []) (D := [])
    (by decide), fun _ h => nomatch h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, N - 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, N - 1)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [u₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · subst h; simp [u₀]
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [u₀]) fun _ _ => by simp [u₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The call's increment of the box: `LEAN_RC_STICKY_DROP + 1` to
`LEAN_RC_STICKY_DROP`, a write, no skip. -/
theorem incStep {rd : ByteReader} (hV : Vd.WF A rd) :
    OwnStep A [] Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (u₀ rd) (u₁ rd) := by
  have hback : setRcBytes (setRcBytes rd r₀) r₁ = rd := by
    rw [setRcBytes_twice, setRcBytes_self (rcBytes₁ hV)]
  have hI : IncRefN 0x40 1 (Wp r₀) (setRcBytes rd r₀) (.ok (Wp r₁, setRcBytes (setRcBytes rd r₀) r₁)) := by
    refine ⟨bx r₀, rfl, ?_, setRcBytes_writes _ _, ?_⟩
    · show Wp r₁ = { Wp r₀ with heap := (Hb r₀).setRc 0x40 (incRefN r₀ 1) }
      rw [incr, setRc_Hb]; rfl
    · show BytesAt _ _ (rcBytes (incRefN r₀ 1)); rw [incr]; exact setRcBytes_at _ _
  rw [hback] at hI
  have hp := Prim.incRefN (A := A) (s := (u₀ rd).g) (a := 0x40) (fun h => by cases h) rfl range₀
    ⟨bx r₀, rfl, by decide, range₀, setRcBytes_at _ _, by decide, fun _ => apart _⟩
    (fun _ _ _ => apart _) (by decide) hI
  have hL : (u₀ rd).g.L ++ List.replicate (incSkipped (bx r₀).1.rc 1) (.skippedInc 0x40) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, ⟨globalCount_of_check (l := [(0x40, bx r₁)]) (hl := [(0x40, N)])
      (L := []) (D := []) (by decide), fun _ h => nomatch h⟩, rfl, rfl, rfl, rfl, rfl⟩
    (fun x o hx ho h => ?_) (fun _ => Nat.zero_le _) ?_ (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · funext q
    show heldOf [(0x40, N)] q = heldOf [(0x40, N - 1)] q + (if q = 0x40 then 1 else 0) - 0
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self, heldOf_self]; decide
    · rw [heldOf_ne h, heldOf_ne h]; simp [h]
  · subst hx; cases ho; exact absurd h (by decide)
  · funext q
    show heldOf [(0x40, 1)] q = 0 + (if q = 0x40 then 1 else 0) - 0
    by_cases h : q = 0x40
    · subst h; decide
    · simp [heldOf1 h, h]
  · have : x = 0x40 := by
      rcases hx with hx | hx
      · by_cases e : x = 0x40
        · exact e
        · exact absurd (show (u₁ rd).g.V.heap x = (u₀ rd).g.V.heap x by
            show Hb r₁ x = Hb r₀ x; rw [Hb_ne _ e, Hb_ne _ e]) hx
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst this
    exact .inr (.root (.inl (show 0 < 0 + caller 0x40 by decide)))

/-- The adoption of the block as `P`. -/
theorem adoptStep {rd : ByteReader} (hV : Vd.WF A rd) :
    AllocStep A (fun q => P.2.refs.count q) (single 0x400) (u₁ rd).g (u₂ rd).g := by
  have hobj : ObjAt A rd 0x400 P := hV.1.objAt (show Vd.heap 0x400 = some P from rfl)
  have hcnt : ∀ q, P.2.refs.count q = if q = 0x40 then 1 else 0 := fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · rw [show P.2.refs = [0x40] by decide, ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact List.count_eq_zero.mpr fun hm => h (List.mem_singleton.mp hm)
  refine .adopt (p := 0x400) (o := P) (by simp [u₁, P_extent, blk])
      (by simp [u₁, Wp, P_extent, blk])
      (show Hb r₁ 0x400 = none from Hb_ne _ (by decide)) hobj.2.1 rfl (fun q => ?_) publish_eq.symm rfl
      ?_ rfl rfl rfl (show ([] : List (Nat × Nat)) = [blk].erase (0x400, P.extent) by rw [P_extent]; decide)
      rfl trivial
  · rw [hcnt]; show _ ≤ heldOf [(0x40, N)] q
    by_cases h : q = 0x40
    · subst h; rw [heldOf_self]; decide
    · simp [h]
  · funext q
    show heldOf [(0x400, 1), (0x40, N - 1)] q = heldOf [(0x40, N)] q + single 0x400 q - P.2.refs.count q
    rw [hcnt]
    by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [heldOf2 h1 h2, heldOf1 h2, single_ne h1, h2]

/-- The store: the block adopted as `P`, holding the call's temporary. -/
theorem storeStep {rd : ByteReader} (hV : Vd.WF A rd) :
    OwnStep A [] Q caller (fun q => P.2.refs.count q) (single 0x400) (u₁ rd) (u₂ rd) := by
  have hobj : ObjAt A rd 0x400 P := hV.1.objAt (show Vd.heap 0x400 = some P from rfl)
  have hcnt : ∀ q, P.2.refs.count q = if q = 0x40 then 1 else 0 := fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · rw [show P.2.refs = [0x40] by decide, ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact List.count_eq_zero.mpr fun hm => h (List.mem_singleton.mp hm)
  refine .alloc (adoptStep hV)
    (fun q => ?_) ?_ (fun b hb hnm => ?_) ?_ rfl (fun x o hx hx' => ?_) (fun x o hq _ _ => ?_) rfl (GState.callIdle_nil rfl) rfl
  · rw [hcnt]; show _ ≤ heldOf [(0x40, 1)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [h]
  · funext q
    show heldOf [(0x400, 1)] q = heldOf [(0x40, 1)] q + single 0x400 q - P.2.refs.count q
    rw [hcnt]
    by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [heldOf1 h1, heldOf1 h2, single_ne h1, h2]
  · simp [u₁] at hb; exact absurd hb hnm
  · funext b; simp [u₁, u₂]
  · show ObjAt A rd x o ∧ ZeroPadded rd x o
    change Vd.heap x = some o at hx'
    rw [Vd_heap] at hx'
    split at hx'
    · subst_vars; cases hx'
      refine ⟨hobj, fun objs sc h y h1 h2 => ?_⟩
      cases h; simp [P_extent, Layout.ctorObjsOff] at h1 h2; omega
    · exact absurd hx' (by rw [show (u₁ rd).g.V.heap x = Hb r₁ x from rfl] at hx; rw [hx]; simp)
  · subst hq; rfl

/-- What the drop of `P` can exhaust: `P` alone. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts Vd.heap 0x400 c) : c = 0x400 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x400
    · exact e
    have key : ∀ p ∈ ld, p.1 ≠ 0x400 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom Vd.heap [0x400] p.1 + single 0x400 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom Vd.heap [0x400] c + single 0x400 c < n := by simpa using k
    have hle' : n ≤ edgesFrom Vd.heap R c + single 0x400 c := hle
    have := edgesFrom_le_of_sub (H := Vd.heap) (S := [0x400]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem pre {rd : ByteReader} (hV : Vd.WF A rd) :
    DropPreGlobal A (heldOf [(0x400, 1), (0x40, N - 1)]) (heldOf [(0x400, 1)]) [] [] 0x400 Vd rd := by
  refine ⟨⟨globalCount_of_check (l := ld) (hl := [(0x400, 1), (0x40, N - 1)]) (by decide),
    fun _ h => by cases h⟩, fun q => ?_, by decide, DropLedgerOK.nil _ _, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  · by_cases h1 : q = 0x400
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · rw [heldOf1 h1]; exact Nat.zero_le _
  · obtain rfl := exhausts_eq hc
    cases ho
    exact ⟨⟨16, by simp [Vd]⟩, by unfold Packable; decide, fun _ _ => by simp [P]⟩

theorem del : Deletion Vd.heap 0x400 [0x400] (Hb r₁) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨P, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [ld, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hcF
    · exact ⟨_, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h2 : c = 0x40
    · subst h2; cases hc
    · exact Hb_ne _ h2

theorem bytes (rd : ByteReader) : DeletionBytes Vd.blocks Vd.heap (Hb r₁) [0x400] rd rd := by
  refine ⟨fun _ _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
  by_cases h : c = 0x40
  · subst h; cases hc; cases hc'; exact absurd rfl hne
  · rw [Hb_ne _ h] at hc'; cases hc'

theorem drop (rd : ByteReader) : DecRef 0x400 Vd rd (.ok (V₃, rd)) :=
  ⟨P, rfl, ⟨[0x400], Hb r₁, del, rfl, bytes rd⟩⟩

/-- The drop's skip ledger: the box's decrement, at `LEAN_RC_STICKY_DROP`,
skipped. -/
theorem skips : DropSkips Vd.heap V₃.heap 0x400 [.skippedDrop 0x40] := by
  refine .inr ⟨[0x400], del, fun x hx => ⟨0x40, List.mem_singleton.mp hx⟩, fun c => ?_⟩
  by_cases h1 : c = 0x400
  · subst h1; decide
  by_cases h2 : c = 0x40
  · subst h2; decide
  · have e1 : (c == 0x400) = false := beq_false_of_ne h1
    have e2 : (c == 0x40) = false := beq_false_of_ne h2
    simp [deletionSkipped, Vd, ld, LeanHeap.ofList, List.lookup, e1, e2, List.count_cons]
    exact fun e => h2 e.symm

/-- The call's drop of `P`: `P` freed, the box's decrement skipped. -/
theorem dropStep {rd : ByteReader} (hV : Vd.WF A rd) :
    OwnStep A [] Q caller (single 0x400) (fun _ => 0) (u₂ rd) (u₃ rd) :=
  OwnPrimStep.ownStep ⟨⟨.decRef (L₂ := [.skippedDrop 0x40]) (pre hV) (drop rd)
      (fun x hx => ⟨0x40, bx r₁, List.mem_singleton.mp hx, rfl, by decide⟩) skips, rfl, rfl,
      show GlobalInv V₃ (fun q => heldOf [(0x400, 1), (0x40, N - 1)] q + 0 - single 0x400 q)
        ([] ++ [.skippedDrop 0x40]) [] by
        rw [show (fun q => heldOf [(0x400, 1), (0x40, N - 1)] q + 0 - single 0x400 q) =
          heldOf [(0x40, N - 1)] from held₃]
        exact inv₃,
      rfl, rfl, rfl, rfl, rfl⟩,
    fun x _ hq hx hpos => by
      subst hq
      have : (u₂ rd).g.V.heap 0x40 = some (bx r₁) := rfl
      rw [this] at hx; cases hx; exact absurd hpos (by decide),
    fun q => by
      show single 0x400 q ≤ heldOf [(0x400, 1)] q
      by_cases h : q = 0x400
      · subst h; decide
      · simp [single_ne h],
    rfl, fun h0 => absurd (h0 0x400) (by simp), rfl, rfl, GState.callIdle_nil rfl⟩

def log₁ : List (Bool × Int) := [(true, r₀)]
def log : List (Bool × Int) := [(true, r₀), (false, r₁)]

theorem skipsT : tempLogSkips 0x40 log = [.skippedDrop 0x40] := by decide

/-- The run: the increment, the store, the drop of `P`. -/
theorem run {rd : ByteReader} (hV : Vd.WF A rd) :
    TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log [] 0 (u₃ rd) := by
  have r₁' : TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log₁ [] 1 (u₁ rd) :=
    .inc (log := []) (o := bx r₀) .done (incStep hV) (fun _ => rfl) (fun _ => rfl) rfl
      (by show Hb r₁ = (Hb r₀).setRc 0x40 (incRefN r₀ 1); rw [incr, setRc_Hb])
      (by show ([] : List InFlight) = [] ++ tempEntry 0x40 r₀ true; decide)
  have r₂ : TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log₁ [0x400] 0 (u₂ rd) :=
    .store (n := 0) (k := 1) (o' := P) r₁' (storeStep hV) (adoptStep hV) (by decide)
      (show Hb r₁ 0x400 = none from Hb_ne _ (by decide)) rfl rfl
      (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
      (fun x hx => by
        show Vd.heap x = Hb r₁ x; rw [Vd_heap, ite_eq_right_of_eq_false _ _ (eq_false hx)])
      rfl (fun _ h => nomatch h)
  have h := TempRun.dropStored (q := 0x400) (o := P) (oa := bx r₁) r₂ (dropStep hV)
    (List.mem_singleton_self _) (fun _ => rfl) (fun _ => rfl) rfl
    (show Hb r₁ 0x400 = none from Hb_ne _ (by decide)) (by decide) (fun _ h1 h2 => absurd (List.mem_singleton.mp h1) h2)
    rfl ⟨bx r₁, 0, rfl, by decide⟩
    ⟨[.skippedDrop 0x40], by simp [u₃, u₂], fun y => by
      rw [show tempLogSkips 0x40 (decLog (bx r₁).1.rc (P.2.refs.count 0x40)) = [.skippedDrop 0x40]
        by decide]
      exact Nat.le_refl _⟩
  rw [show log₁ ++ decLog (bx r₁).1.rc (P.2.refs.count 0x40) = log by decide] at h
  exact h

theorem tempWord : TempWord (log.map Prod.fst) :=
  LeanObjectModelTests.BigTemp.tempWord_small (.inr (.inr rfl))

/-- **The boundary after the holder's drop**: the residue is the stored
temporary's one `skippedDrop`, net `+1` (`d = 1 > i = 0`); the invariant
holds with it, and not without it. -/
example : ∃ rd, ∃ L₀, (u₃ rd).g.L.Perm (L₀ ++ [.skippedDrop 0x40]) ∧
    GlobalInv (u₃ rd).g.V (u₃ rd).g.held (L₀ ++ [.skippedDrop 0x40]) (u₃ rd).g.D ∧
    ¬ GlobalInv (u₃ rd).g.V (u₃ rd).g.held L₀ (u₃ rd).g.D := by
  obtain ⟨rd, hV⟩ := wfd
  obtain ⟨-, -, L₀, hL, hI, -⟩ := (run hV).boundary_sign (discipline₀ rd) rfl tempWord (by decide)
  rw [skipsT] at hL hI
  have e : List.replicate (([InFlight.skippedDrop 0x40]).count (.skippedDrop 0x40) -
      ([InFlight.skippedDrop 0x40]).count (.skippedInc 0x40)) (InFlight.skippedDrop 0x40) =
      [.skippedDrop 0x40] := by decide
  rw [e] at hI
  have hL₀ : L₀ = [] := by
    have := hL.length_eq
    simp only [u₃, List.length_append, List.length_cons, List.length_nil] at this
    exact List.length_eq_zero_iff.mp (by omega)
  subst hL₀
  have hinv : (u₃ rd).g.Inv := by
    show GlobalInv V₃ (fun q => heldOf [(0x400, 1), (0x40, N - 1)] q + (fun _ => 0) q - single 0x400 q)
      ([] ++ [.skippedDrop 0x40]) []
    rw [held₃]; exact inv₃
  refine ⟨rd, [], hL, hI.mp hinv, fun h => ?_⟩
  obtain ⟨⟨S, -, heq, -⟩, -⟩ := h
  have := heq 0x40 (bx r₁) N rfl nofun (by decide)
  rw [show (u₃ rd).g.held = heldOf [(0x40, N - 1)] from held₃,
    show (u₃ rd).g.V.heap = Hb r₁ from rfl] at this
  have h0 : edgesFrom (Hb r₁) S 0x40 = 0 := LeanObjectModelTests.BigTempSticky.H_edges r₁ S
  rw [h0] at this
  simp [heldOf, ledgerAt_nil, N] at this

end LeanObjectModelTests.BigTempStoredSticky

/-! ## A stored temporary beside an object with its own edge

At entry the call owns `C` (`RelySteps`' constructor `P`, at `0x80`),
whose one field is the box (`RelySteps`' box of `7`, at the live count
`-3`). The call increments the box, then stores the temporary and its
reference to `C` in a new constructor `P₂` of its own (`TempRun.store`,
`k = 1`), and drops `P₂` (`TempRun.dropStored`). That one `Prim.decRef`
frees `P₂` and then `C`, and decrements the box twice, from `-4` to
`-2`: once for `P₂`'s slot, the stored temporary's drop, which is
logged, and once for `C`'s edge, a descendant's drop (`m = 1`), which
is not. The run would not be a `TempRun` if `dropStored` counted only
the holder's slots. -/

namespace LeanObjectModelTests.BigTempStoredChild

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box P setRcBytes setRcBytes_at setRcBytes_writes H₁)
open LeanObjectModelTests.BigTempSticky (A caller Q)
open LeanObjectModelTests.BigTempStoredSticky (setRcBytes_twice)

/-- The holder: its fields the box and `C`. -/
def P₂ : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, 0x80] [])

theorem P₂_extent : P₂.extent = 24 := by decide

/-- The block the call allocated for `P₂`. -/
def blk : Nat × Nat := (0x400, 24)

theorem heldOf_none {l : List (Nat × Nat)} {q : Nat} (h : ∀ p ∈ l, p.1 ≠ q) : heldOf l q = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp : (q == p.1) = false := beq_false_of_ne (Ne.symm (h p List.mem_cons_self))
    simp only [heldOf, List.lookup, hp] at ih ⊢
    exact ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')

/-- `C` and the box, at the count `rc`, the block pending. -/
def Hc (rc : Int) : LeanHeap := .ofList [(0x80, P), (0x40, box rc)]
def Wc (rc : Int) : AllocView := ⟨Hc rc, [blk], [(0x80, 16), (0x40, 16)]⟩

theorem Hc_ne (rc : Int) {x : Nat} (h1 : x ≠ 0x80) (h2 : x ≠ 0x40) : Hc rc x = none := by
  have e1 : (x == 0x80) = false := beq_false_of_ne h1
  have e2 : (x == 0x40) = false := beq_false_of_ne h2
  simp [Hc, LeanHeap.ofList, List.lookup, e1, e2]

theorem setRc_Hc (rc rc' : Int) : (Hc rc).setRc 0x40 rc' = Hc rc' := by
  funext x
  by_cases h2 : x = 0x40
  · subst h2; rfl
  by_cases h1 : x = 0x80
  · subst h1; simp [LeanHeap.setRc, Hc, LeanHeap.ofList]
  · simp [LeanHeap.setRc, h2, Hc_ne _ h1 h2]

theorem apart (rc : Int) : (Wc rc).CountApart 0x40 := by
  refine ⟨fun d od hd hne => ?_, fun q hq => ?_, fun b hb hne => ?_⟩
  · by_cases h1 : d = 0x80
    · subst h1; cases hd; decide
    · rw [show (Wc rc).heap d = Hc rc d from rfl, Hc_ne _ h1 hne] at hd; cases hd
  · simp [Wc, blk] at hq; subst hq; decide
  · simp [Wc] at hb; rcases hb with rfl | rfl
    · decide
    · exact absurd rfl hne

def ld : List (Nat × Obj) := [(0x400, P₂), (0x80, P), (0x40, box (-4))]

/-- After the store: `P₂`, `C` and the box at `-4`. -/
def Vd : AllocView := ⟨.ofList ld, [], [(0x400, 24), (0x80, 16), (0x40, 16)]⟩

theorem wfd : ∃ rd, Vd.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := ld) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [Vd], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ Vd.blocks, ((LeanHeap.ofList ld b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ ld, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList ld b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [Vd] at hq

theorem publish_eq : (Wc (-4)).publish 0x400 P₂ = Vd := by
  have hH : (fun x => if x = 0x400 then some P₂ else Hc (-4) x) = Vd.heap := by
    funext x
    by_cases h0 : x = 0x400
    · subst h0; rfl
    by_cases h1 : x = 0x80
    · subst h1; rfl
    by_cases h2 : x = 0x40
    · subst h2; rfl
    · have e0 : (x == 0x400) = false := beq_false_of_ne h0
      have e1 : (x == 0x80) = false := beq_false_of_ne h1
      have e2 : (x == 0x40) = false := beq_false_of_ne h2
      simp [h0, Hc_ne _ h1 h2, Vd, ld, LeanHeap.ofList, List.lookup, e0, e1, e2]
  show AllocView.mk (fun x => if x = 0x400 then some P₂ else Hc (-4) x) ([blk].erase (0x400, P₂.extent))
    ((0x400, P₂.extent) :: [(0x80, 16), (0x40, 16)]) = ⟨Vd.heap, [], [(0x400, 24), (0x80, 16), (0x40, 16)]⟩
  rw [hH, P₂_extent]; rfl

theorem Vd_heap (x : Nat) : Vd.heap x = if x = 0x400 then some P₂ else Hc (-4) x := by
  rw [← publish_eq]; rfl

theorem setRcBytes_self {rd : ByteReader} {rc : Int} (h : BytesAt rd 0x40 (rcBytes rc)) :
    setRcBytes rd rc = rd := by
  funext x
  simp only [setRcBytes]
  split
  · rename_i hx
    have hi : x - 0x40 < (rcBytes rc).length := by simp [rcBytes, leBytes]; omega
    have := h (x - 0x40) hi
    rw [show 0x40 + (x - 0x40) = x by omega] at this
    rw [this]; exact List.getElem?_eq_getElem hi
  · rfl

/-- The states: entry (`C` the call's, the caller's and another thread's
references to the box, the block the call's), after the increment, after
the store, after the call's drop of `P₂`. -/
def u₀ (rd : ByteReader) : RunState :=
  ⟨⟨Wc (-3), setRcBytes rd (-3), heldOf [(0x80, 1), (0x40, 2)], [], [], [], [blk], [], [], []⟩,
    heldOf [(0x80, 1)], (· = blk), fun _ => False, none⟩
def u₁ (rd : ByteReader) : RunState :=
  ⟨⟨Wc (-4), rd, heldOf [(0x80, 1), (0x40, 3)], [], [], [], [blk], [], [], []⟩,
    heldOf [(0x80, 1), (0x40, 1)], (· = blk), fun _ => False, none⟩
def u₂ (rd : ByteReader) : RunState :=
  ⟨⟨Vd, rd, heldOf [(0x400, 1), (0x40, 2)], [], [], [], [], [], [], []⟩, heldOf [(0x400, 1)],
    fun _ => False, fun _ => False, none⟩
def V₃ : AllocView := { Vd with heap := H₁, blocks := Vd.blocks.filter fun b => b.1 ∉ [0x400, 0x80] }
def u₃ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd (-2), fun q => heldOf [(0x400, 1), (0x40, 2)] q + (fun _ => 0) q - single 0x400 q,
    [] ++ [], [], [], [], [], [], []⟩,
    fun q => heldOf [(0x400, 1)] q + (fun _ => 0) q - single 0x400 q, fun _ => False, fun _ => False, none⟩

theorem held₃ : (fun q => heldOf [(0x400, 1), (0x40, 2)] q + (fun _ => 0) q - single 0x400 q) =
    heldOf [(0x40, 2)] := by
  funext q
  by_cases h1 : q = 0x400
  · subst h1; decide
  by_cases h2 : q = 0x40
  · subst h2; decide
  · rw [heldOf_none (by simp; omega), heldOf_none (by simp; omega)]; simp [single_ne h1]

theorem discipline₀ (rd : ByteReader) : Discipline Q caller (u₀ rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := [(0x80, P), (0x40, box (-3))]) (hl := [(0x80, 1), (0x40, 2)])
    (L := []) (D := []) (by decide), fun _ h => nomatch h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show heldOf [(0x80, 1)] q + heldOf [(0x40, 1)] q ≤ heldOf [(0x80, 1), (0x40, 2)] q
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · rw [heldOf_none (by simp; omega), heldOf_none (by simp; omega), heldOf_none (by simp; omega)]
      exact Nat.le_refl _
  committed := RunState.committed_of_nil rfl fun q => by
    show heldOf [(0x80, 1)] q + heldOf [(0x40, 1)] q ≤ heldOf [(0x80, 1), (0x40, 2)] q
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · rw [heldOf_none (by simp; omega), heldOf_none (by simp; omega), heldOf_none (by simp; omega)]
      exact Nat.le_refl _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [u₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · subst h; simp [u₀]
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [u₀]) fun _ _ => by simp [u₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem rcBytes₄ {rd : ByteReader} (hV : Vd.WF A rd) : BytesAt rd 0x40 (rcBytes (-4)) :=
  (hV.1.objAt (show Vd.heap 0x40 = some (box (-4)) from rfl)).rcBytes

/-- The call's increment of the box: `-3` to `-4`. -/
theorem incStep {rd : ByteReader} (hV : Vd.WF A rd) :
    OwnStep A [] Q caller (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (u₀ rd) (u₁ rd) := by
  have hback : setRcBytes (setRcBytes rd (-3)) (-4) = rd := by
    rw [setRcBytes_twice, setRcBytes_self (rcBytes₄ hV)]
  have hI : IncRefN 0x40 1 (Wc (-3)) (setRcBytes rd (-3))
      (.ok (Wc (-4), setRcBytes (setRcBytes rd (-3)) (-4))) := by
    refine ⟨box (-3), rfl, ?_, setRcBytes_writes _ _, ?_⟩
    · show Wc (-4) = { Wc (-3) with heap := (Hc (-3)).setRc 0x40 (incRefN (-3) 1) }
      rw [show incRefN (-3) 1 = -4 by decide, setRc_Hc]; rfl
    · show BytesAt _ _ (rcBytes (incRefN (-3) 1)); rw [show incRefN (-3) 1 = -4 by decide]
      exact setRcBytes_at _ _
  rw [hback] at hI
  have hp := Prim.incRefN (A := A) (s := (u₀ rd).g) (a := 0x40) (fun h => by cases h) rfl
    (by unfold RcRange; decide)
    ⟨box (-3), rfl, by decide, by unfold RcRange; decide, setRcBytes_at _ _, by decide, fun _ => apart _⟩
    (fun _ _ _ => apart _) (by decide) hI
  have hL : (u₀ rd).g.L ++ List.replicate (incSkipped (box (-3)).1.rc 1) (.skippedInc 0x40) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, ⟨globalCount_of_check (l := [(0x80, P), (0x40, box (-4))])
      (hl := [(0x80, 1), (0x40, 3)]) (L := []) (D := []) (by decide), fun _ h => nomatch h⟩,
      rfl, rfl, rfl, rfl, rfl⟩
    (fun x o hx ho h => ?_) (fun _ => Nat.zero_le _) ?_ (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl)
  · funext q
    show heldOf [(0x80, 1), (0x40, 3)] q = heldOf [(0x80, 1), (0x40, 2)] q + (if q = 0x40 then 1 else 0) - 0
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · rw [heldOf_none (by simp; omega), heldOf_none (by simp; omega)]; simp [h2]
  · subst hx; cases ho; exact absurd h (by decide)
  · funext q
    show heldOf [(0x80, 1), (0x40, 1)] q = heldOf [(0x80, 1)] q + (if q = 0x40 then 1 else 0) - 0
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · rw [heldOf_none (by simp; omega), heldOf_none (by simp; omega)]; simp [h2]
  · have : x = 0x40 := by
      rcases hx with hx | hx
      · by_cases e : x = 0x40
        · exact e
        · exact absurd (show (u₁ rd).g.V.heap x = (u₀ rd).g.V.heap x by
            show Hc (-4) x = Hc (-3) x
            rw [← setRc_Hc (-3) (-4)]; simp [LeanHeap.setRc, e]) hx
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst this
    exact .inr (.root (.inl (show 0 < heldOf [(0x80, 1)] 0x40 + caller 0x40 by decide)))

theorem hcnt (q : Nat) :
    P₂.2.refs.count q = (if q = 0x40 then 1 else 0) + (if q = 0x80 then 1 else 0) := by
  by_cases h2 : q = 0x40
  · subst h2; decide
  by_cases h1 : q = 0x80
  · subst h1; decide
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact List.count_eq_zero.mpr fun hm => by
      simp [P₂, ObjBody.refs, ObjBody.fields] at hm; omega

/-- The adoption of the block as `P₂`, its slots the temporary and `C`. -/
theorem adoptStep {rd : ByteReader} (hV : Vd.WF A rd) :
    AllocStep A (fun q => P₂.2.refs.count q) (single 0x400) (u₁ rd).g (u₂ rd).g := by
  have hobj : ObjAt A rd 0x400 P₂ := hV.1.objAt (show Vd.heap 0x400 = some P₂ from rfl)
  refine .adopt (p := 0x400) (o := P₂) (by simp [u₁, P₂_extent, blk]) (by simp [u₁, Wc, P₂_extent, blk])
      (show Hc (-4) 0x400 = none from Hc_ne _ (by decide) (by decide)) hobj.2.1 rfl (fun q => ?_)
      publish_eq.symm rfl ?_ rfl rfl rfl
      (show ([] : List (Nat × Nat)) = [blk].erase (0x400, P₂.extent) by rw [P₂_extent]; decide)
      rfl trivial
  · rw [hcnt]; show _ ≤ heldOf [(0x80, 1), (0x40, 3)] q
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [h1, h2]
  · funext q
    show heldOf [(0x400, 1), (0x40, 2)] q = heldOf [(0x80, 1), (0x40, 3)] q + single 0x400 q - P₂.2.refs.count q
    rw [hcnt]
    by_cases h0 : q = 0x400
    · subst h0; decide
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · rw [heldOf_none (by simp; omega), heldOf_none (by simp; omega)]; simp [single_ne h0, h1, h2]

/-- The store: the temporary and `C` moved into `P₂`. -/
theorem storeStep {rd : ByteReader} (hV : Vd.WF A rd) :
    OwnStep A [] Q caller (fun q => P₂.2.refs.count q) (single 0x400) (u₁ rd) (u₂ rd) := by
  have hobj : ObjAt A rd 0x400 P₂ := hV.1.objAt (show Vd.heap 0x400 = some P₂ from rfl)
  refine .alloc (adoptStep hV)
    (fun q => ?_) ?_ (fun b hb hnm => ?_) ?_ rfl (fun x o hx hx' => ?_) (fun x o hq _ _ => ?_) rfl (GState.callIdle_nil rfl) rfl
  · rw [hcnt]; show _ ≤ heldOf [(0x80, 1), (0x40, 1)] q
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · simp [h1, h2]
  · funext q
    show heldOf [(0x400, 1)] q = heldOf [(0x80, 1), (0x40, 1)] q + single 0x400 q - P₂.2.refs.count q
    rw [hcnt]
    by_cases h0 : q = 0x400
    · subst h0; decide
    by_cases h1 : q = 0x80
    · subst h1; decide
    by_cases h2 : q = 0x40
    · subst h2; decide
    · rw [heldOf_none (by simp; omega), heldOf_none (by simp; omega)]; simp [single_ne h0, h1, h2]
  · simp [u₁] at hb; exact absurd hb hnm
  · funext b; simp [u₁, u₂]
  · show ObjAt A rd x o ∧ ZeroPadded rd x o
    change Vd.heap x = some o at hx'
    rw [Vd_heap] at hx'
    split at hx'
    · subst_vars; cases hx'
      refine ⟨hobj, fun objs sc h y h1 h2 => ?_⟩
      cases h; simp [P₂_extent, Layout.ctorObjsOff] at h1 h2; omega
    · exact absurd hx' (by rw [show (u₁ rd).g.V.heap x = Hc (-4) x from rfl] at hx; rw [hx]; simp)
  · subst hq; rfl

/-- What the drop of `P₂` can exhaust: `P₂` and `C`. -/
theorem exhausts_mem {c : Nat} (h : DropExhausts Vd.heap 0x400 c) : c ∈ [0x400, 0x80] := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c ∈ [0x400, 0x80]
    · exact e
    have key : ∀ p ∈ ld, p.1 ∉ [0x400, 0x80] → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom Vd.heap [0x400, 0x80] p.1 + single 0x400 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom Vd.heap [0x400, 0x80] c + single 0x400 c < n := by simpa using k
    have hle' : n ≤ edgesFrom Vd.heap R c + single 0x400 c := hle
    have := edgesFrom_le_of_sub (H := Vd.heap) (S := [0x400, 0x80]) hR (by decide) ih c
    omega

theorem pre {rd : ByteReader} (hV : Vd.WF A rd) :
    DropPreGlobal A (heldOf [(0x400, 1), (0x40, 2)]) (heldOf [(0x400, 1)]) [] [] 0x400 Vd rd := by
  refine ⟨⟨globalCount_of_check (l := ld) (hl := [(0x400, 1), (0x40, 2)]) (by decide),
    fun _ h => by cases h⟩, fun q => ?_, by decide, DropLedgerOK.nil _ _, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  · by_cases h1 : q = 0x400
    · subst h1; decide
    · rw [heldOf_none (by simp; omega)]; exact Nat.zero_le _
  · rcases List.mem_cons.mp (exhausts_mem hc) with rfl | hc'
    · cases ho
      exact ⟨⟨24, by simp [Vd]⟩, by unfold Packable; decide, fun _ _ => by simp [P₂]⟩
    · obtain rfl := List.mem_singleton.mp hc'
      cases ho
      exact ⟨⟨16, by simp [Vd]⟩, fun _ => by unfold Packable; decide, fun _ _ => by simp [P]⟩

theorem del : Deletion Vd.heap 0x400 [0x400, 0x80] H₁ where
  nodup := by decide
  head := rfl
  lifo := ⟨2, by decide⟩
  order := by
    intro i hi
    rcases i with _ | _ | i
    · refine ⟨P₂, rfl, ?_⟩
      simp [edgesFrom]
      decide
    · refine ⟨P, rfl, ?_⟩
      simp [edgesFrom]
      decide
    · exact absurd hi (by simp)
  freed := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · obtain rfl := List.mem_singleton.mp hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [ld, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hcF
    · simp at hcF
    · exact ⟨_, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h2 : c = 0x40
    · subst h2; cases hc
    · have e2 : (c == 0x40) = false := beq_false_of_ne h2
      simp [H₁, LeanHeap.ofList, LeanObjectModelTests.RelySteps.l₁, List.lookup, e2]

theorem bytes (rd : ByteReader) :
    DeletionBytes Vd.blocks Vd.heap H₁ [0x400, 0x80] rd (setRcBytes rd (-2)) := by
  have changed : ∀ c o o', Vd.heap c = some o → H₁ c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x40 ∧ o' = box (-2) := by
    intro c o o' hc hc' hne
    by_cases h2 : c = 0x40
    · subst h2; cases hc'; exact ⟨rfl, rfl⟩
    · have e2 : (c == 0x40) = false := beq_false_of_ne h2
      simp [H₁, LeanHeap.ofList, LeanObjectModelTests.RelySteps.l₁, List.lookup, e2] at hc'
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k := hrc 0x40 (box (-4)) (box (-2)) rfl rfl (by decide)
    exact setRcBytes_writes rd (-2) x (by omega)
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    exact setRcBytes_at rd (-2)

theorem drop (rd : ByteReader) : DecRef 0x400 Vd rd (.ok (V₃, setRcBytes rd (-2))) :=
  ⟨P₂, rfl, ⟨[0x400, 0x80], H₁, del, rfl, bytes rd⟩⟩

/-- No skip: the box's count is a live one. -/
theorem skips : DropSkips Vd.heap V₃.heap 0x400 [] := by
  refine .inr ⟨[0x400, 0x80], del, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h0 : c = 0x400
  · subst h0; decide
  by_cases h1 : c = 0x80
  · subst h1; decide
  by_cases h2 : c = 0x40
  · subst h2; decide
  · have e0 : (c == 0x400) = false := beq_false_of_ne h0
    have e1 : (c == 0x80) = false := beq_false_of_ne h1
    have e2 : (c == 0x40) = false := beq_false_of_ne h2
    simp [Vd, ld, LeanHeap.ofList, List.lookup, e0, e1, e2]

/-- The call's drop of `P₂`: `P₂` and `C` freed, the box at `-2`. -/
theorem dropStep {rd : ByteReader} (hV : Vd.WF A rd) :
    OwnStep A [] Q caller (single 0x400) (fun _ => 0) (u₂ rd) (u₃ rd) :=
  OwnPrimStep.ownStep ⟨⟨.decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips, rfl, rfl,
      show GlobalInv V₃ (fun q => heldOf [(0x400, 1), (0x40, 2)] q + 0 - single 0x400 q) ([] ++ []) [] by
        rw [show (fun q => heldOf [(0x400, 1), (0x40, 2)] q + 0 - single 0x400 q) =
          heldOf [(0x40, 2)] from held₃]
        exact ⟨globalCount_of_check (l := LeanObjectModelTests.RelySteps.l₁) (by decide), fun _ h => by cases h⟩,
      rfl, rfl, rfl, rfl, rfl⟩,
    fun x _ hq hx hpos => by
      subst hq
      have : (u₂ rd).g.V.heap 0x40 = some (box (-4)) := rfl
      rw [this] at hx; cases hx; exact absurd hpos (by decide),
    fun q => by
      show single 0x400 q ≤ heldOf [(0x400, 1)] q
      by_cases h : q = 0x400
      · subst h; decide
      · simp [single_ne h],
    rfl, fun h0 => absurd (h0 0x400) (by simp), rfl, rfl, GState.callIdle_nil rfl⟩

def log₁ : List (Bool × Int) := [(true, -3)]
def log : List (Bool × Int) := [(true, -3), (false, -4)]

/-- The run: the increment, the store, the drop of `P₂` with its
descendant's drop of the box (`m = 1`). -/
theorem run {rd : ByteReader} (hV : Vd.WF A rd) :
    TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log [] 0 (u₃ rd) := by
  have r₁ : TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log₁ [] 1 (u₁ rd) :=
    .inc (log := []) (o := box (-3)) .done (incStep hV) (fun _ => rfl) (fun _ => rfl) rfl
      (by show Hc (-4) = (Hc (-3)).setRc 0x40 (incRefN (-3) 1)
          rw [show incRefN (-3) 1 = -4 by decide, setRc_Hc])
      (by show ([] : List InFlight) = [] ++ tempEntry 0x40 (-3) true; decide)
  have r₂ : TempRun A [] Q caller 0x40 (u₀ rd) [] 0 log₁ [0x400] 0 (u₂ rd) :=
    .store (n := 0) (k := 1) (o' := P₂) r₁ (storeStep hV) (adoptStep hV) (by decide)
      (show Hc (-4) 0x400 = none from Hc_ne _ (by decide) (by decide)) rfl rfl
      (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
      (fun x hx => by
        show Vd.heap x = Hc (-4) x; rw [Vd_heap, ite_eq_right_of_eq_false _ _ (eq_false hx)])
      rfl (fun _ h => nomatch h)
  have h := TempRun.dropStored (q := 0x400) (o := P₂) (oa := box (-4)) r₂ (dropStep hV)
    (List.mem_singleton_self _) (fun _ => rfl) (fun _ => rfl) rfl
    (show H₁ 0x400 = none by decide) (by decide) (fun _ h1 h2 => absurd (List.mem_singleton.mp h1) h2)
    rfl ⟨box (-2), 1, show H₁ 0x40 = _ by decide, by decide⟩
    ⟨[], by simp [u₃, u₂], fun y => by
      rw [show tempLogSkips 0x40 (decLog (box (-4)).1.rc (P₂.2.refs.count 0x40)) = [] by decide]
      simp⟩
  rw [show log₁ ++ decLog (box (-4)).1.rc (P₂.2.refs.count 0x40) = log by decide] at h
  exact h

/-- The descendant's drop is needed: no `m` but `1` matches the box's
move, `decN (-4) (1 + m) = some (-2)`. -/
example (m : Nat) (h : decN (box (-4)).1.rc (P₂.2.refs.count 0x40 + m) = some (box (-2)).1.rc) :
    m = 1 := by
  rcases m with _ | _ | _ | m
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · have e : P₂.2.refs.count 0x40 + (m + 3) = 4 + m := by
      rw [show P₂.2.refs.count 0x40 = 1 by decide]; omega
    rw [e, decN_add] at h
    rw [show decN (box (-4)).1.rc 4 = none by decide, Option.bind_none] at h
    cases h

/-- The boundary: the residue empty, the invariant holding. -/
example : ∃ rd, ∃ L₀, (u₃ rd).g.L.Perm (L₀ ++ tempLogSkips 0x40 log) ∧ tempLogSkips 0x40 log = [] ∧
    GlobalInv (u₃ rd).g.V (u₃ rd).g.held (L₀ ++ []) (u₃ rd).g.D := by
  obtain ⟨rd, hV⟩ := wfd
  have hT : tempLogSkips 0x40 log = [] := by decide
  obtain ⟨-, -, L₀, hL, hI, -⟩ := (run hV).boundary_sign (discipline₀ rd) rfl
    (LeanObjectModelTests.BigTemp.tempWord_small (.inr (.inr rfl))) (by decide)
  simp only [hT, List.count_nil, Nat.sub_zero, List.replicate_zero] at hL hI
  refine ⟨rd, L₀, by rw [hT]; exact hL, hT, hI.mp ?_⟩
  show GlobalInv V₃ (fun q => heldOf [(0x400, 1), (0x40, 2)] q + (fun _ => 0) q - single 0x400 q) ([] ++ []) []
  rw [held₃]
  exact ⟨globalCount_of_check (l := LeanObjectModelTests.RelySteps.l₁) (by decide), fun _ h => by cases h⟩

/-- **The box survives the drop of `P₂` as a funded chain**
(`GlobalCount.chain_not_exhausts` at the drop's entry, `pre`'s global
count): the threads hold two references to it beyond the drop's, so the
drop exhausts it through neither of its edges from `P₂` and `C`. -/
theorem box_kept : ∀ y ∈ [0x40], ¬ DropExhausts Vd.heap 0x400 y :=
  GlobalCount.chain_not_exhausts (H := Vd.heap) (held := heldOf [(0x400, 1), (0x40, 2)]) (L := [])
    (D := []) (globalCount_of_check (l := ld) (hl := [(0x400, 1), (0x40, 2)]) (by decide))
    (fun _ _ h => absurd h (by simp)) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => List.not_mem_nil) (fun k hk => absurd hk (by simp)) (fun _ => by simp; decide)
    (fun y hy => by simp at hy)

/-- **The real deletion's freed set misses the chain**: the drop of `P₂`
frees `P₂` and `C` (`del`), each a count it exhausts
(`Deletion.dropExhausts`), so not the box. -/
example : ∀ y ∈ [0x40], y ∉ [0x400, 0x80] := fun y hy hF => box_kept y hy (del.dropExhausts hF)

end LeanObjectModelTests.BigTempStoredChild

/-! ## A deletion's drop checked before the count froze, committed after (OPSPLIT item 4)

Another thread's deletion of `P` (`lean_del_core`) drops `P`'s field,
the box, split at its test (`dec`, object.cpp:340-350:
`DelStep.scanCheck`, then `scanCommit`): the test passed while the box's
count was above `LEAN_RC_STICKY_DROP`, and the add lands after the count
froze, at `LEAN_RC_STICKY`, one increment skipped (`skippedInc`). The
check is a `DelStep` from the paused deletion of `RelySteps`'
`PausedDeletion` at a tracked count; the commit is a `DelStep` from the
frozen state with the deletion's drop in flight, where the global
invariant, `LedgerWF` (the release counted in `GState.pendRel`), the
frozen bound (`GState.FrozenBound`) and `PendingWF` hold before and
after it. The commit raises the frozen count by one, a move no `decRef`
makes (`decRef` leaves a frozen count as it is): `DelStep.heap`'s count
move is a `DelMove`, not a `decRef`. -/

namespace LeanObjectModelTests.BigTempCascade

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (P setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.BigTempSticky (bx A heldOf_self heldOf_ne)
open LeanObjectModelTests.BigTempRelease (rF NF rangeF)

/-- `P` being deleted, its one field the box at count `rc`. -/
def lC (rc : Int) : List (Nat × Obj) := [(0x400, P), (0x40, bx rc)]
def HC (rc : Int) : LeanHeap := .ofList (lC rc)
def VC (rc : Int) : AllocView := ⟨HC rc, [], [(0x400, 16), (0x40, 16)]⟩

theorem HC_only (rc : Int) (a : Nat) (h : (HC rc a).isSome) : a = 0x400 ∨ a = 0x40 := by
  by_cases e1 : a = 0x400
  · exact .inl e1
  by_cases e2 : a = 0x40
  · exact .inr e2
  have b1 : (a == 0x400) = false := beq_false_of_ne e1
  have b2 : (a == 0x40) = false := beq_false_of_ne e2
  simp [HC, lC, LeanHeap.ofList, List.lookup, b1, b2] at h

theorem setRc_HC (rc rc' : Int) : (HC rc).setRc 0x40 rc' = HC rc' := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, HC, lC, LeanHeap.ofList, List.lookup, bx,
      LeanObjectModelTests.RelySteps.box]
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, HC, lC, LeanHeap.ofList, h, List.lookup, hb]

theorem apartC (rc : Int) : (VC rc).CountApart 0x40 := by
  refine ⟨fun d od hd hne => ?_, fun q hq => ?_, fun b hb hne => ?_⟩
  · rcases HC_only rc d (by rw [show HC rc d = some od from hd]; rfl) with rfl | rfl
    · cases hd; exact .inl (by decide)
    · exact absurd rfl hne
  · simp [VC] at hq
  · simp only [VC, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl (by decide)
    · exact absurd rfl hne

theorem countWordC (rd : ByteReader) (rc : Int) (hr : RcRange rc) :
    CountWordAt A (VC rc) (setRcBytes rd rc) 0x40 :=
  ⟨bx rc, rfl, by decide, hr, setRcBytes_at rd rc, show Layout.hdrSize ≤ (bx 0).extent by decide,
    fun _ => apartC rc⟩

/-- Before the commit: the box frozen at `NF` references, the ledger's
skipped increment one more: the threads' `NF` and `P`'s field. The
deletion of `P` is at its first field, its drop in flight (thread 0). -/
def gC (rd : ByteReader) : GState :=
  ⟨VC rF, setRcBytes rd rF, heldOf [(0x40, NF)], [.skippedInc 0x40], [0x400],
    [⟨some (0x400, 0), [], some (0, 0x40)⟩], [], [], [], []⟩

/-- After it: the count one higher, `P`'s field `stale`, the drop closed. -/
def gC' (rd : ByteReader) : GState :=
  ⟨VC (rF + 1), setRcBytes (setRcBytes rd rF) (rF + 1), heldOf [(0x40, NF)],
    [.skippedInc 0x40, .stale 0x400 0x40], [0x400], [⟨some (0x400, 1), [], none⟩], [], [], [], []⟩

theorem invC (rd : ByteReader) : (gC rd).Inv :=
  ⟨globalCount_of_check (l := lC rF) (hl := [(0x40, NF)]) (L := [.skippedInc 0x40]) (D := [0x400])
    (by decide), fun c hc => by
      simp only [gC, List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩

theorem invC' (rd : ByteReader) : (gC' rd).Inv :=
  ⟨globalCount_of_check (l := lC (rF + 1)) (hl := [(0x40, NF)])
    (L := [.skippedInc 0x40, .stale 0x400 0x40]) (D := [0x400]) (by decide), fun c hc => by
      simp only [gC', List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩

/-- **The commit is a `DelStep`** (`scanCommit`): the count is above
`LEAN_RC_STUCK_ST` and below `-1`, frozen, with no sticky test. -/
theorem commitC (rd : ByteReader) : DelStep A (fun _ => 0) (gC rd) (gC' rd) :=
  .scanCommit (i := 0) (a := 0x400) (k := 0) (w := 0x40) (t := 0) (o := P) (ow := bx rF)
    rfl rfl rfl rfl (by decide) rfl (by decide) (by decide) (countWordC rd rF rangeF) (apartC rF)
    ⟨bx rF, rfl, by
      show VC (rF + 1) = { VC rF with heap := (HC rF).setRc 0x40 (rF + 1) }; rw [setRc_HC]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    rfl rfl rfl rfl rfl

/-- **`DelStep.heap`'s weakening**: the commit moves the box's count
from `LEAN_RC_STICKY` to one above, which no `decRef` gives (`decRef`
leaves a frozen count as it is), so the move is a `DelMove` by its
`RelMove` disjunct, not a `decRef`. -/
theorem commit_not_decRef (rd : ByteReader) :
    (gC' rd).V.heap 0x40 = some ({ (bx rF).1 with rc := rF + 1 }, (bx rF).2) ∧
      decRef rF ≠ some (rF + 1) ∧ DelMove rF (rF + 1) :=
  ⟨rfl, by decide, .inr ⟨by decide, by decide, rfl⟩⟩

theorem pendWF_C (rd : ByteReader) : (gC rd).PendingWF :=
  ⟨fun a => by simp [gC, GState.pendAcq], (fun _ h => nomatch h),
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
    fun t ht => by
      simp only [gC, List.filterMap_cons, DelRun.releaser?, Option.map_some, List.filterMap_nil,
        List.mem_singleton] at ht
      subst ht; decide, fun _ h => nomatch h⟩

theorem pendWF_C' (rd : ByteReader) : (gC' rd).PendingWF :=
  ⟨fun a => by simp [gC', GState.pendAcq], (fun _ h => nomatch h), List.nodup_nil,
    fun _ h => (nomatch h), fun _ h => nomatch h⟩

/-- The box is the only undercounted object, before and after. -/
theorem undercounts_box {L : List InFlight} (hL : L = [.skippedInc 0x40] ∨
    L = [.skippedInc 0x40, .stale 0x400 0x40]) {a : Nat} (h : Undercounts L a) : a = 0x40 := by
  rcases h with hx | ⟨d, -, hx⟩ <;> rcases hL with rfl | rfl <;> simp at hx <;> first | exact hx | exact hx.symm

theorem pendRel_C (rd : ByteReader) : (gC rd).pendRel 0x40 = 1 := rfl
theorem pendRel_C' (rd : ByteReader) : (gC' rd).pendRel 0x40 = 0 := rfl

/-- **The ledger's bound holds before and after**: before, with the
deletion's drop in flight counted (`LEAN_RC_STICKY + 1` at most
`LEAN_RC_STICKY_DROP`); after, with the count one higher and none. -/
theorem ledgerWF_C (rd : ByteReader) : (gC rd).LedgerWF ∧ (gC' rd).LedgerWF := by
  refine ⟨⟨fun a o ho hu => ?_, fun _ _ h => by simp [gC] at h⟩,
    ⟨fun a o ho hu => ?_, fun _ _ h => by simp [gC'] at h⟩⟩
  · obtain rfl := undercounts_box (.inl rfl) hu
    cases ho; rw [pendRel_C]; exact .inr (by decide)
  · obtain rfl := undercounts_box (.inr rfl) hu
    cases ho; rw [pendRel_C']; exact .inr (by decide)

/-- **The frozen bound holds before and after.** -/
theorem frozenBound_C (rd : ByteReader) :
    (gC rd).FrozenBound 0x40 ∧ (gC' rd).FrozenBound 0x40 :=
  ⟨⟨bx rF, rfl, by decide, by rw [pendRel_C]; decide⟩,
    ⟨({ (bx rF).1 with rc := rF + 1 }, (bx rF).2), rfl, by decide, by rw [pendRel_C']; decide⟩⟩

/-- **The step keeps the bound** (`DelStep.keepsBound`), the operations in
flight kept. -/
theorem keepsBound_C (rd : ByteReader) : (gC rd).KeepsBound (gC' rd) :=
  (commitC rd).keepsBound rfl

/-- **The check is a `DelStep`** (`scanCheck`): from `PausedDeletion`'s
deletion of `P` at its first field, the box at `-3`, above
`LEAN_RC_STICKY_DROP`, the deletion's drop opens, thread 0's. -/
def tC (rd : ByteReader) : GState :=
  ⟨LeanObjectModelTests.RelySteps.V₀, rd, LeanObjectModelTests.RelySteps.PausedDeletion.held₁, [], [0x400],
    [⟨some (0x400, 0), [], some (0, 0x40)⟩], [], [], [], []⟩

theorem checkC (rd : ByteReader) (hV : LeanObjectModelTests.RelySteps.V₀.WF A rd) :
    DelStep A (fun _ => 0) (LeanObjectModelTests.RelySteps.PausedDeletion.t₁ rd).g (tC rd) :=
  .scanCheck (i := 0) (a := 0x400) (k := 0) (w := 0x40) (t := 0) (o := P)
    (ow := LeanObjectModelTests.RelySteps.box (-3))
    rfl rfl rfl rfl (by decide) ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl)
    (by decide) (by decide) (by decide) List.not_mem_nil rfl rfl rfl rfl rfl rfl rfl

/-- **The abort applies only off the count's band**: at the box's
`LEAN_RC_STICKY`, the commit's band, it does not. -/
example : ¬ ∀ ow, (HC rF) 0x40 = some ow → ¬ (Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) :=
  fun h => h (bx rF) rfl ⟨by decide, by decide⟩

/-! ### One run: the check above `LEAN_RC_STICKY_DROP`, an increment, the commit

The same record from its check to its commit, another thread's increment
between them: the deletion's check passes at `LEAN_RC_STICKY_DROP + 1`
(`scanCheck`), the increment takes the count to `LEAN_RC_STICKY_DROP`,
where no drop moves it (`decRef`, `lean_is_never_freed`), the record kept
(`EnvStep.prim`), and the add commits there (`scanCommit`), the count back
at `LEAN_RC_STICKY_DROP + 1`, its references exact again. -/

/-- `LEAN_RC_STICKY_DROP + 1`, the lowest count a drop's test passes at,
and the references it counts. -/
def SD1 : Int := Layout.rcStickyDrop + 1
def RD : Nat := 2 ^ 31 - 2 ^ 29 - 1

theorem wfC : ∃ rd, (VC SD1).WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lC SD1) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VC], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ (VC SD1).blocks, ((LeanHeap.ofList (lC SD1) b.1).any
      fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lC SD1, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (lC SD1) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VC] at hq

/-- The deletion of `P` at its first field, the box at `SD1`: the
threads' `RD - 1` references and `P`'s field. -/
def u₀ (rd : ByteReader) : GState :=
  ⟨VC SD1, rd, heldOf [(0x40, RD - 1)], [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩
/-- After the check: the drop in flight, thread 0's. -/
def u₁ (rd : ByteReader) : GState :=
  ⟨VC SD1, rd, heldOf [(0x40, RD - 1)], [], [0x400], [⟨some (0x400, 0), [], some (0, 0x40)⟩],
    [], [], [], []⟩
/-- After another thread's increment: the count at `LEAN_RC_STICKY_DROP`,
the record kept. -/
def u₂ (rd : ByteReader) : GState :=
  ⟨VC Layout.rcStickyDrop, setRcBytes rd Layout.rcStickyDrop, heldOf [(0x40, RD)], [], [0x400],
    [⟨some (0x400, 0), [], some (0, 0x40)⟩], [], [], [], []⟩
/-- After the commit: the count at `SD1`, `P`'s field `stale`, the record
closed. -/
def u₃ (rd : ByteReader) : GState :=
  ⟨VC SD1, setRcBytes (setRcBytes rd Layout.rcStickyDrop) SD1, heldOf [(0x40, RD)],
    [.stale 0x400 0x40], [0x400], [⟨some (0x400, 1), [], none⟩], [], [], [], []⟩

theorem invU (rd : ByteReader) : (u₀ rd).Inv ∧ (u₁ rd).Inv ∧ (u₂ rd).Inv ∧ (u₃ rd).Inv :=
  ⟨⟨globalCount_of_check (l := lC SD1) (hl := [(0x40, RD - 1)]) (L := []) (D := [0x400])
      (by decide), fun c hc => by
        simp only [u₀, List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩,
    ⟨globalCount_of_check (l := lC SD1) (hl := [(0x40, RD - 1)]) (L := []) (D := [0x400])
      (by decide), fun c hc => by
        simp only [u₁, List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩,
    ⟨globalCount_of_check (l := lC Layout.rcStickyDrop) (hl := [(0x40, RD)]) (L := [])
      (D := [0x400]) (by decide), fun c hc => by
        simp only [u₂, List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩,
    ⟨globalCount_of_check (l := lC SD1) (hl := [(0x40, RD)]) (L := [.stale 0x400 0x40])
      (D := [0x400]) (by decide), fun c hc => by
        simp only [u₃, List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩⟩

/-- **The check** (`scanCheck`), at the lowest count its test passes at. -/
theorem checkU (rd : ByteReader) (hV : (VC SD1).WF A rd) : DelStep A (fun _ => 0) (u₀ rd) (u₁ rd) :=
  .scanCheck (i := 0) (a := 0x400) (k := 0) (w := 0x40) (t := 0) (o := P) (ow := bx SD1)
    rfl rfl rfl rfl (by decide) ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl)
    (by decide) (by decide) (by decide) List.not_mem_nil rfl rfl rfl rfl rfl rfl rfl

theorem incU : incRefN SD1 1 = Layout.rcStickyDrop := by decide

/-- **Another thread's increment, the drop in flight** (`EnvStep.prim`):
`SD1` to `LEAN_RC_STICKY_DROP`, nothing skipped. -/
theorem incStepU (rd : ByteReader) (hV : (VC SD1).WF A rd) :
    EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun q => if q = 0x40 then 1 else 0)
      (u₁ rd) (u₂ rd) := by
  have hI : IncRefN 0x40 1 (VC SD1) rd (.ok (VC Layout.rcStickyDrop, setRcBytes rd Layout.rcStickyDrop)) := by
    refine ⟨bx SD1, rfl, ?_, setRcBytes_writes _ _, ?_⟩
    · show VC Layout.rcStickyDrop = { VC SD1 with heap := (HC SD1).setRc 0x40 (incRefN SD1 1) }
      rw [incU, setRc_HC]; rfl
    · show BytesAt _ _ (rcBytes (incRefN SD1 1)); rw [incU]; exact setRcBytes_at _ _
  have hp := Prim.incRefN (A := A) (s := u₁ rd) (fun h => by simp [u₁] at h) rfl
    (by unfold RcRange SD1; decide) (hV.countWordAt rfl) (fun _ _ _ => apartC SD1) (by decide) hI
  have hL : (u₁ rd).L ++ List.replicate (incSkipped (bx SD1).1.rc 1) (.skippedInc 0x40) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, (invU rd).2.2.1, rfl, rfl, rfl, rfl, rfl⟩
  funext q
  show heldOf [(0x40, RD)] q = heldOf [(0x40, RD - 1)] q + (if q = 0x40 then 1 else 0) - 0
  by_cases h : q = 0x40
  · subst h; rw [heldOf_self, heldOf_self]; decide
  · rw [heldOf_ne h, heldOf_ne h]; simp [h]

/-- **The commit of the same record** (`scanCommit`), at
`LEAN_RC_STICKY_DROP`, where no `decRef` moves the count. -/
theorem commitU (rd : ByteReader) : DelStep A (fun _ => 0) (u₂ rd) (u₃ rd) :=
  .scanCommit (i := 0) (a := 0x400) (k := 0) (w := 0x40) (t := 0) (o := P) (ow := bx Layout.rcStickyDrop)
    rfl rfl rfl rfl (by decide) rfl (by decide) (by decide)
    (countWordC rd Layout.rcStickyDrop (by unfold RcRange; decide)) (apartC Layout.rcStickyDrop)
    ⟨bx Layout.rcStickyDrop, rfl, by
      show VC SD1 = { VC Layout.rcStickyDrop with heap := (HC Layout.rcStickyDrop).setRc 0x40 SD1 }
      rw [setRc_HC]; rfl, setRcBytes_writes _ _, setRcBytes_at _ _⟩
    rfl rfl rfl rfl rfl

/-- **The run**: the check, the increment and the commit, each a step of
another thread (`EnvStep.del`, `EnvStep.prim`), the drop counted in
`GState.pendRel` from the check to the commit; between them no drop
moves the count (`decRef` leaves it), and after the commit it is
multi-threaded again with its `RD` references, the threads' (`P`'s edge
`stale`). -/
theorem runU (rd : ByteReader) (hV : (VC SD1).WF A rd) :
    EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (u₀ rd) (u₁ rd) ∧
    EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun q => if q = 0x40 then 1 else 0)
      (u₁ rd) (u₂ rd) ∧
    EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (u₂ rd) (u₃ rd) ∧
    (u₁ rd).pendRel 0x40 = 1 ∧ (u₂ rd).pendRel 0x40 = 1 ∧ (u₃ rd).pendRel 0x40 = 0 ∧
    decRef Layout.rcStickyDrop = some Layout.rcStickyDrop ∧ rcKind SD1 = .mt RD :=
  ⟨.del (checkU rd hV) rfl rfl rfl rfl, incStepU rd hV, .del (commitU rd) rfl rfl rfl rfl,
    rfl, rfl, rfl, by decide, by decide⟩

/-- **With the drop in flight, no marking rewrites the box's count**: no
`EnvMark` from `u₁` marks the box (`lean_mark_mt` does not take its
multi-threaded count; `EnvMark.markPersistent`'s premise that no drop of
what it marks is in flight fails, its add would land on the marking's
0), so the box keeps `SD1`. -/
theorem noMarkU (rd : ByteReader) {M : List Nat} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M (u₁ rd) V' rd' L') : V'.heap 0x40 = some (bx SD1) := by
  have hn : 0x40 ∉ M := fun hc => by
    cases h with
    | markMt _ _ _ _ hM _ =>
      obtain ⟨o, ho, hu⟩ := hM.live hc
      change HC SD1 0x40 = some o at ho; cases ho; exact absurd hu (by decide)
    | markPersistent _ _ _ _ _ hp =>
      have h0 := hp 0x40 hc
      rw [show (u₁ rd).pendRel 0x40 = 1 from rfl] at h0
      cases h0
  rcases h.heap with e | e <;> rw [e, LeanHeap.markRc_of_not_mem hn] <;> rfl

/-! ### The record handed to the exhausting drop at `-1`

The deletion's check passes at `-2` (`scanCheck`), the box's other
reference is dropped (`-1`, `EnvStep.prim`, the record kept), and the
add at `-1` is the exhausting one (`scanFinal`): the box pushed, the
record closed. -/

theorem wfF : ∃ rd, (VC (-2)).WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lC (-2)) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VC], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ (VC (-2)).blocks, ((LeanHeap.ofList (lC (-2)) b.1).any
      fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lC (-2), p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (lC (-2)) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VC] at hq

/-- The bytes with the box's link null. -/
def setLinkC (rd : ByteReader) : ByteReader := fun x =>
  if 0x40 ≤ x ∧ x < 0x46 then (leBytes 6 0)[x - 0x40]? else rd x

theorem setLinkC_at (rd : ByteReader) : LinkAt (setLinkC rd) 0x40 0 := by
  intro i hi
  have hi' : i < 6 := by simpa using hi
  simp only [setLinkC, show 0x40 ≤ 0x40 + i ∧ 0x40 + i < 0x46 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem setLinkC_writes (rd : ByteReader) : WritesOnly rd (setLinkC rd) 0x40 6 := by
  intro x hx
  simp only [setLinkC]
  split
  · omega
  · rfl

/-- The deletion of `P` at its first field, the box at `-2`: one thread's
reference and `P`'s field. -/
def f₀ (rd : ByteReader) : GState :=
  ⟨VC (-2), rd, heldOf [(0x40, 1)], [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], []⟩
/-- After the check: the drop in flight, thread 0's. -/
def f₁ (rd : ByteReader) : GState :=
  ⟨VC (-2), rd, heldOf [(0x40, 1)], [], [0x400], [⟨some (0x400, 0), [], some (0, 0x40)⟩],
    [], [], [], []⟩
/-- After the thread's drop: the box at `-1`, the record kept. -/
def f₂ (rd : ByteReader) : GState :=
  ⟨VC (-1), setRcBytes rd (-1), heldOf [(0x40, 0)], [], [0x400],
    [⟨some (0x400, 0), [], some (0, 0x40)⟩], [], [], [], []⟩
/-- After the exhausting add: the box pushed, `P`'s field `stale`, the
record closed. -/
def f₃ (rd : ByteReader) : GState :=
  ⟨VC (-1), setLinkC (setRcBytes rd (-1)), heldOf [(0x40, 0)], [.stale 0x400 0x40], [0x40, 0x400],
    [⟨some (0x400, 1), [0x40], none⟩], [], [], [], []⟩

theorem checkF (rd : ByteReader) (hV : (VC (-2)).WF A rd) : DelStep A (fun _ => 0) (f₀ rd) (f₁ rd) :=
  .scanCheck (i := 0) (a := 0x400) (k := 0) (w := 0x40) (t := 0) (o := P) (ow := bx (-2))
    rfl rfl rfl rfl (by decide) ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl)
    (by decide) (by decide) (by decide) List.not_mem_nil rfl rfl rfl rfl rfl rfl rfl

/-- **The other reference dropped, the drop in flight** (`EnvStep.prim`,
`-2` to `-1`). -/
theorem dropF (rd : ByteReader) (hV : (VC (-2)).WF A rd) :
    EnvStep A [] (fun _ => False) (fun _ => 0) (single 0x40) (fun _ => 0) (f₁ rd) (f₂ rd) := by
  have hD : DecRefLive 0x40 (VC (-2)) rd (.ok (VC (-1), setRcBytes rd (-1))) :=
    ⟨bx (-2), -1, rfl, by decide, bx (-2), rfl, by
      show VC (-1) = { VC (-2) with heap := (HC (-2)).setRc 0x40 (-1) }; rw [setRc_HC]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
  have hp := Prim.decRefLive (A := A) (s := f₁ rd) (a := 0x40)
    (by show 1 ≤ heldOf [(0x40, 1)] 0x40; rw [heldOf_self]; exact Nat.le_refl 1) rfl
    (show decRef (bx (-2)).1.rc = some (-1) by decide) (hV.countWordAt rfl) hD
  have hL : ((f₁ rd).L ++ if (rawCount (bx (-2)).1.rc).isSome ∧ (-1 : Int) = (bx (-2)).1.rc then
      [InFlight.skippedDrop 0x40] else []) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  refine .prim ⟨hp, ?_, rfl, ⟨globalCount_of_check (l := lC (-1)) (hl := [(0x40, 0)]) (L := [])
    (D := [0x400]) (by decide), fun c hc => by
      simp only [f₂, List.mem_singleton] at hc; subst hc; exact ⟨16, List.mem_cons_self⟩⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  funext q
  show heldOf [(0x40, 0)] q = heldOf [(0x40, 1)] q + 0 - single 0x40 q
  by_cases h : q = 0x40
  · subst h; rw [heldOf_self, heldOf_self]; decide
  · rw [heldOf_ne h, heldOf_ne h]; simp [single, h]

/-- The box's top header bytes, which `set_next` reads. -/
theorem highF {rd : ByteReader} (hV : (VC (-2)).WF A rd) :
    ∀ j < 2, (setRcBytes rd (-1) (0x40 + Layout.offOther + j)).isSome := fun j hj => by
  have := (hV.1.objAt (show (VC (-2)).heap 0x40 = some (bx (-2)) from rfl)).topBytes j
    (by simpa using hj)
  rw [setRcBytes_writes rd (-1) _ (.inr (by simp only [Layout.offOther]; omega)), this]; rfl

/-- **The add at `-1` is the exhausting one** (`scanFinal`), the record
open: the box pushed, the record closed. -/
theorem finalF (rd : ByteReader) (hV : (VC (-2)).WF A rd) : DelStep A (fun _ => 0) (f₂ rd) (f₃ rd) :=
  .scanFinal (i := 0) (a := 0x400) (k := 0) (w := 0x40) (o := P) (ow := bx (-1)) rfl rfl rfl
    (by decide)
    (((hV.1.objAt rfl).frame fun x h1 _ => setRcBytes_writes rd (-1) x (.inr (by omega))).delScanRead 0)
    rfl (countWordC rd (-1) (by unfold RcRange; decide)) (by decide)
    (show heldOf [(0x40, 0)] 0x40 = 0 from heldOf_self 0) (fun _ h => by cases h) (fun _ => rfl)
    (fun _ _ => ⟨nofun, nofun⟩) ⟨16, List.mem_cons_of_mem _ List.mem_cons_self⟩
    (by unfold Packable; decide) rfl (setLinkC_writes _) (setLinkC_at _) rfl rfl rfl rfl (highF hV) rfl

/-- **The run**: the check, the drop and the exhausting add, each a step
of another thread, the drop counted in `GState.pendRel` until the add
closes it. Non-vacuous: `wfF`. -/
theorem runFinal (rd : ByteReader) (hV : (VC (-2)).WF A rd) :
    EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (f₀ rd) (f₁ rd) ∧
    EnvStep A [] (fun _ => False) (fun _ => 0) (single 0x40) (fun _ => 0) (f₁ rd) (f₂ rd) ∧
    EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (f₂ rd) (f₃ rd) ∧
    (f₁ rd).pendRel 0x40 = 1 ∧ (f₂ rd).pendRel 0x40 = 1 ∧ (f₃ rd).pendRel 0x40 = 0 ∧
    0x40 ∈ (f₃ rd).D :=
  ⟨.del (checkF rd hV) rfl rfl rfl rfl, dropF rd hV, .del (finalF rd hV) rfl rfl rfl rfl,
    rfl, rfl, rfl, List.mem_cons_self⟩

end LeanObjectModelTests.BigTempCascade

/-! ## What `PendingWF`'s release fields exclude (OPSPLIT)

`GState.PendingWF`'s fields `relNodup` (the releasers distinct) and
`delLt` (a deletion's drop's thread below `threadBound`) are what bounds
the releases in flight of one object by `threadBound`
(`GState.PendingWF.pendRel_le`, which `GState.FrozenBound.of_frozen` and
`GState.LedgerWF.step`'s callers use): a state with the other fields,
but not `relNodup`, has `threadBound + 1` releases in flight of the box
from one thread; one with the other fields and `relNodup`, but not
`delLt`, has `threadBound` threads' releases and a deletion's drop of a
thread at `threadBound`. -/

namespace LeanObjectModelTests.PendingWFFields

open LeanObjectModel
open LeanObjectModelTests.BigTempSticky (V)
open LeanObjectModelTests.BigTempRelease (rF)

/-- One thread's `n` releases of the box. -/
def gN (n : Nat) : GState :=
  ⟨V rF, fun _ => none, fun _ => 0, [], [], [], [], [], [], List.replicate n (.release 0 0x40)⟩

theorem gN_fields (n : Nat) :
    (∀ a, (gN n).L.count (.incPending a) = (gN n).pendAcq a) ∧ (∀ op ∈ (gN n).pend, op.OK (gN n)) ∧
      (gN n).releasers = List.replicate n 0 ∧ (gN n).pendRel 0x40 = n := by
  refine ⟨fun a => ?_, fun op hop => ?_, ?_, ?_⟩
  · simp [gN, GState.pendAcq, PendingOp.acquires, List.map_replicate, List.sum_replicate_nat]
  · simp only [gN, List.mem_replicate] at hop; obtain ⟨-, rfl⟩ := hop
    show 0 < threadBound; decide
  · simp [GState.releasers, gN, PendingOp.releaser?, List.filterMap_replicate]
  · simp [GState.pendRel, gN, PendingOp.releases, List.map_replicate, List.sum_replicate_nat]

/-- **Without `relNodup`**: `threadBound + 1` releases of the box from
thread 0, every other field holding. -/
theorem relNodup_needed :
    (∀ a, (gN (threadBound + 1)).L.count (.incPending a) = (gN (threadBound + 1)).pendAcq a) ∧
      (∀ op ∈ (gN (threadBound + 1)).pend, op.OK (gN (threadBound + 1))) ∧
      (∀ t ∈ (gN (threadBound + 1)).dels.filterMap DelRun.releaser?, t < threadBound) ∧
      ¬ (gN (threadBound + 1)).releasers.Nodup ∧ threadBound < (gN (threadBound + 1)).pendRel 0x40 := by
  obtain ⟨h1, h2, h3, h4⟩ := gN_fields (threadBound + 1)
  have hpos : 0 < threadBound := by decide
  refine ⟨h1, h2, (fun _ h => nomatch h), fun h => ?_, by rw [h4]; omega⟩
  rw [h3, List.nodup_replicate] at h; omega

/-- `n` threads' releases of the box, and a deletion's drop of it by a
thread at `n`. -/
def gD (n : Nat) : GState :=
  ⟨V rF, fun _ => none, fun _ => 0, [], [0x400], [⟨some (0x400, 0), [], some (n, 0x40)⟩],
    [], [], [], (List.range n).map fun t => .release t 0x40⟩

theorem gD_fields (n : Nat) :
    (∀ a, (gD n).L.count (.incPending a) = (gD n).pendAcq a) ∧
      (gD n).releasers = List.range n ++ [n] ∧ (gD n).pendRel 0x40 = n + 1 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h0 : ∀ t, (PendingOp.release t 0x40).acquires a = 0 := fun _ => rfl
    simp [gD, GState.pendAcq, List.map_map, Function.comp_def, h0, List.map_const',
      List.sum_replicate_nat]
  · simp [GState.releasers, gD, List.filterMap_map, Function.comp_def, PendingOp.releaser?,
      DelRun.releaser?]
  · simp [GState.pendRel, gD, List.map_map, Function.comp_def, PendingOp.releases,
      DelRun.releases, List.map_const', List.sum_replicate_nat]

/-- **Without `delLt`**: `threadBound` threads' releases and a deletion's
drop by thread `threadBound`, every other field holding, `relNodup`
too. -/
theorem delLt_needed :
    (∀ a, (gD threadBound).L.count (.incPending a) = (gD threadBound).pendAcq a) ∧
      (∀ op ∈ (gD threadBound).pend, op.OK (gD threadBound)) ∧ (gD threadBound).releasers.Nodup ∧
      ¬ (∀ t ∈ (gD threadBound).dels.filterMap DelRun.releaser?, t < threadBound) ∧
      threadBound < (gD threadBound).pendRel 0x40 := by
  obtain ⟨h1, h2, h3⟩ := gD_fields threadBound
  refine ⟨h1, fun op hop => ?_, ?_, fun h => ?_, by rw [h3]; omega⟩
  · simp only [gD, List.mem_map, List.mem_range] at hop; obtain ⟨t, ht, rfl⟩ := hop
    exact ht
  · rw [h2, List.nodup_append]
    refine ⟨List.nodup_range, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; omega
  · exact absurd (h threadBound (by simp [gD, DelRun.releaser?])) (Nat.lt_irrefl _)

/-- `n` threads' releases of the box, and a failed marking's cleanup drop
of it by a thread at `n`, the reference parked. -/
def gK (n : Nat) : GState :=
  ⟨V rF, fun _ => none, fun _ => 0, [], [], [], [], [],
    [⟨0x40, [], [], 0, [], [], true, single 0x40, false, some (n, 0x40)⟩],
    (List.range n).map fun t => .release t 0x40⟩

theorem gK_fields (n : Nat) :
    (∀ a, (gK n).L.count (.incPending a) = (gK n).pendAcq a) ∧
      (gK n).releasers = List.range n ++ [n] ∧ (gK n).pendRel 0x40 = n + 1 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h0 : ∀ t, (PendingOp.release t 0x40).acquires a = 0 := fun _ => rfl
    simp [gK, GState.pendAcq, List.map_map, Function.comp_def, h0, List.map_const',
      List.sum_replicate_nat]
  · simp [GState.releasers, gK, List.filterMap_map, Function.comp_def, PendingOp.releaser?,
      Marking.releaser?]
  · simp [GState.pendRel, gK, List.map_map, Function.comp_def, PendingOp.releases,
      Marking.releases, List.map_const', List.sum_replicate_nat]

/-- **Without `markRel`**: `threadBound` threads' releases and a failed
marking's cleanup drop by thread `threadBound`, every other field
holding, `relNodup` and `delLt` too. -/
theorem markRel_needed :
    (∀ a, (gK threadBound).L.count (.incPending a) = (gK threadBound).pendAcq a) ∧
      (∀ op ∈ (gK threadBound).pend, op.OK (gK threadBound)) ∧ (gK threadBound).releasers.Nodup ∧
      (∀ t ∈ (gK threadBound).dels.filterMap DelRun.releaser?, t < threadBound) ∧
      ¬ (∀ r ∈ (gK threadBound).marks, ∀ t a, r.rel = some (t, a) →
        t < threadBound ∧ r.failed = true ∧ 0 < r.parked a) ∧
      threadBound < (gK threadBound).pendRel 0x40 := by
  obtain ⟨h1, h2, h3⟩ := gK_fields threadBound
  refine ⟨h1, fun op hop => ?_, ?_, (fun _ h => nomatch h), fun h => ?_, by rw [h3]; omega⟩
  · simp only [gK, List.mem_map, List.mem_range] at hop; obtain ⟨t, ht, rfl⟩ := hop
    exact ht
  · rw [h2, List.nodup_append]
    refine ⟨List.nodup_range, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; omega
  · exact absurd (h _ (List.mem_singleton_self _) threadBound 0x40 rfl).1 (Nat.lt_irrefl _)

end LeanObjectModelTests.PendingWFFields

namespace LeanObjectModelTests.BigTempCleanup

/-! ## A failed marking's cleanup drop split at its test (OPSPLIT-1c)

A failed record parks one reference to the box, frozen at
`LEAN_RC_STICKY` (`NF` references the threads hold, the ledger's skipped
increment one more). The cleanup's drop of it is split as a thread's
release is (`PendStep.relCheck`/`relCommit`): `MarkCleanup.spendCheck`
opens the drop (`Marking.rel`), `spendCommit` adds one to the count and
spends the reference. -/

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.BigTempSticky (bx A H V setRc_H apart countWord heldOf_self heldOf_ne H_only)
open LeanObjectModelTests.BigTempRelease (rF NF rangeF)

/-- The failed record, its drop of the parked reference in flight
(thread 0) or not. -/
def rM (rel : Option (Nat × Nat)) : Marking :=
  ⟨0x40, [], [], 0, [], [], true, single 0x40, false, rel⟩

/-- The box at count `rc`, `held` references held, the ledger `L`, the
record `r`. -/
def gM (rc : Int) (held : Nat) (L : List InFlight) (r : Marking) (rd : ByteReader) : GState :=
  ⟨V rc, setRcBytes rd rc, heldOf [(0x40, held)], L, [], [], [], [], [r], []⟩

/-- Before the check and after it, at `-2` (two references, the parked
one among them, an empty ledger); at the commit, other threads'
increments having frozen the count since (the drop still in flight, the
ledger's skipped increment one more reference); after the commit. -/
def g₀ (rd : ByteReader) : GState := gM (-2) 2 [] (rM none) rd
def g₀' (rd : ByteReader) : GState := gM (-2) 2 [] (rM (some (0, 0x40))) rd
def g₁ (rd : ByteReader) : GState := gM rF (NF + 1) [.skippedInc 0x40] (rM (some (0, 0x40))) rd
def g₂ (rd : ByteReader) : GState :=
  ⟨V (rF + 1), setRcBytes (setRcBytes rd rF) (rF + 1), heldOf [(0x40, NF)], [.skippedInc 0x40], [],
    [], [], [], [{ ((rM (some (0, 0x40))).spend 0x40) with rel := none }], []⟩

/-- **The check opens the drop**: the count above `LEAN_RC_STICKY_DROP`
and below 0, a thread with no release in flight. -/
theorem check_step (rd : ByteReader) : MarkCleanup A (fun _ => 0) (g₀ rd) (g₀' rd) :=
  .spendCheck (i := 0) (a := 0x40) (t := 0) (r := rM none) (o := bx (-2))
    rfl rfl (by decide) rfl List.not_mem_nil
    rfl (countWord rd (-2) (by unfold RcRange; decide)) (by decide) (by decide) (by decide)
    (fun h => nomatch h) (fun r' hr' hf => by
      simp only [g₀, gM, List.mem_singleton] at hr'; subst hr'; cases hf) rfl

/-- **The commit adds one to the frozen count and spends the reference**,
closing the drop. -/
theorem commit_step (rd : ByteReader) : MarkCleanup A (single 0x40) (g₁ rd) (g₂ rd) :=
  .spendCommit (i := 0) (a := 0x40) (t := 0) (r := rM (some (0, 0x40))) (o := bx rF)
    rfl rfl (by decide) rfl
    (by show 1 ≤ heldOf [(0x40, NF + 1)] 0x40; rw [heldOf_self]; omega) List.not_mem_nil rfl
    (by decide) (by decide) (countWord rd rF rangeF) (apart rF)
    ⟨bx rF, rfl, by show V (rF + 1) = { V rF with heap := (H rF).setRc 0x40 (rF + 1) }; rw [setRc_H]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (fun r' hr' hf => by simp only [g₁, gM, List.mem_singleton] at hr'; subst hr'; cases hf)
    (funext fun q => by
      show heldOf [(0x40, NF)] q = heldOf [(0x40, NF + 1)] q - single 0x40 q
      by_cases h : q = 0x40
      · subst h; rw [heldOf_self, heldOf_self, single_self]; omega
      · rw [heldOf_ne h, heldOf_ne h]; simp [single, h])
    rfl rfl rfl rfl rfl rfl rfl

theorem pendRel₁ (rd : ByteReader) : (g₁ rd).pendRel 0x40 = 1 := rfl
theorem pendRel₂ (rd : ByteReader) : (g₂ rd).pendRel 0x40 = 0 := rfl

/-- The drop in flight is a release of the box (`GState.pendRel`), its
thread a releaser (`GState.releasers`). -/
theorem open_counted (rd : ByteReader) :
    (g₀ rd).pendRel 0x40 = 0 ∧ (g₀' rd).pendRel 0x40 = 1 ∧ (g₀' rd).releasers = [0] :=
  ⟨rfl, rfl, rfl⟩

/-- The tracked fixtures are balanced (`GlobalCount`): at `-2` two held
references and an empty ledger. -/
theorem inv₀ (rd : ByteReader) : (g₀ rd).Inv ∧ (g₀' rd).Inv :=
  ⟨⟨globalCount_of_check (l := [(0x40, bx (-2))]) (hl := [(0x40, 2)]) (L := [])
    (D := []) (by decide), fun _ h => nomatch h⟩,
   ⟨globalCount_of_check (l := [(0x40, bx (-2))]) (hl := [(0x40, 2)]) (L := [])
    (D := []) (by decide), fun _ h => nomatch h⟩⟩

theorem inv₁ (rd : ByteReader) : (g₁ rd).Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx rF)]) (hl := [(0x40, NF + 1)]) (L := [.skippedInc 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩

theorem inv₂ (rd : ByteReader) : (g₂ rd).Inv :=
  ⟨globalCount_of_check (l := [(0x40, bx (rF + 1))]) (hl := [(0x40, NF)]) (L := [.skippedInc 0x40])
    (D := []) (by decide), fun _ h => nomatch h⟩

theorem pendWF₁ (rd : ByteReader) : (g₁ rd).PendingWF :=
  ⟨fun a => by simp [g₁, gM, GState.pendAcq], (fun _ h => nomatch h),
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, (fun _ h => nomatch h),
    fun r hr t a e => by
      simp only [g₁, gM, List.mem_singleton] at hr; subst hr
      simp only [rM, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨by decide, rfl, by decide⟩⟩

theorem pendWF₂ (rd : ByteReader) : (g₂ rd).PendingWF :=
  ⟨fun a => by simp [g₂, GState.pendAcq], (fun _ h => nomatch h), List.nodup_nil,
    (fun _ h => nomatch h), fun r hr t a e => by
      simp only [g₂, List.mem_singleton] at hr; subst hr; cases e⟩

theorem ledgerWF₁ (rd : ByteReader) : (g₁ rd).LedgerWF :=
  ⟨fun a o ho _ => by
    have e := H_only rF a (by rw [show H rF a = some o from ho]; rfl); subst e
    cases ho; rw [pendRel₁]; exact .inr (by decide),
   fun _ _ h => by simp [g₁, gM] at h⟩

/-- **The commit at `LEAN_RC_STICKY` keeps the frozen bound** with its
release in flight, before and after (`GState.FrozenBound`), and every
undercountable bound (`MarkCleanup.keepsBound`), into a well-formed
ledger (`EnvStep.ledgerWF`). -/
theorem commit_bounds (rd : ByteReader) :
    (g₁ rd).FrozenBound 0x40 ∧ (g₂ rd).FrozenBound 0x40 ∧ (g₁ rd).KeepsBound (g₂ rd) ∧
      (g₂ rd).LedgerWF :=
  ⟨⟨bx rF, rfl, by decide, by rw [pendRel₁]; decide⟩,
    ⟨({ (bx rF).1 with rc := rF + 1 }, (bx rF).2), rfl, by decide, by rw [pendRel₂]; decide⟩,
    (commit_step rd).keepsBound,
    (EnvStepP.cleanup (Ψ := []) (Q := fun _ => False) (P := fun _ => False) (hf := fun _ => 0)
      (commit_step rd)).ledgerWF (inv₁ rd) (.empty rfl rfl) (ledgerWF₁ rd) (pendWF₁ rd)⟩

/-- **`MarkCleanup.keepsDown` needs its premise**: the commit raises the
frozen count, so it is no `KeepsDown`; it closes a release in flight,
which the premise (no release closed) excludes, and it is
`keepsDown_or`'s `RelMove`. -/
theorem commit_not_keepsDown (rd : ByteReader) :
    ¬ KeepsDown (g₁ rd).V.heap (g₂ rd).V.heap ∧ (g₂ rd).pendRel 0x40 < (g₁ rd).pendRel 0x40 ∧
      RelMove rF (rF + 1) := by
  refine ⟨fun h => ?_, by rw [pendRel₁, pendRel₂]; decide, ⟨by decide, by decide, rfl⟩⟩
  have := (h 0x40 (bx rF) ({ (bx rF).1 with rc := rF + 1 }, (bx rF).2) rfl rfl (by decide)).2
  revert this; decide

/-- **No cleanup step loses the open drop**: from the record with its drop
in flight at `LEAN_RC_STICKY`, a step keeps it (one release of the box
in flight, and every open drop's reference still parked), or is its
commit (the count up by one, the reference spent); the abort does not
apply at a count the commit adds to. `spendLive`, `spendDel` and `erase` ask for no drop in
flight (`r.rel = none`): without that guard `spendLive` would spend the
parked reference the drop is of, and `erase` drop the record, the
release gone from `GState.pendRel` with no add. -/
theorem open_kept (rd : ByteReader) {c : Nat → Nat} {s' : GState} (h : MarkCleanup A c (g₁ rd) s') :
    (s'.pendRel 0x40 = 1 ∧ ∀ r ∈ s'.marks, ∀ t a, r.rel = some (t, a) → 0 < r.parked a) ∨
      (c = single 0x40 ∧ s'.V.heap 0x40 = some ({ (bx rF).1 with rc := rF + 1 }, (bx rF).2)) := by
  have hone : ∀ {i : Nat} {r : Marking}, (g₁ rd).marks[i]? = some r → i = 0 ∧ r = rM (some (0, 0x40)) :=
    fun {i} {r} hi => by
      cases i with
      | zero => exact ⟨rfl, by simpa [g₁, gM] using hi.symm⟩
      | succ i => simp [g₁, gM] at hi
  cases h with
  | spendLive hi _ _ _ _ _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | spendDel hi _ _ _ _ _ _ _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | release hi _ hx => obtain ⟨-, rfl⟩ := hone hi; cases hx
  | erase hi _ _ _ _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | spendCheck hi _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | @spendCommit _ _ i a t r o hi _ _ hrel _ _ ho _ _ _ _ hup =>
    obtain ⟨rfl, rfl⟩ := hone hi
    simp only [rM, Option.some.injEq, Prod.mk.injEq] at hrel; obtain ⟨rfl, rfl⟩ := hrel
    refine .inr ⟨rfl, ?_⟩
    rw [hup.heap_apply ho]; cases ho; rfl
  | @spendAbort _ _ i a t r hi _ hrel hno _ =>
    obtain ⟨rfl, rfl⟩ := hone hi
    simp only [rM, Option.some.injEq, Prod.mk.injEq] at hrel; obtain ⟨rfl, rfl⟩ := hrel
    exact absurd ⟨by decide, by decide⟩ (hno (bx rF) rfl)

/-- At `-1` (one reference, the parked one, an empty ledger), the add
being the last reference's, the commit does not apply and the abort
closes the drop; the record then has none in flight, and `spendDel`
takes the last reference whole (`DelStep.start`), the box joining the
objects being deleted. -/
def gA (rd : ByteReader) : GState := gM (-1) 1 [] (rM (some (0, 0x40))) rd
def gA' (rd : ByteReader) : GState := gM (-1) 1 [] (rM none) rd

/-- After the deletion's start: the reference spent, the count word
written 0, the box on the deletion list. -/
def gD (rd : ByteReader) : GState :=
  ⟨V (-1), setRcBytes (setRcBytes rd (-1)) 0, fun q => heldOf [(0x40, 1)] q - single 0x40 q, [],
    [0x40], [⟨some (0x40, 0), [], none⟩], [], [],
    [{ ((rM none).spend 0x40).unmark [0x40] with res := [] }], []⟩

theorem invA (rd : ByteReader) : (gA rd).Inv ∧ (gA' rd).Inv :=
  ⟨⟨globalCount_of_check (l := [(0x40, bx (-1))]) (hl := [(0x40, 1)]) (L := [])
    (D := []) (by decide), fun _ h => nomatch h⟩,
   ⟨globalCount_of_check (l := [(0x40, bx (-1))]) (hl := [(0x40, 1)]) (L := [])
    (D := []) (by decide), fun _ h => nomatch h⟩⟩

/-- **At `-1` the open drop must abort**: from `gA` no commit applies
(`spendCommit`'s `rc < -1`), and no `spendDel`, `spendLive` or `erase`
(the guard): every cleanup step from it is the abort, nothing else
changed and the release closed. -/
theorem must_abort (rd : ByteReader) {c : Nat → Nat} {s' : GState} (h : MarkCleanup A c (gA rd) s') :
    c = (fun _ => 0) ∧ s'.V = (gA rd).V ∧ s'.pendRel 0x40 = 0 := by
  have hone : ∀ {i : Nat} {r : Marking}, (gA rd).marks[i]? = some r → i = 0 ∧ r = rM (some (0, 0x40)) :=
    fun {i} {r} hi => by
      cases i with
      | zero => exact ⟨rfl, by simpa [gA, gM] using hi.symm⟩
      | succ i => simp [gA, gM] at hi
  cases h with
  | spendLive hi _ _ _ _ _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | spendDel hi _ _ _ _ _ _ _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | release hi _ hx => obtain ⟨-, rfl⟩ := hone hi; cases hx
  | erase hi _ _ _ _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | spendCheck hi _ _ hn => obtain ⟨-, rfl⟩ := hone hi; cases hn
  | @spendCommit _ _ i a t r o hi _ _ hrel _ _ ho _ hlt =>
    obtain ⟨rfl, rfl⟩ := hone hi
    simp only [rM, Option.some.injEq, Prod.mk.injEq] at hrel; obtain ⟨rfl, rfl⟩ := hrel
    cases (show (gA rd).V.heap 0x40 = some (bx (-1)) from rfl).symm.trans ho
    exact absurd hlt (by decide)
  | @spendAbort _ _ i a t r hi _ _ _ e =>
    obtain ⟨rfl, rfl⟩ := hone hi
    subst e; exact ⟨rfl, rfl, rfl⟩

theorem abort_at_last (rd : ByteReader) :
    MarkCleanup A (fun _ => 0) (gA rd) (gA' rd) ∧
      ¬ (Layout.rcStuckSt < (-1 : Int) ∧ (-1 : Int) < -1) ∧
      MarkCleanup A (single 0x40) (gA' rd) (gD rd) :=
  ⟨.spendAbort (i := 0) (a := 0x40) (t := 0) (r := rM (some (0, 0x40))) rfl rfl rfl
    (fun o ho => by
      cases (show (V (-1)).heap 0x40 = some (bx (-1)) from rfl).symm.trans ho; decide) rfl,
   by decide,
   .spendDel (i := 0) (a := 0x40) (r := rM none) rfl rfl (by decide)
    (.start (o := bx (-1)) rfl List.not_mem_nil
      (fun _ _ => ⟨by simp [bx, LeanObjectModelTests.RelySteps.box],
        by simp [bx, LeanObjectModelTests.RelySteps.box]⟩)
      (by decide) (by show heldOf [(0x40, 1)] 0x40 = 1; rw [heldOf_self])
      (fun _ h => nomatch h) (fun _ => rfl)
      (countWord rd (-1) (by unfold RcRange; decide)) (by unfold AllocBacked; exact ⟨16, List.mem_singleton_self _⟩) rfl
      (setRcBytes_writes _ _) (fun _ => setRcBytes_at _ _) (fun h => absurd h (by decide))
      rfl rfl rfl rfl rfl)
    rfl rfl
    (fun r' hr' hf => by simp only [gA', gM, List.mem_singleton] at hr'; subst hr'; cases hf)
    rfl rfl rfl⟩

end LeanObjectModelTests.BigTempCleanup
