/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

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
  bound reject pending drops that the erased state admits.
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
def s₀ : RunState := ⟨⟨fzView, fun _ => none, heldOf [(0x40, N)], [], []⟩, fun _ => 0⟩

/-- The call's temporary increment, open: the call holds one more
reference, and the ledger its skip. -/
def s₁ : RunState :=
  ⟨⟨fzView, fun _ => none, heldOf [(0x40, N + 1)], [.skippedInc 0x40], []⟩, single 0x40⟩

/-- Its drop, done: the reference released, the drop's skip recorded. -/
def s₂ : RunState :=
  ⟨⟨fzView, fun _ => none, heldOf [(0x40, N)], [.skippedInc 0x40, .skippedDrop 0x40], []⟩, fun _ => 0⟩

def win : List (RunState × List Bool) := [(s₀, []), (s₁, [true]), (s₂, [true, false])]

/-- The interference assumption admits the window. -/
theorem tempWord_small {w : List Bool} (hw : w = [] ∨ w = [true] ∨ w = [true, false]) :
    TempWord w := fun k => by
  rcases hw with rfl | rfl | rfl <;> rcases k with _ | _ | k <;>
    simp [tempExcess, tempDepth] <;> decide

/-- Nothing stored: no object of the call's own (`P = []`). -/
theorem edgesFrom_nil (H : LeanHeap) (a : Nat) : edgesFrom H [] a = 0 := rfl

theorem quiet : BigTempQuiet 0x40 win := by
  intro p hp
  simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inl rfl),
      ⟨[], List.nodup_nil, nofun, by rw [edgesFrom_nil]; decide, by rw [edgesFrom_nil]; decide⟩,
      ⟨[], by simp [s₀, tempSkips]⟩⟩
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inl rfl)),
      ⟨[], List.nodup_nil, nofun, by rw [edgesFrom_nil]; decide, by rw [edgesFrom_nil]; decide⟩,
      ⟨[], by simp [s₁, tempSkips]⟩⟩
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inr rfl)),
      ⟨[], List.nodup_nil, nofun, by rw [edgesFrom_nil]; decide, by rw [edgesFrom_nil]; decide⟩,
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
  obtain ⟨L₀, P, hL, -, -, hP, -, -, hG, -⟩ := quiet.project hp hmine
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
      if c = 0x40 then (tempExcess p.2).toNat - edgesFrom p.1.g.V.heap [] 0x40 else 0) =
      heldOf [(0x40, N)] := funext fun c => by
    rw [edgesFrom_nil, Nat.sub_zero]
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    by_cases h : c = 0x40
    · subst h; rcases hp with rfl | rfl | rfl <;> decide
    · have hb : (c == 0x40) = false := by simpa using h
      rcases hp with rfl | rfl | rfl <;> simp [s₀, s₁, s₂, heldOf, List.lookup, h, hb]
  have hD : p.1.g.D = [] ∧ p.1.g.V = fzView := by
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  show GlobalInv p.1.g.V _ ([] ++ List.replicate (edgesFrom p.1.g.V.heap [] 0x40) _) p.1.g.D
  rw [he, edgesFrom_nil, hD.1, hD.2]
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
theorem pre_headroom : Headroom preHeap preL [] := by
  intro c o hc _ _ _
  obtain ⟨rfl, rfl⟩ := preHeap_eq hc
  exact ⟨by decide, fun _ => by decide⟩

/-- The commit is another thread's legal step (`RCEnvStep.commitDec`),
and keeps the bound (`Headroom.commitDec`), -/
example (Q : Nat → Prop) : RCEnvStep Q preL preHeap (preHeap.setRc 0x40 sd) :=
  .commitDec (L₀ := [.skippedInc 0x40]) (o := fz) (List.Perm.refl _) rfl (by decide) (by decide)

example : Headroom (preHeap.setRc 0x40 sd) [.skippedInc 0x40] [] :=
  pre_headroom.commitDec (o := fz) rfl (by decide)

/-- but leaves the argument in the sticky-drop band, where the call's
next temporary pair no longer leaves the count as it was: its increment
writes, its drop skips. So the call-level contract (the count as it
was) and the erasure fail there, -/
example : tempRun sd [true, false] = some Layout.rcSticky := by decide

/-- and the interference assumption rejects any window with that
state. -/
example (s : RunState) (w : List Bool) (h : s.g.V.heap = preHeap.setRc 0x40 sd)
    (win : List (RunState × List Bool)) (hm : (s, w) ∈ win) : ¬ BigTempQuiet 0x40 win := by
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
example (n : Nat) : Headroom sdHeap (List.replicate n (.decPending 0x40)) [] := by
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
    ¬ Headroom sdHeap (List.replicate n (.decPending 0x40) ++ [.skippedInc 0x40]) [] := by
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
    (hm : (s, w) ∈ win) : ¬ BigTempQuiet 0x40 win := by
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
  ⟨⟨pairView, fun _ => none, heldOf [(0x40, N), (0x80, 1)], [.skippedInc 0x40], []⟩,
    heldOf [(0x80, 1)]⟩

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
theorem quiet_stored : BigTempQuiet 0x40 [(t₁, [true])] := by
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨⟨fz, rfl, by decide⟩, nofun, tempWord_small (.inr (.inl rfl)),
    ⟨[0x80], by simp, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact pair_exclusive,
      by decide, by decide⟩,
    ⟨[], by simp [t₁, tempSkips]⟩⟩

/-- The projection keeps the stored temporary: nothing is erased from
the references, and its `skippedInc` stays. -/
example : ∃ L₀ P, t₁.g.L.Perm (L₀ ++ tempSkips 0x40 [true]) ∧ edgesFrom t₁.g.V.heap P 0x40 = 1 ∧
    (tempExcess [true]).toNat - edgesFrom t₁.g.V.heap P 0x40 = 0 := by
  obtain ⟨L₀, P, hL, -, -, -, hk, hk2, -⟩ :=
    quiet_stored.project (List.mem_singleton_self _) (by decide)
  have h1 : (tempExcess [true]).toNat = 1 := by decide
  have h0 : t₁.mine 0x40 = 0 := by decide
  simp only at hk hk2
  rw [h1] at hk hk2; rw [h0] at hk2
  exact ⟨L₀, P, hL, by omega, by rw [h1]; omega⟩

end LeanObjectModelTests.BigTemp
