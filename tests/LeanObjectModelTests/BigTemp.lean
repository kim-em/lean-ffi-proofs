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
- the regression: once another thread's checked drop commits the count
  from `LEAN_RC_STICKY` to `LEAN_RC_STICKY + 1` mid-call, an open
  `skippedInc` makes the headroom bound reject pending drops that the
  erased state admits, and a temporary pair there no longer leaves the
  count as it was; the assumption rejects any window with that state.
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
theorem quiet : BigTempQuiet 0x40 s₀ win := by
  intro p hp
  simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, by decide, by decide, ⟨[], by simp [s₀, tempSkips]⟩,
      fun _ => rfl⟩
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, by decide, by decide,
      ⟨[], by simp [s₁, tempSkips]⟩, fun d => by simp [s₁, s₀]⟩
  · exact ⟨⟨fz, rfl, by decide⟩, nofun, by decide, by decide,
      ⟨[], by simp [s₂, tempSkips]⟩, fun d => by simp [s₂, s₀]⟩

/-- Each state of the window satisfies the invariant with its
temporaries, since the call-level state does without them
(`BigTempQuiet.project`). -/
example {p : RunState × List Bool} (hp : p ∈ win) : p.1.g.Inv := by
  have hmine : p.1.mine 0x40 ≤ p.1.g.held 0x40 := by
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨L₀, hL, -, hG, -⟩ := quiet.project hp hmine
  have hn : L₀ = [] := by
    have := hL.length_eq
    simp only [List.length_append, tempSkips, List.length_map] at this
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact List.eq_nil_of_length_eq_zero (by
        simp only [s₀, s₁, s₂, List.length_cons, List.length_nil] at this; omega)
  subst hn
  have he : (fun c => p.1.g.held c - if c = 0x40 then (tempExcess p.2).toNat else 0) =
      heldOf [(0x40, N)] := funext fun c => by
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    by_cases h : c = 0x40
    · subst h; rcases hp with rfl | rfl | rfl <;> decide
    · have hb : (c == 0x40) = false := by simpa using h
      rcases hp with rfl | rfl | rfl <;> simp [s₀, s₁, s₂, heldOf, List.lookup, h, hb]
  have hD : p.1.g.D = [] ∧ p.1.g.V = fzView := by
    simp only [win, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold GState.Inv
  rw [hG, he, hD.1, hD.2]
  exact call_inv

/-! ## The regression: a mid-call commit out of the frozen band -/

/-- The count after another thread's checked drop commits from
`LEAN_RC_STICKY`: in the sticky-drop band, no longer frozen. -/
def sd : Int := Layout.rcSticky + 1

example : rcKind sd = .mtStickyDrop := by decide

/-- A temporary pair there no longer leaves the count as it was: the
increment writes, the drop skips. -/
example : tempRun sd [true, false] = some Layout.rcSticky := by decide

def sdHeap : LeanHeap := .ofList [(0x40, (⟨sd, 8, 0, 0⟩, .ctor [] []))]

theorem sdHeap_eq {c : Nat} {o : Obj} (h : sdHeap c = some o) :
    c = 0x40 ∧ o = (⟨sd, 8, 0, 0⟩, .ctor [] []) := by
  simp only [sdHeap, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

/-- Without the open skip the headroom bound admits any number of other
threads' pending drops: the count is above `LEAN_RC_STICKY` and nothing
undercounts it. -/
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

/-- With it, the bound rejects `2 ^ 28` of them (enough to cross
`LEAN_RC_STICKY_DROP`): the erasure is unsound once the argument leaves
the frozen band. -/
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
example (s s₀ : RunState) (w : List Bool) (h : s.g.V.heap = sdHeap) (win : List (RunState × List Bool))
    (hm : (s, w) ∈ win) : ¬ BigTempQuiet 0x40 s₀ win := by
  intro hq
  obtain ⟨⟨o, ho, hf⟩, -⟩ := hq _ hm
  rw [h] at ho
  obtain ⟨-, rfl⟩ := sdHeap_eq ho
  exact absurd hf (by decide)

end LeanObjectModelTests.BigTemp
