/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForceSharedFresh

/-!
# A private result's marking start

`OwnForceSharedFresh`'s application end `u₀`: the call holds the fresh,
unshared constructor `R` (`0x200`) alone, its one child `K` (`0x100`)
multi-threaded. `R` is private there (`ResultPrivate`), so the call's own
start of `lean_mark_mt` on it is one of its own steps
(`OwnStep.markStart_of_private`), its record parking the call's and its
caller's references. With `R` protected, `ResultPrivate` fails: what the
start would reserve must be outside the protected set.
-/

namespace LeanObjectModelTests.MarkPrivate

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnForceSharedWinner LeanObjectModelTests.OwnForceSharedFresh

private abbrev A : AddrProfile := .aarch64_va48

variable (K' : List InFlight)

/-- Every `MarkSet` of `R` at `u₀` is `R` alone: its child `K` is
multi-threaded. -/
theorem markSet_R {M : List Nat} (hM : MarkSet isUnshared (u₀ K').g.V.heap 0x200 M) {x : Nat}
    (hx : x ∈ M) : x = 0x200 := by
  have h := hM.sound x hx
  cases h with
  | root => rfl
  | child ha hao hb hbo hu =>
    rename_i a o ob
    have e : a = 0x200 := by
      clear hb hbo hu
      induction ha with
      | root => rfl
      | child _ _ _ hb' hu' _ =>
        rename_i b' _ _ _ ob'
        change V₂.heap _ = some _ at hb'
        rcases V₂_heap hb' with ⟨rfl, -⟩ | h'
        · rfl
        · rcases Vr_heap h' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hu' (by decide)
    subst e
    change V₂.heap 0x200 = some o at hao
    rw [V₂_R] at hao; cases hao
    rw [R_refs, List.mem_singleton] at hb; subst hb
    change V₂.heap 0x100 = some ob at hbo
    rw [V₂_K] at hbo; cases hbo; exact absurd hu (by decide)

/-- **`R` is private at the application's end**: outside `Q`, and no
thread but the call reaches it, no deletion, marking or operation in
flight. -/
theorem private_R : ResultPrivate Q caller 0x200 (u₀ K') := by
  refine .inr (.inr fun M hM x hx => ?_)
  obtain rfl := markSet_R K' hM hx
  refine ⟨fun h => h.elim id (by decide), R_unreached ?_ fun a o h => V₂_noRef h,
    not_reach fun _ h => List.not_mem_nil h, GState.not_reserved_nil rfl _, ?_⟩
  · rintro (h | ⟨⟨o, ho, h0⟩, -⟩)
    · have hm : (u₀ K').mine 0x200 = 1 := by rw [u₀_mine]; decide
      have := u₀_held K'
      omega
    · change V₂.heap 0x200 = some o at ho
      rw [V₂_R] at ho; cases ho; exact absurd h0 (by decide)
  · refine not_reach fun q h => ?_
    have hp : (u₀ K').g.pend = [] := rfl
    rcases h with h | h | ⟨op, hop, -⟩
    · rw [GState.pendHeld_nil hp] at h; exact Nat.lt_irrefl _ h
    · rw [GState.pendAcq_nil hp] at h; exact Nat.lt_irrefl _ h
    · rw [hp] at hop; exact List.not_mem_nil hop

/-- **The call's own start of `R`'s marking is one of its own steps**
at the end of `F`'s application, from `ResultPrivate`: its record
reserves `R` alone and parks the call's reference to `R` and its
caller's to `T`. -/
example : ∃ (K' : List InFlight) (c p : Nat → Nat),
    GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) c p σ₁ (u₀ K') ∧
      OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) (u₀ K') ((u₀ K').markStart caller 0x200 [0x200]) ∧
      ((u₀ K').markStart caller 0x200 [0x200]).g.marks =
        [⟨0x200, [0x200], [0x200], markWorklistInline, [], [], false,
          fun q => resultRefs 0x200 q + caller q, true⟩] := by
  obtain ⟨K', c, p, hApp⟩ := appRun
  obtain ⟨hd₀, -⟩ := hApp.call disc₁
  have hl₀ := hApp.laid disc₁ laid₁
  have hpriv := private_R K'
  rcases hpriv with h | ⟨o, ho, h⟩ | hP
  · exact absurd h (by decide)
  · change V₂.heap 0x200 = some o at ho
    rw [V₂_R] at ho; cases ho; exact absurd h (by decide)
  refine ⟨K', c, p, hApp, OwnStep.markStart_of_private hd₀ hl₀ (GState.callIdle_nil rfl) (u₀_R K')
    (by decide) (mine_R K') markSetR preR (hP _ markSetR), ?_⟩
  simp only [RunState.markStart, RunState.markRecord, u₀_mine]
  rfl

/-- With `R` protected, it is not private: the start would reserve a
protected object. -/
example : ¬ ResultPrivate (· = 0x200) caller 0x200 (u₀ K') := by
  rintro (h | ⟨o, ho, h⟩ | h)
  · exact absurd h (by decide)
  · change V₂.heap 0x200 = some o at ho
    rw [V₂_R] at ho; cases ho; exact absurd h (by decide)
  · exact (h _ markSetR 0x200 (List.mem_singleton_self _)).1 rfl

end LeanObjectModelTests.MarkPrivate
