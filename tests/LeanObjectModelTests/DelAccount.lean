/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelSeq

/-!
# Tests for `DelAccount`: the account of the call's split deletion

- **Three equal runs, two spines** (`spines_differ`, `spines_erase_eq`,
  `account_three`): from `OwnDelSeq`'s cut after the call's start on `Y`,
  the call frees `Y`; another thread starts `Z`'s deletion (a push, the
  call's run moved to `1`) and frees `Z`, leaving three equal empty runs
  with the call's in the middle; the other thread's finish of one of the
  outer two is one merged step, which the sequencing admits as the erase of
  run `0` (the cursor moved to `0`) or of run `2` (the cursor kept at `1`);
  the call then exits at its cursor. The two walks over this one trace have
  different spines, equal once erased, so their accounts agree at every
  cut (`DelWalk.account_erase`).
-/

namespace LeanObjectModelTests.DelAccount

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.RelySteps (box setRcBytes)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Three equal runs -/

section Three

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- After the other thread's start of `Z` at `σ₅`: pushed, the call's run
at `1`, the other thread's emptied run of `X` at `2`. -/
def τ₆ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [0x80],
      [⟨some (0x80, 0), [], none⟩, e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After `Z`'s free: three equal empty runs, the call's in the middle. -/
def τ₇ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e, e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the other thread's finish of an outer run: two empty runs. -/
def τ₈ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the call's exit. -/
def τ₉ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

theorem held₄Z : held₄ 0x80 = 1 := by decide

theorem single_le_held₄ (q : Nat) : single 0x80 q ≤ held₄ q := by
  by_cases h : q = 0x80
  · subst h; rw [held₄Z]; simp
  · simp [single, h]

theorem startZ₅ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.start tE 0x80) (single 0x80) (σ₅ rd).g (τ₆ rd).g :=
  .start (a := 0x80) (o := box 1) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by decide) held₄Z (fun _ h => by cases h) (fun _ => rfl) ((wf₂ hV).countWordAt rfl)
    ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h)
    (fun _ => rfl) rfl rfl rfl rfl rfl

theorem envStartZ₅ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x80) (fun _ => 0) (σ₅ rd) (τ₆ rd) :=
  envT (.del (startZ₅ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    single_le_held₄ (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

theorem freeZ₆ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.free 0 tE 0x80) (fun _ => 0) (τ₆ rd).g (τ₇ rd).g :=
  .free (k := 0) (r := ⟨some (0x80, 0), [], none⟩) (o := box 1) rfl rfl rfl rfl rfl
    (((wf₂ hV).1.objAt rfl).delFreeRead 0) ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩
    (fun _ _ => ⟨nofun, nofun⟩) ⟨box 1, 16, rfl, show (0x80, 16) ∈ V₂.blocks by decide, rfl,
      fun _ _ => rfl⟩ rfl rfl rfl rfl rfl

theorem envFreeZ₆ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (τ₆ rd) (τ₇ rd) :=
  envT (.del (freeZ₆ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      refine ⟨(freeZ₆ rd hV).toDelStep, ?_⟩
      have hx : x = 0x80 := by
        rcases h with h | ⟨o, -, hb⟩
        · refine Classical.byContradiction fun hne => h ?_
          show (V₂.heap.erase 0x80) x = V₂.heap x
          simp [LeanHeap.erase, hne]
        · exact absurd (fun _ _ _ => rfl) hb
      subst hx; exact .root List.mem_cons_self)
    fun x o' h => by
      change (V₂.heap.erase 0x80) x = some o' at h
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact h

/-- The other thread's finish of an outer run: one merged step. -/
theorem finOuter (rd : ByteReader) : DelStepAt A (.finish 0 tE) (fun _ => 0) (τ₇ rd).g (τ₈ rd).g :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

theorem envFinOuter (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (τ₇ rd) (τ₈ rd) :=
  envT (.del (finOuter rd).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

/-- The call's exit at either cursor: both leave one empty run. -/
theorem finCall (rd : ByteReader) (j : Nat) (hj : j < 2) : OwnDelFinish A tid j (τ₈ rd) (τ₉ rd) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The one trace from the cut after the call's start. -/
def trThree (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, single 0x80, fun _ => 0, τ₆ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, τ₇ rd⟩, ⟨false, fun _ => 0, fun _ => 0, τ₈ rd⟩,
    ⟨true, fun _ => 0, fun _ => 0, τ₉ rd⟩]

/-- The spine with the outer finish read as the erase of run `0`. -/
def spErase0 : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .push 1, .env (.touch 0) 1, .env (.erase 0) 0, .finish 0]

/-- The spine with the outer finish read as the erase of run `2`. -/
def spErase2 : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .push 1, .env (.touch 0) 1, .env (.erase 2) 1, .finish 1]

theorem rf (s s₁ : RunState) (hp : s.g.pend = []) (hp' : s₁.g.pend = []) (hm : s.g.marks = [])
    (hm' : s₁.g.marks = []) (hr : ∀ r ∈ s.g.dels, r.rel = none) (hr' : ∀ r ∈ s₁.g.dels, r.rel = none) :
    RelFrame tid s s₁ :=
  relFrame hp hp' hm hm' hr hr'

/-- **The walk with the erase of run `0`.** -/
theorem walk0 (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trThree rd) spErase0 :=
  .loop (freeY rd hV) <|
  .env ⟨_, envStartZ₅ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e])) ⟨_, rfl⟩ rfl <|
  .env ⟨_, envFreeZ₆ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e])) ⟨by simp [τ₆], e, rfl⟩ rfl <|
  .env ⟨_, envFinOuter (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e])) ⟨rfl, rfl⟩ rfl <|
  .finish (finCall rd 0 (by decide))

/-- **The walk with the erase of run `2`.** -/
theorem walk2 (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trThree rd) spErase2 :=
  .loop (freeY rd hV) <|
  .env ⟨_, envStartZ₅ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e])) ⟨_, rfl⟩ rfl <|
  .env ⟨_, envFreeZ₆ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e])) ⟨by simp [τ₆], e, rfl⟩ rfl <|
  .env ⟨_, envFinOuter (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e])) ⟨rfl, rfl⟩ rfl <|
  .finish (finCall rd 1 (by decide))

/-- **The two spines differ before erasure**: the edit and the cursor of
the outer finish, and the exit's index. -/
theorem spines_differ : spErase0 ≠ spErase2 := by decide

/-- **And agree once erased.** -/
theorem spines_erase_eq : spErase0.map DelEdge.erase = spErase2.map DelEdge.erase := by decide

/-- **Their accounts agree at every cut** (`DelWalk.account_erase`). -/
theorem account_three (rd : ByteReader) (hV : V₀.WF A rd) (k : Nat) :
    AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase0.map DelEdge.erase) k ↔
      AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase2.map DelEdge.erase) k :=
  DelWalk.account_erase (walk0 (Ψ := []) (Q := fun _ => True) (P := fun _ => True) rd hV)
    (walk2 rd hV) rfl rfl k

/-- The erased-spine corollary at the walk level: both walks end at the
exit, with equal erased spines (`DelWalk.erase_eq`), from cursors holding
the start's run. -/
theorem erase_three (rd : ByteReader) (hV : V₀.WF A rd) :
    true = true ∧ spErase0.map DelEdge.erase = spErase2.map DelEdge.erase :=
  DelWalk.erase_eq (walk0 (Ψ := []) (Q := fun _ => True) (P := fun _ => True) rd hV)
    (walk2 rd hV) (r := ⟨some (0x40, 0), [], none⟩) rfl rfl

end Three

end LeanObjectModelTests.DelAccount
