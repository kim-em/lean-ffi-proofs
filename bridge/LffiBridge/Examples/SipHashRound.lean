/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
One `LFFI_SIPROUND` (`st_round`), proved once for any positions and
used for each of the five: `do { … } while (0)` runs its fourteen
statements once, and leaves `v0`–`v3` (words 3–6) as `sipRound` makes
them (`roundV`).
-/
import LffiBridge.Examples.SipHashStmts

namespace LffiBridge.Examples.SipHash
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

/-- The words after a round: `v0`–`v3` (words 3–6) through `sipRound`. -/
def roundV (V : Nat → UInt64) : Nat → UInt64 := fun j =>
  if j = 3 then (sipRound ⟨V 3, V 4, V 5, V 6⟩).v0 else
  if j = 4 then (sipRound ⟨V 3, V 4, V 5, V 6⟩).v1 else
  if j = 5 then (sipRound ⟨V 3, V 4, V 5, V 6⟩).v2 else
  if j = 6 then (sipRound ⟨V 3, V 4, V 5, V 6⟩).v3 else V j

section
variable {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {E : EnvSpec} {log : List Event}
  {Q : VerifiedCC.C.State → Prop} {a : Act} {stk : List Frame} {kk : Cont}
  {m₁ : Mem} {P : Nat} {V : Nat → UInt64} {M : Mem} {d : FunctionDecl} {bf : BlockId}

/-- **One `LFFI_SIPROUND`.** -/
theorem st_round (Pp : Nat → SrcPos) (hR : RotlAt ⟨T, us, pr⟩ m₁ d bf) (hcb : ConsBelow m₁)
    (hM : SM m₁ P 8 V M) (ha : a.body = fBody) (hu : a.unit = 0)
    (h0 : a.locals "v0" = some (P + 3)) (h1 : a.locals "v1" = some (P + 4))
    (h2 : a.locals "v2" = some (P + 5)) (h3 : a.locals "v3" = some (P + 6))
    (h : ∀ M', SM m₁ P 8 (roundV V) M' → Exec ⟨T, us, pr⟩ E log Q (.stmt .null kk a stk M')) :
    Exec ⟨T, us, pr⟩ E log Q (.stmt (roundS Pp) kk a stk M) := by
  refine exec_do (exec_block_nil ?_)
  rw [List.toList_toArray]
  simp only [roundStmts]
  refine exec_nullSeq (st_cmpV (.inl rfl) hM ha h0 (by omega) h1 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_callS 13 rfl (by omega) (by omega) hR hcb hM ha hu h1 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_cmpV (.inr rfl) hM ha h1 (by omega) h0 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_callS 32 rfl (by omega) (by omega) hR hcb hM ha hu h0 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_cmpV (.inl rfl) hM ha h2 (by omega) h3 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_callS 16 rfl (by omega) (by omega) hR hcb hM ha hu h3 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_cmpV (.inr rfl) hM ha h3 (by omega) h2 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_cmpV (.inl rfl) hM ha h0 (by omega) h3 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_callS 21 rfl (by omega) (by omega) hR hcb hM ha hu h3 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_cmpV (.inr rfl) hM ha h3 (by omega) h0 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_cmpV (.inl rfl) hM ha h2 (by omega) h1 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_callS 17 rfl (by omega) (by omega) hR hcb hM ha hu h1 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_cmpV (.inr rfl) hM ha h1 (by omega) h2 (by omega) fun M hM => ?_)
  refine exec_nullSeq (st_callS 32 rfl (by omega) (by omega) hR hcb hM ha hu h2 (by omega) fun M hM => ?_)
  refine exec_nullSeqEnd (exec_nullEnd (exec_nullDo_zero rfl (h _ (hM.congr ?_))))
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end

end LffiBridge.Examples.SipHash
