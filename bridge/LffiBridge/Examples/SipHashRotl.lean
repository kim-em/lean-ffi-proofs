/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`lffi_rotl`'s specification (`rotl_spec`), proved once and used at each
of the 30 call sites of `lffi_siphash13`: from parameters bound to `x`
and a shift `13 ≤ b ≤ 32`, its body returns `rotl x b`, from an
activation that is not `_Noreturn`, in a memory that once its two
parameters are freed is well formed, agrees with the caller's
(`Agree`), and has no live block of its own left (`RotlPost`).
-/
import LffiBridge.Examples.SipHash
import LffiBridge.Logic.Tactic
import LffiBridge.Logic.Locals
import LffiBridge.Logic.FnBlocks

namespace LffiBridge.Examples.SipHash
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

abbrev T : Target := Target.x86_64_linux

/-- `omega`, with `BlockId` (an abbreviation of `Nat`) unfolded. -/
macro "bomega" : tactic => `(tactic| (try simp only [VerifiedCC.Spike.BlockId] at *) <;> omega)

/-- What a callee leaves the caller's memory `m` as: well formed, agreeing
with `m`, and with no live block at or above `m.next`. -/
def RotlPost (m M : Mem) : Prop := MInv M ∧ Agree m M ∧ ∀ b, m.next ≤ b → M.aliveB b = false

theorem wrap_u64 (H : UInt64) : wrapInt false 8 (H.toNat : Int) = H.toNat := by
  have := H.toNat_lt
  simp only [wrapInt, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reduceMul]
  omega

theorem convInt_ulong (v : Int) : convInt T .ulong v = v % 2 ^ 64 := rfl
theorem convInt_ullong (v : Int) : convInt T .ullong v = v % 2 ^ 64 := rfl

theorem convInt_u64 (H : UInt64) : convInt T .ulong (H.toNat : Int) = H.toNat := by
  have := H.toNat_lt
  rw [convInt_ulong]; omega

theorem convInt_ullong_u64 (H : UInt64) : convInt T .ullong (H.toNat : Int) = H.toNat := by
  have := H.toNat_lt
  rw [convInt_ullong]; omega

theorem convInt_int_small {K : Nat} (hK : K ≤ 64) : convInt T .int (K : Int) = K := by
  show (BitVec.ofInt 32 (K : Int)).toInt = K
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  omega

/-- **The value of `(x << b) | (x >> (64 - b))`** is `rotl x b`. -/
theorem rotl_val (X : UInt64) {K : Nat} (h0 : 0 < K) (h64 : K < 64) :
    (BitVec.ofInt 64 (wrapU 64 ((X.toNat : Int) * 2 ^ K)) |||
      BitVec.ofInt 64 ((X.toNat : Int) / 2 ^ (64 - K))).toNat = (rotl X K.toUInt64).toNat := by
  have hX := X.toNat_lt
  have e1 : wrapU 64 ((X.toNat : Int) * 2 ^ K) = ((X.toNat * 2 ^ K % 2 ^ 64 : Nat) : Int) := by
    rw [wrapU]; norm_cast
  have e2 : (X.toNat : Int) / 2 ^ (64 - K) = ((X.toNat / 2 ^ (64 - K) : Nat) : Int) := by
    rw [Int.natCast_ediv]; push_cast; rfl
  rw [e1, e2, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hK : K.toUInt64.toNat = K := by simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have hsub : (64 - K.toUInt64).toNat = 64 - K := by
    rw [UInt64.toNat_sub, hK]; simp only [UInt64.reduceToNat]; omega
  simp only [rotl, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hK, hsub,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show 64 - K < 64 by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 : X.toNat * 2 ^ K % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have h2 : X.toNat / 2 ^ (64 - K) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hX
  rw [Nat.mod_eq_of_lt h2, Nat.mod_mod]

/-- The activation of `lffi_rotl`'s body, its parameters at `P` and `P + 1`. -/
abbrev actR (d : FunctionDecl) (P Q : Nat) : Act := ((Act.start 0 d rBody).bind "x" P).bind "b" Q

theorem read_x {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} (d : FunctionDecl) (P Q : Nat) (m : Mem) :
    readVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (.local "x") u64 = cellVal m P 8 false 8 :=
  readVal_eq rfl (by simp [declVol, Act.localVar, Act.bind, Act.start, rBody, lvX, lvB, u64, tInt]; rfl)
    (by simp [refBlock, Act.bind]) rfl

theorem read_b {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} (d : FunctionDecl) (P Q : Nat) (m : Mem) :
    readVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (.local "b") tInt = cellVal m Q 4 true 4 :=
  readVal_eq rfl (by simp [declVol, Act.localVar, Act.bind, Act.start, rBody, lvX, lvB, u64, tInt]; rfl)
    (by simp [refBlock, Act.bind]) rfl

theorem pureVal_arith' {X : Ctx} {m : Mem} {o : ArithOp} {k : ArithKind} {a b : Expr} {f : Bool} {t : QualType}
    {c : ValueCat} {l : SrcPos} {s : Bool} {w : Nat} {x y : Int} (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hk : arithIntOf k = some (s, w)) (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.arith o k a b f) t c l) = intArith o s w x y := by
  simp [pureVal, ha, hb, hk, hx, hy]

theorem pv_rotl {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {d : FunctionDecl} {P Q : Nat} {m : Mem}
    {X : UInt64} {K : Nat} (h0 : 0 < K) (h64 : K < 64)
    (hx : cellVal m P 8 false 8 = some (X.toNat : Int)) (hb : cellVal m Q 4 true 4 = some (K : Int)) :
    pureVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m rotlE = some ((rotl X K.toUInt64).toNat : Int) := by
  have hxv : ∀ p₁ p₂, pureVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (rdP "x" p₁ p₂) = some (X.toNat : Int) := fun _ _ => by
    show readVal _ m (.local "x") u64 = _; rw [read_x, hx]
  have hbv : ∀ p₁ p₂, pureVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (rdI "b" p₁ p₂) = some (K : Int) := fun _ _ => by
    show readVal _ m (.local "b") tInt = _; rw [read_b, hb]
  have hsub : intArith .sub true 32 64 (K : Int) = some ((64 - K : Nat) : Int) := by
    simp only [intArith, ↓reduceIte, checkS, FitsSigned]
    rw [ite_eq_left (by constructor <;> omega)]; congr 1; omega
  have hshl : intArith .shl false 64 (X.toNat : Int) (K : Int) = some (wrapU 64 ((X.toNat : Int) * 2 ^ K)) := by
    simp only [intArith]; rw [ite_eq_right (by omega)]; simp
  have hshr : intArith .shr false 64 (X.toNat : Int) ((64 - K : Nat) : Int) =
      some ((X.toNat : Int) / 2 ^ (64 - K)) := by
    simp only [intArith]; rw [ite_eq_right (by omega)]; simp
  have h64c : pureVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (.mk (.intConst 64) tInt .rvalue (ps 16 73 2286)) = some 64 := rfl
  have hsubE : pureVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (.mk (.arith .sub (.signed 32) (.mk (.intConst 64) tInt .rvalue
      (ps 16 73 2286)) (rdI "b" (ps 16 78 2291) (ps 16 78 2291)) false) tInt .rvalue (ps 16 76 2289)) =
      some ((64 - K : Nat) : Int) := by
    rw [pureVal_arith' rfl rfl rfl h64c (hbv _ _), hsub]
  have hshlE : pureVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (.mk (.arith .shl (.unsigned 64) (rdP "x" (ps 16 56 2269)
      (ps 16 56 2269)) (rdI "b" (ps 16 61 2274) (ps 16 61 2274)) false) u64 .rvalue (ps 16 58 2271)) =
      some (wrapU 64 ((X.toNat : Int) * 2 ^ K)) := by
    rw [pureVal_arith' rfl rfl rfl (hxv _ _) (hbv _ _), hshl]
  have hshrE : pureVal ⟨⟨T, us, pr⟩, actR d P Q⟩ m (.mk (.arith .shr (.unsigned 64) (rdP "x" (ps 16 67 2280)
      (ps 16 67 2280)) (.mk (.arith .sub (.signed 32) (.mk (.intConst 64) tInt .rvalue (ps 16 73 2286))
        (rdI "b" (ps 16 78 2291) (ps 16 78 2291)) false) tInt .rvalue (ps 16 76 2289)) false) u64 .rvalue
        (ps 16 69 2282)) = some ((X.toNat : Int) / 2 ^ (64 - K)) := by
    rw [pureVal_arith' rfl rfl rfl (hxv _ _) hsubE, hshr]
  rw [rotlE, pureVal_arith' rfl rfl rfl hshlE hshrE]
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [rotl_val X h0 h64]

theorem rotl_not_noreturn (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) {d : FunctionDecl}
    (hnr : d.noreturn = false) (hlk : d.linkage = .internal) : ¬ Linked.NoreturnFn ⟨T, us, pr⟩ d := by
  rintro (h | ⟨h, -⟩)
  · rw [hnr] at h; cases h
  · rw [hlk] at h; cases h

/-- **`lffi_rotl`'s specification.** -/
theorem rotl_spec (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec) (log : List Event)
    {d : FunctionDecl} (hnr : d.noreturn = false) (hlk : d.linkage = .internal)
    {m : Mem} (hw : MInv m) (X : UInt64) {K : Nat} (hK0 : 13 ≤ K) (hK1 : K ≤ 32)
    {a' : Act} {m' : Mem} {bs : List BlockId} (stk' : List Frame)
    (hb : BindParams ⟨T, us, pr⟩ (Act.start 0 d rBody) m rBody.params.toList [.int (X.toNat : Int), .int (K : Int)]
      a' m' bs) :
    Exec ⟨T, us, pr⟩ E log (fun st => ∃ k' a'' M, st = .ret (.int ((rotl X K.toUInt64).toNat : Int)) k' a'' stk' M ∧
      ¬ Linked.NoreturnFn ⟨T, us, pr⟩ a''.fn ∧ RotlPost m (M.freeAll k'.scopes))
      (.stmt rBody.body (.endBlock bs .stop) a' stk' m') := by
  change BindParams _ _ m [{ var := lvX, incoming := u64, fenvAccess := false },
    { var := lvB, incoming := tInt, fenvAccess := false }] _ a' m' bs at hb
  cases hb
  case consFlt => exact absurd ‹u64.ty.nonAtomic = CType.float _› (fun h => by cases h)
  case cons hsz hacc hroomX hsX hrest =>
    cases hsz
    cases hacc
    have hcX : CellAt (m.alloc 8 8 [] (.object true)).1 m.next 8 8 :=
      cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    have hsX' : (m.alloc 8 8 [] (.object true)).1.Initialise (.int 8 false) 8 (.blk m.next 0)
        (.int (convInt T .ulong (X.toNat : Int))) m.next 0 _ := hsX
    obtain rfl := initialise_cell_inv hcX hsX'
    have hroomX' : ∃ pl, Mem.Consistent (m.alloc 8 8 [] (.object true)).1 pl := hroomX
    have hw1 := minv_storeMem (v := convInt T .ulong (X.toNat : Int)) hcX
      ((VerifiedCC.Proof.CStep.alloc_pres hroomX') hw).1
    generalize hM1 : storeMem (m.alloc 8 8 [] (.object true)).1 m.next 8 (convInt T .ulong (X.toNat : Int)) = M1
      at hw1 hrest
    have hn1 : M1.next = m.next + 1 := by rw [← hM1, storeMem_fields.2.2.1]; rfl
    cases hrest
    case consFlt => exact absurd ‹tInt.ty.nonAtomic = CType.float _› (fun h => by cases h)
    case cons hsz hacc hroomB hsB hrest =>
      cases hsz
      cases hacc
      cases hrest
      have hcB : CellAt (M1.alloc 4 4 [] (.object true)).1 M1.next 4 4 :=
        cellAt_alloc (by decide) (by decide) (by decide) (by decide)
      have hsB' : (M1.alloc 4 4 [] (.object true)).1.Initialise (.int 4 true) 4 (.blk M1.next 0)
          (.int (convInt T .int (K : Int))) M1.next 0 _ := hsB
      obtain rfl := initialise_cell_inv hcB hsB'
      have hroomB' : ∃ pl, Mem.Consistent (M1.alloc 4 4 [] (.object true)).1 pl := hroomB
      have hw2 := minv_storeMem (v := convInt T .int (K : Int)) hcB
        ((VerifiedCC.Proof.CStep.alloc_pres hroomB') hw1).1
      generalize hM2 : storeMem (M1.alloc 4 4 [] (.object true)).1 M1.next 4 (convInt T .int (K : Int)) = M2 at hw2
      -- The cells.
      have hne : m.next ≠ M1.next := by rw [hn1]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
      have hcx : cellVal M2 m.next 8 false 8 = some (X.toNat : Int) := by
        rw [← hM2, cellVal_storeMem_ne hne, cellVal_alloc_ne hne, ← hM1, cellVal_storeMem' hcX, convInt_u64, wrap_u64]
      have hcb : cellVal M2 M1.next 4 true 4 = some (K : Int) := by
        rw [← hM2, cellVal_storeMem' hcB, convInt_int_small (by omega)]
        simp only [wrapInt, ↓reduceIte, Nat.reduceMul, Option.some.injEq]
        rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; omega
      change Exec _ E log _ (.stmt (.block #[] #[.ret (some rotlE)]) (.endBlock [m.next, M1.next] .stop)
        (actR d m.next M1.next) stk' M2)
      refine exec_block_nil (exec_nullSeq (exec_ret (pv_rotl (by omega) (by omega) hcx hcb) (.done ?_)))
      refine ⟨_, _, _, rfl, rotl_not_noreturn us pr hnr hlk, ?_⟩
      -- The memory once `x` and `b` are freed.
      show RotlPost m (M2.freeAll [m.next, M1.next])
      rw [hn1] at hcb ⊢
      have hag : Agree m M2 := by
        have h1 : Agree m M1 := hM1 ▸ (Agree.refl m).alloc.storeMem (Nat.le_refl _)
        have h2 : Agree m (storeMem (M1.alloc 4 4 [] (.object true)).1 M1.next 4 (convInt T .int (K : Int))) :=
          h1.alloc.storeMem (by rw [hn1]; exact Nat.le_succ _)
        rw [← hM2]; exact h2
      have hcB2 : CellAt M2 (m.next + 1) 4 4 := cellAt_of_cellVal hcb
      have hcX2 : CellAt M2 m.next 8 8 := cellAt_of_cellVal hcx
      have hld : VerifiedCC.Proof.CStep.LiveDistinct M2 [m.next, m.next + 1] := by
        refine ⟨by simp, ?_⟩
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · obtain ⟨blk, h, hok⟩ := hcX2; exact ⟨blk, h, hok.2.1⟩
        · obtain ⟨blk, h, hok⟩ := hcB2; exact ⟨blk, h, hok.2.1⟩
      have hn2 : M2.next = m.next + 2 := by rw [← hM2, storeMem_fields.2.2.1]; show M1.next + 1 = _; rw [hn1]
      refine ⟨(VerifiedCC.Proof.CStep.freeAll_pres _ hw2 hld).1,
        hag.freeAll (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; bomega), ?_⟩
      refine freeAll_dead hw2 fun b hb hnb => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnb
      bomega

end LffiBridge.Examples.SipHash
