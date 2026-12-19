/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
The statements of `lffi_siphash13`, each proved once over an abstract
memory (`SM`): the body's eight objects (`k0`, `k1`, `m`, then `v0`–`v3`
and `b`) are the cells `P`, …, `P + 7` above the entry memory `m₁`,
holding the words `V 0`, …, `V 7` (the first `n` of them initialised).
A compound assignment (`st_cmpV`, `st_cmpFF`), a declaration
(`st_initXor`, `st_initB`) and a call `x = lffi_rotl(x, K)` (`st_callS`,
through `exec_assignCall`, `assignCall_internal` and `rotl_spec`) each
go on in an `SM` with one word updated (`upd`).
-/
import LffiBridge.Examples.SipHashRotl
import LffiBridge.Logic.Calls.AssignInternal

namespace LffiBridge.Examples.SipHash
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

/-! ### The memory -/

/-- `V` with word `i` replaced by `x`. -/
def upd (V : Nat → UInt64) (i : Nat) (x : UInt64) : Nat → UInt64 := fun j => if j = i then x else V j

/-- **The body's memory**: well formed, agreeing with the entry memory
`m₁`, whose `next` is `P`; the cells `P`, …, `P + 7`, the first `n`
holding `V 0`, …, `V (n - 1)`; no live block above them. -/
structure SM (m₁ : Mem) (P n : Nat) (V : Nat → UInt64) (M : Mem) : Prop where
  minv : MInv M
  agree : Agree m₁ M
  base : m₁.next = P
  dead : ∀ b, P + 8 ≤ b → M.aliveB b = false
  cell : ∀ i, i < 8 → CellAt M (P + i) 8 8
  val : ∀ i, i < n → cellVal M (P + i) 8 false 8 = some ((V i).toNat : Int)

section
variable {m₁ : Mem} {P n : Nat} {V : Nat → UInt64} {M : Mem}

theorem SM.store (h : SM m₁ P n V M) {i : Nat} (hi : i < 8) (hin : i < n) (x : UInt64) :
    SM m₁ P n (upd V i x) (storeMem M (P + i) 8 (x.toNat : Int)) where
  minv := minv_storeMem (h.cell i hi) h.minv
  agree := h.agree.storeMem (by rw [h.base]; exact Nat.le_add_right _ _)
  base := h.base
  dead b hb := by rw [storeMem_aliveB]; exact h.dead b hb
  cell j hj := by
    by_cases hji : j = i
    · subst hji; exact cellAt_storeMem (h.cell j hj)
    · exact cellAt_storeMem_ne (by bomega) (h.cell j hj)
  val j hj := by
    by_cases hji : j = i
    · subst hji; rw [cellVal_storeMem' (h.cell j hi), wrap_u64]; simp [upd]
    · rw [cellVal_storeMem_ne (by bomega), h.val j hj]; simp [upd, hji]

theorem SM.init (h : SM m₁ P n V M) (hn : n < 8) (x : UInt64) :
    SM m₁ P (n + 1) (upd V n x) (storeMem M (P + n) 8 (x.toNat : Int)) where
  minv := minv_storeMem (h.cell n hn) h.minv
  agree := h.agree.storeMem (by rw [h.base]; exact Nat.le_add_right _ _)
  base := h.base
  dead b hb := by rw [storeMem_aliveB]; exact h.dead b hb
  cell j hj := by
    by_cases hji : j = n
    · subst hji; exact cellAt_storeMem (h.cell j hj)
    · exact cellAt_storeMem_ne (by bomega) (h.cell j hj)
  val j hj := by
    by_cases hji : j = n
    · subst hji; rw [cellVal_storeMem' (h.cell j hn), wrap_u64]; simp [upd]
    · rw [cellVal_storeMem_ne (by bomega), h.val j (by omega)]; simp [upd, hji]

theorem SM.lt_next (h : SM m₁ P n V M) {i : Nat} (hi : i < 8) : P + i < M.next := by
  obtain ⟨blk, hb, -⟩ := h.cell i hi
  exact lt_next_of_blocks h.minv hb

/-- **A callee's return keeps `SM`**: it leaves the memory agreeing with
the caller's, with no live block of its own. -/
theorem SM.ret (h : SM m₁ P n V M) (hn8 : n ≤ 8) {M' : Mem} (hr : RotlPost M M') : SM m₁ P n V M' where
  minv := hr.1
  agree := h.agree.trans hr.2.1
  base := h.base
  dead b hb := by
    by_cases hlt : b < M.next
    · simp only [Mem.aliveB, hr.2.1.low b hlt]; exact h.dead b hb
    · exact hr.2.2 b (Nat.le_of_not_lt hlt)
  cell j hj := by
    obtain ⟨blk, hb, hok⟩ := h.cell j hj
    exact ⟨blk, by rw [hr.2.1.low _ (h.lt_next hj)]; exact hb, hok⟩
  val j hj := by
    have hlt := h.lt_next (i := j) (by omega)
    rw [← h.val j hj]; simp only [cellVal, hr.2.1.low _ hlt]

theorem SM.congr (h : SM m₁ P n V M) {W : Nat → UInt64} (hW : ∀ i, i < n → V i = W i) : SM m₁ P n W M :=
  { h with val := fun i hi => by rw [← hW i hi]; exact h.val i hi }

theorem SM.consBelow (h : SM m₁ P n V M) (hcb : ConsBelow m₁) : ConsBelow M := hcb.agree h.agree

end

/-! ### Values -/

/-- The word operations of the compound assignments. -/
def uop : ArithOp → UInt64 → UInt64 → UInt64
  | .add => (· + ·)
  | .bitXor => (· ^^^ ·)
  | _ => fun x _ => x

theorem xor_val (X Y : UInt64) :
    convInt T .ulong ((intArith .bitXor false 64 (convInt T .ulong (X.toNat : Int)) (Y.toNat : Int)).getD 0) =
      ((X ^^^ Y).toNat : Int) := by
  rw [convInt_u64]
  simp only [convInt_ulong, intArith, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  have : (BitVec.ofNat 64 X.toNat ^^^ BitVec.ofNat 64 Y.toNat).toNat = (X ^^^ Y).toNat := by
    simp [BitVec.toNat_xor, UInt64.toNat_xor]
  rw [this]
  have := (X ^^^ Y).toNat_lt
  omega

theorem add_val (X Y : UInt64) :
    convInt T .ulong ((intArith .add false 64 (convInt T .ulong (X.toNat : Int)) (Y.toNat : Int)).getD 0) =
      ((X + Y).toNat : Int) := by
  have hX := X.toNat_lt
  have hY := Y.toNat_lt
  rw [convInt_u64]
  show convInt T .ulong (wrapU 64 ((X.toNat : Int) + Y.toNat)) = _
  rw [convInt_ulong, wrapU, UInt64.toNat_add]
  omega

theorem uop_val {o : ArithOp} (ho : o = .add ∨ o = .bitXor) (X Y : UInt64) :
    (intArith o false 64 (convInt T .ulong (X.toNat : Int)) (Y.toNat : Int)).isSome ∧
    convInt T .ulong ((intArith o false 64 (convInt T .ulong (X.toNat : Int)) (Y.toNat : Int)).getD 0) =
      ((uop o X Y).toNat : Int) := by
  rcases ho with rfl | rfl
  · exact ⟨by simp [intArith], add_val X Y⟩
  · exact ⟨by simp [intArith], xor_val X Y⟩

theorem xor_arith (X Y : UInt64) :
    intArith .bitXor false 64 (X.toNat : Int) (Y.toNat : Int) = some ((X ^^^ Y).toNat : Int) := by
  have := xor_val X Y
  rw [convInt_u64] at this
  have hs : (intArith .bitXor false 64 (X.toNat : Int) (Y.toNat : Int)).isSome := by simp [intArith]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  rw [hz, Option.getD_some, convInt_ulong] at this
  rw [hz, ← this]
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz
  rw [← hz]; congr 1; have := (BitVec.ofInt 64 (X.toNat : Int) ^^^ BitVec.ofInt 64 (Y.toNat : Int)).isLt; omega

/-! ### The activation -/

section
variable {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {a : Act}

/-- No object of `lffi_siphash13` is `volatile`. -/
theorem declVol_f (ha : a.body = fBody) (x : String) : declVol ⟨⟨T, us, pr⟩, a⟩ (.local x) = false := by
  simp only [declVol, Act.localVar, ha]
  cases h : List.find? (fun lv => lv.name == x) (fBody.params.toList.map (·.var) ++ fBody.locals.toList) with
  | none => rfl
  | some lv =>
    have hm := List.mem_of_find?_eq_some h
    simp only [fBody, List.map_cons, List.map_nil, List.toList_toArray, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem read_f (ha : a.body = fBody) {x : String} {b : Nat} (hb : a.locals x = some b) (m : Mem) :
    readVal ⟨⟨T, us, pr⟩, a⟩ m (.local x) u64 = cellVal m b 8 false 8 :=
  readVal_eq rfl (declVol_f ha x) (by simp [refBlock, hb]) rfl

theorem pv_rdP (ha : a.body = fBody) {x : String} {b : Nat} (hb : a.locals x = some b) {m : Mem} {w : Int}
    (hc : cellVal m b 8 false 8 = some w) (p₁ p₂ : SrcPos) :
    pureVal ⟨⟨T, us, pr⟩, a⟩ m (rdP x p₁ p₂) = some w := by
  show readVal _ m (.local x) u64 = _; rw [read_f ha hb, hc]

end

/-! ### The statements -/

section
variable {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {E : EnvSpec} {log : List Event}
  {Q : VerifiedCC.C.State → Prop} {a : Act} {stk : List Frame} {kk : Cont}
  {m₁ : Mem} {P : Nat} {V : Nat → UInt64} {M : Mem}

/-- **`x op= e`** for a word `e`. -/
theorem st_cmpE {o : ArithOp} (ho : o = .add ∨ o = .bitXor) {x : String} {i : Nat} {rhs : Ast.Expr} {Y : UInt64}
    {p₀ p₃ : SrcPos} (hM : SM m₁ P 8 V M) (ha : a.body = fBody) (hx : a.locals x = some (P + i)) (hi : i < 8)
    (hv : pureVal ⟨⟨T, us, pr⟩, a⟩ M rhs = some (Y.toNat : Int))
    (h : ∀ M', SM m₁ P 8 (upd V i (uop o (V i) Y)) M' → Exec ⟨T, us, pr⟩ E log Q (.stmt .null kk a stk M')) :
    Exec ⟨T, us, pr⟩ E log Q (.stmt (.expr (.mk (.compoundAssign o (.unsigned 64) (var x u64 p₀) rhs ulong .usualArith
      .assign false) ulong .rvalue p₃)) kk a stk M) := by
  obtain ⟨hs, he⟩ := uop_val ho (V i) Y
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  rw [hz, Option.getD_some] at he
  have hc : Cmp ⟨⟨T, us, pr⟩, a⟩ M o (.unsigned 64) (var x u64 p₀) rhs ulong .usualArith .assign (P + i) 8 false 8
      ((V i).toNat : Int) (Y.toNat : Int) z .ulong :=
    ⟨⟨.local x, u64, p₀, rfl, by simp [refBlock, hx], rfl, declVol_f ha x, rfl, rfl⟩, hM.val i hi, hv,
      ⟨.ulong, false, 64, rfl, rfl, rfl, rfl, hz⟩⟩
  refine exec_compoundStmt hc ?_
  have he' : convInt (⟨T, us, pr⟩ : Linked).target .ulong z = ((uop o (V i) Y).toNat : Int) := he
  rw [he']
  exact h _ (hM.store hi hi _)

/-- **`x op= y`** (`cmpV`). -/
theorem st_cmpV {o : ArithOp} (ho : o = .add ∨ o = .bitXor) {x y : String} {i j : Nat} {p₀ p₁ p₂ p₃ : SrcPos}
    (hM : SM m₁ P 8 V M) (ha : a.body = fBody) (hx : a.locals x = some (P + i)) (hi : i < 8)
    (hy : a.locals y = some (P + j)) (hj : j < 8)
    (h : ∀ M', SM m₁ P 8 (upd V i (uop o (V i) (V j))) M' → Exec ⟨T, us, pr⟩ E log Q (.stmt .null kk a stk M')) :
    Exec ⟨T, us, pr⟩ E log Q (.stmt (cmpV o x y p₀ p₁ p₂ p₃) kk a stk M) :=
  st_cmpE ho hM ha hx hi (pv_rdP ha hy (hM.val j hj) p₁ p₂) h

/-- **`v2 ^= 0xff`** (`cmpFF`). -/
theorem st_cmpFF {i : Nat} {p₀ p₁ p₂ p₃ : SrcPos}
    (hM : SM m₁ P 8 V M) (ha : a.body = fBody) (hx : a.locals "v2" = some (P + i)) (hi : i < 8)
    (h : ∀ M', SM m₁ P 8 (upd V i (V i ^^^ 255)) M' → Exec ⟨T, us, pr⟩ E log Q (.stmt .null kk a stk M')) :
    Exec ⟨T, us, pr⟩ E log Q (.stmt (cmpFF p₀ p₁ p₂ p₃) kk a stk M) :=
  st_cmpE (Y := 255) (.inr rfl) hM ha hx hi (by
    show (if _ then _ else _) = _
    simp only [intConvKind, Ast.Expr.ty, intTy, tInt, ulong]
    show Option.map _ (some 255) = _
    rfl) h

/-- **`uint64_t x = k ^ C;`** (`initXor`), the `n`-th object. -/
theorem st_initXor {x k : String} {c : Int} {C : UInt64} (hC : c = (C.toNat : Int)) {n j : Nat} {lv : LocalVar}
    {p₀ p₁ p₂ p₃ p₄ p₅ : SrcPos} (hM : SM m₁ P n V M) (hn : n < 8) (ha : a.body = fBody)
    (hx : a.locals x = some (P + n)) (hlv : a.localVar x = some lv) (hlt : lv.type = u64)
    (hk : a.locals k = some (P + j)) (hj : j < n)
    (h : ∀ M', SM m₁ P (n + 1) (upd V n (V j ^^^ C)) M' → Exec ⟨T, us, pr⟩ E log Q (.stmt .null kk a stk M')) :
    Exec ⟨T, us, pr⟩ E log Q (.stmt (initXor x k c p₀ p₁ p₂ p₃ p₄ p₅) kk a stk M) := by
  subst hC
  have hv : pureVal ⟨⟨T, us, pr⟩, a⟩ M (.mk (.conv .assign
      (.mk (.arith .bitXor (.unsigned 64) (.mk (.conv .usualArith (rdP k p₀ p₁) false false) ullong .rvalue p₂)
        (.mk (.intConst (C.toNat : Int)) ullong .rvalue p₃) false) ullong .rvalue p₄) false false) ulong .rvalue p₅) =
      some (((V j) ^^^ C).toNat : Int) := by
    have h1 := pv_rdP (us := us) (pr := pr) ha hk (hM.val j hj) p₀ p₁
    have h2 : pureVal ⟨⟨T, us, pr⟩, a⟩ M (.mk (.conv .usualArith (rdP k p₀ p₁) false false) ullong .rvalue p₂) =
        some ((V j).toNat : Int) := by
      show (if _ then _ else _) = _
      simp only [intConvKind, rdP, Ast.Expr.ty, intTy, u64, ullong]
      show Option.map _ (pureVal _ M (rdP k p₀ p₁)) = _
      rw [h1, Option.map_some, convInt_ullong_u64]
    have h3 := pureVal_arith' (X := ⟨⟨T, us, pr⟩, a⟩) (m := M) (o := .bitXor) (k := .unsigned 64) (f := false)
      (t := ullong) (c := .rvalue) (l := p₄) (b := .mk (.intConst (C.toNat : Int)) ullong .rvalue p₃) rfl rfl rfl h2 rfl
    rw [xor_arith] at h3
    show (if _ then _ else _) = _
    simp only [intConvKind, Ast.Expr.ty, intTy, ullong, ulong]
    exact (congrArg (Option.map _) h3).trans (by rw [Option.map_some, convInt_u64])
  exact exec_init hx hlv (by rw [hlt]; rfl) (by rw [hlt]; rfl) (by rw [hlt]; rfl) (by rw [hlt]; rfl) (hM.cell n hn) hv
    (h _ (hM.init hn _))

/-- **`uint64_t b = (uint64_t)8 << 56;`** (`initB`), the `n`-th object. -/
theorem st_initB {n : Nat} {lv : LocalVar} {p₀ p₁ p₂ p₃ : SrcPos} (hM : SM m₁ P n V M) (hn : n < 8)
    (hx : a.locals "b" = some (P + n)) (hlv : a.localVar "b" = some lv) (hlt : lv.type = u64)
    (h : ∀ M', SM m₁ P (n + 1) (upd V n ((8 : UInt64) <<< 56)) M' → Exec ⟨T, us, pr⟩ E log Q (.stmt .null kk a stk M')) :
    Exec ⟨T, us, pr⟩ E log Q (.stmt (initB p₀ p₁ p₂ p₃) kk a stk M) := by
  have hB : (((8 : UInt64) <<< 56).toNat : Int) = 576460752303423488 := by
    rw [UInt64.toNat_shiftLeft]; rfl
  have h8 : pureVal ⟨⟨T, us, pr⟩, a⟩ M (.mk (.conv .cast (.mk (.intConst 8) tInt .rvalue p₀) true false) u64 .rvalue p₁) =
      some 8 := by
    show (if _ then _ else _) = _
    simp only [intConvKind, Ast.Expr.ty, intTy, tInt, u64]
    show Option.map _ (some 8) = _
    rfl
  have hv : pureVal ⟨⟨T, us, pr⟩, a⟩ M (.mk (.arith .shl (.unsigned 64)
      (.mk (.conv .cast (.mk (.intConst 8) tInt .rvalue p₀) true false) u64 .rvalue p₁)
      (.mk (.intConst 56) tInt .rvalue p₂) false) u64 .rvalue p₃) = some (((8 : UInt64) <<< 56).toNat : Int) := by
    rw [pureVal_arith' rfl rfl rfl h8 rfl, hB]
    simp only [intArith]; rw [ite_eq_right (by omega)]; rfl
  exact exec_init hx hlv (by rw [hlt]; rfl) (by rw [hlt]; rfl) (by rw [hlt]; rfl) (by rw [hlt]; rfl) (hM.cell n hn) hv
    (h _ (hM.init hn _))

/-- The return's value, `v0 ^ v1 ^ v2 ^ v3`. -/
theorem pv_retE (ha : a.body = fBody) {b₀ b₁ b₂ b₃ : Nat} (h₀ : a.locals "v0" = some b₀) (h₁ : a.locals "v1" = some b₁)
    (h₂ : a.locals "v2" = some b₂) (h₃ : a.locals "v3" = some b₃) {W₀ W₁ W₂ W₃ : UInt64}
    (c₀ : cellVal M b₀ 8 false 8 = some (W₀.toNat : Int)) (c₁ : cellVal M b₁ 8 false 8 = some (W₁.toNat : Int))
    (c₂ : cellVal M b₂ 8 false 8 = some (W₂.toNat : Int)) (c₃ : cellVal M b₃ 8 false 8 = some (W₃.toNat : Int))
    (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ : SrcPos) :
    pureVal ⟨⟨T, us, pr⟩, a⟩ M (retE p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀) =
      some ((W₀ ^^^ W₁ ^^^ W₂ ^^^ W₃).toNat : Int) := by
  have hx := xor_arith
  have e01 : pureVal ⟨⟨T, us, pr⟩, a⟩ M (xorE (rdP "v0" p₀ p₁) (rdP "v1" p₂ p₃) p₄) = some ((W₀ ^^^ W₁).toNat : Int) := by
    rw [xorE, pureVal_arith' rfl rfl rfl (pv_rdP ha h₀ c₀ _ _) (pv_rdP ha h₁ c₁ _ _), hx]
  have e012 : pureVal ⟨⟨T, us, pr⟩, a⟩ M (xorE (xorE (rdP "v0" p₀ p₁) (rdP "v1" p₂ p₃) p₄) (rdP "v2" p₅ p₆) p₇) =
      some ((W₀ ^^^ W₁ ^^^ W₂).toNat : Int) := by
    rw [xorE, pureVal_arith' rfl rfl rfl e01 (pv_rdP ha h₂ c₂ _ _), hx]
  rw [retE, xorE, pureVal_arith' rfl rfl rfl e012 (pv_rdP ha h₃ c₃ _ _), hx]

end

/-! ### The call `x = lffi_rotl(x, K)` -/

/-- **Where `lffi_rotl` is**: in unit 0 of the link its name resolves to
the block `bf`, below the entry memory's `next`, which in that memory is
a live function block of `lffi_rotl`; its definition `d` there has the
type `rotlFT` and the body `rBody`, internal linkage, and is not
`_Noreturn`. -/
structure RotlAt (L : Linked) (m₁ : Mem) (d : FunctionDecl) (bf : BlockId) : Prop where
  res : L.resolve 0 "lffi_rotl" = some bf
  lt : bf < m₁.next
  blk : ∃ blk, m₁.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function (some 0) "lffi_rotl"
  defn : L.funDefIn 0 "lffi_rotl" = some (d, rBody)
  ty : d.type = rotlFT
  nr : d.noreturn = false
  lk : d.linkage = .internal

section
variable {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {E : EnvSpec} {log : List Event}
  {Q : VerifiedCC.C.State → Prop} {a : Act} {stk : List Frame} {kk : Cont}
  {m₁ : Mem} {P : Nat} {V : Nat → UInt64} {M : Mem} {d : FunctionDecl} {bf : BlockId}

/-- The room for `lffi_rotl`'s parameters, bound to `X` and `K`. -/
theorem rotl_bind (hw : MInv M) (hcb : ConsBelow M) (X K : Int) :
    ∃ a' m' bs, BindParams ⟨T, us, pr⟩ (Act.start 0 d rBody) M rBody.params.toList [.int X, .int K] a' m' bs := by
  have hroom1 := room_alloc (size := 8) (align := 8) (vol := []) (kind := .object true) (owner := .unit) (rl := false)
    hw hcb (by decide) (by decide)
  have hcX : CellAt (M.alloc 8 8 [] (.object true)).1 M.next 8 8 :=
    cellAt_alloc (by decide) (by decide) (by decide) (by decide)
  have hw1 := minv_storeMem (v := convInt T .ulong X) hcX ((VerifiedCC.Proof.CStep.alloc_pres hroom1) hw).1
  have hcb1 : ConsBelow (storeMem (M.alloc 8 8 [] (.object true)).1 M.next 8 (convInt T .ulong X)) :=
    hcb.alloc.storeMem
  generalize hM1 : storeMem (M.alloc 8 8 [] (.object true)).1 M.next 8 (convInt T .ulong X) = M1 at hw1 hcb1
  have hroom2 := room_alloc (size := 4) (align := 4) (vol := []) (kind := .object true) (owner := .unit) (rl := false)
    hw1 hcb1 (by decide) (by decide)
  have hcB : CellAt (M1.alloc 4 4 [] (.object true)).1 M1.next 4 4 :=
    cellAt_alloc (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, _, _, .cons (n := 8) (c := .int 8 false) (al := 8) rfl rfl hroom1 ?_
    (.cons (n := 4) (c := .int 4 true) (al := 4) rfl rfl hroom2 (initialise_cell hcB _) .nil)⟩
  rw [← hM1]
  exact initialise_cell hcX _

/-- **`x = lffi_rotl(x, K);`** (`callS`), for `13 ≤ K ≤ 32`. -/
theorem st_callS {x : String} {i : Nat} {c : Int} (K : Nat) (hc : c = K) (hK0 : 13 ≤ K) (hK1 : K ≤ 32)
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : SrcPos} (hR : RotlAt ⟨T, us, pr⟩ m₁ d bf) (hcb : ConsBelow m₁)
    (hM : SM m₁ P 8 V M) (ha : a.body = fBody) (hu : a.unit = 0) (hx : a.locals x = some (P + i)) (hi : i < 8)
    (h : ∀ M', SM m₁ P 8 (upd V i (rotl (V i) K.toUInt64)) M' → Exec ⟨T, us, pr⟩ E log Q (.stmt .null kk a stk M')) :
    Exec ⟨T, us, pr⟩ E log Q (.stmt (callS x c p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇) kk a stk M) := by
  subst hc
  obtain ⟨blk, hblk, hal, hkind⟩ := hR.blk
  have hblkM : M.blocks bf = some blk := by rw [hM.agree.low bf hR.lt]; exact hblk
  have hA : AsgL ⟨⟨T, us, pr⟩, a⟩ M (var x u64 p₀) (P + i) 8 false 8 :=
    ⟨⟨.local x, u64, p₀, rfl, by simp [refBlock, hx], rfl, declVol_f ha x, rfl⟩, hM.cell i hi⟩
  have hbf : refBlock ⟨⟨T, us, pr⟩, a⟩ (.global "lffi_rotl" none) = some bf := by
    simp only [refBlock, hu]; exact hR.res
  have hcompat : Linked.CompatTy ⟨T, us, pr⟩ 0 a.unit (.function d.type) (.function rotlFT) := by
    rw [hu, hR.ty]; exact Linked.compatTy_none rfl
  have hargs : ArgsOK T (Linked.CompatTy ⟨T, us, pr⟩ a.unit 0) (!rotlFT.prototyped && rBody.knr) d.type.variadic
      (#[rdP x p₃ p₄, .mk (.intConst (K : Int)) tInt .rvalue p₅].toList.map (·.ty.ty))
      (rBody.params.toList.map (·.incoming.ty.nonAtomic)) [.int ((V i).toNat : Int), .int (K : Int)] := by
    rw [hu, hR.ty]
    exact .cons (.inl (Linked.compatTy_none rfl)) (.cons (.inl (Linked.compatTy_none rfl)) .nil)
  have hcall := assignCall_internal (L := ⟨T, us, pr⟩) (a := a) (E := E) (log := log) (c := .discard) (k := kk)
    (stk := stk) (lhs := var x u64 p₀) (ty := ulong) (Mr := RotlPost M) (rf := .global "lffi_rotl" none) (tf := fnQT)
    (lv := p₁) (pT := fnPtrQT) (lf := p₂) (gen := false) (cty := ulong) (ccat := .rvalue) (cl := p₆) (v := ((rotl (V i) K.toUInt64).toNat : Int))
    hblkM hal hkind hR.defn (by rw [hR.ty]; rfl) rfl hcompat hargs (rotl_bind hM.minv (hM.consBelow hcb) _ _)
    (fun a' m' bs stk' hb => rotl_spec us pr E log hR.nr hR.lk hM.minv (V i) hK0 hK1 stk' hb)
  refine only_exprS.exec ((exec_assignCall notAsm_discard hA (fun M' hr => (hM.ret (Nat.le_refl _) hr).cell i hi) hbf
    (pv_rdP ha hx (hM.val i hi) p₃ p₄) rfl hcall).bind ?_)
  rintro _ ⟨M', fp, hr, rfl⟩
  exact only_discardV.exec (h _ ((hM.ret (Nat.le_refl _) hr).store hi hi _))

end

end LffiBridge.Examples.SipHash
