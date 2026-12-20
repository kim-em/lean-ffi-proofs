import LffiBridge.Examples.Fnv1a
import LffiBridge.Logic.Tactic
import LffiBridge.Logic.Locals
import LffiBridge.Bridge

namespace LffiBridge.Examples.Fnv1a
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

abbrev T : Target := Target.x86_64_linux

variable {u : Nat}

/-- `omega`, with `BlockId` (an abbreviation of `Nat`) unfolded. -/
macro "bomega" : tactic => `(tactic| (try simp only [VerifiedCC.Spike.BlockId] at *) <;> omega)

/-- The activation after binding the parameter `w` to block `P`. -/
def actW (u : Nat) (d : FunctionDecl) (P : Nat) : Act := (Act.start u d fBody).bind "w" P

/-- **What the body reaches**: a return of `x` to `stk`, in an activation
of the same function, in a memory that, once the return frees its
scopes, is well formed, closed if the entry memory `m` was, records
constraints about allocated blocks only (`ConsBelow`), and agrees with
`m` (`Agree`: `m`'s blocks as they were). -/
def FnvPost (m : Mem) (a : Act) (stk : List Frame) (x : Int) (st : State) : Prop :=
  ∃ (k : Cont) (a₁ : Act) (M : Mem), st = .ret (.int x) k a₁ stk M ∧ a₁.fn = a.fn ∧ a₁.unit = a.unit ∧
    MInv (M.freeAll k.scopes) ∧ (m.EnvClosed → (M.freeAll k.scopes).EnvClosed) ∧ ConsBelow (M.freeAll k.scopes) ∧
    Agree m (M.freeAll k.scopes)

/-- The memory obligations at the return: the loop's memory, with `i`
freed and then `h` and `w`. -/
theorem final_ok {m₁ M0 : Mem} {P : Nat} (hw : MInv m₁) (hcb : ConsBelow m₁) (hP : m₁.next = P)
    (hwM0 : MInv M0) (hag : Agree m₁ M0) (hn : M0.next = P + 3) (hcW : CellAt M0 P 8 8) (hcH : CellAt M0 (P + 1) 8 8)
    (hcI : CellAt M0 (P + 2) 4 4) (X Y : Int) :
    let G := ((storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y).freeAll [P + 2]).freeAll [P + 1, P]
    MInv G ∧ (m₁.EnvClosed → G.EnvClosed) ∧ ConsBelow G ∧ Agree m₁ G := by
  intro G
  have hcH' : CellAt (storeMem M0 (P + 1) 8 X) (P + 1) 8 8 := cellAt_storeMem hcH
  have hF' : MInv (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) :=
    minv_storeMem (cellAt_storeMem_ne (by simp) hcI) (minv_storeMem hcH hwM0)
  have hG : G = (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y).freeAll [P + 2, P + 1, P] := freeAll_append _ _ _
  have alive : ∀ {b n al}, CellAt (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) b n al →
      (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y).isAlive b := fun ⟨blk, h, hok⟩ => ⟨blk, h, hok.2.1⟩
  have hld : VerifiedCC.Proof.CStep.LiveDistinct (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) [P + 2, P + 1, P] := by
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact alive (cellAt_storeMem (cellAt_storeMem_ne (by simp) hcI))
    · exact alive (cellAt_storeMem_ne (by simp) hcH')
    · exact alive (cellAt_storeMem_ne (by simp) (cellAt_storeMem_ne (by simp) hcW))
  have hag' : Agree m₁ G := by
    rw [hG]
    refine ((hag.storeMem (by bomega)).storeMem (by bomega)).freeAll ?_
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; bomega
  have hwG : MInv G := hG ▸ (VerifiedCC.Proof.CStep.freeAll_pres _ hF' hld).1
  refine ⟨hwG, fun hc => envClosed_of_agree hag' hw hc ?_, hcb.agree hag', hag'⟩
  rw [hG]
  refine freeAll_dead hF' fun b hb hnb => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnb
  rw [storeMem_fields.2.2.1, storeMem_fields.2.2.1, hn]
  bomega


section cells
variable {M0 : Mem} {P : Nat}

theorem cell_h (hcH : CellAt M0 (P + 1) 8 8) (X Y : Int) :
    cellVal (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) (P + 1) 8 false 8 = some (wrapInt false 8 X) := by
  rw [cellVal_storeMem_ne (by simp), cellVal_storeMem' hcH]

theorem cell_i (hcI : CellAt M0 (P + 2) 4 4) (X Y : Int) :
    cellVal (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) (P + 2) 4 true 4 = some (wrapInt true 4 Y) := by
  rw [cellVal_storeMem' (cellAt_storeMem_ne (by simp) hcI)]

theorem cell_w {v : Int} (hcW : cellVal M0 P 8 false 8 = some v) (X Y : Int) :
    cellVal (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) P 8 false 8 = some v := by
  rw [cellVal_storeMem_ne (by simp), cellVal_storeMem_ne (by simp), hcW]

theorem canon_h (X Y Z : Int) :
    storeMem (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) (P + 1) 8 Z =
      storeMem (storeMem M0 (P + 1) 8 Z) (P + 2) 4 Y := by
  rw [storeMem_comm (by simp), storeMem_storeMem]

theorem canon_i (X Y Z : Int) :
    storeMem (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Y) (P + 2) 4 Z =
      storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 Z := storeMem_storeMem

end cells

/-- The activation in the loop. -/
abbrev actI (u : Nat) (d : FunctionDecl) (P : Nat) : Act := ((actW u d P).bind "h" (P + 1)).bind "i" (P + 2)

theorem declVol_I (L : Linked) (d : FunctionDecl) (P : Nat) (x : String) (hx : x = "w" ∨ x = "h" ∨ x = "i") :
    declVol ⟨L, actI u d P⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;>
  · simp [declVol, Act.localVar, Act.bind, actW, Act.start, fBody, lvW, lvH, lvI, u64, tInt]; rfl

theorem read_h {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} (d : FunctionDecl) (P : Nat) (m : Mem) :
    readVal ⟨⟨T, us, pr⟩, actI u d P⟩ m (.local "h") u64 = cellVal m (P + 1) 8 false 8 :=
  readVal_eq rfl (declVol_I _ d P "h" (by simp)) (by simp [refBlock, Act.bind]) rfl

theorem read_i {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} (d : FunctionDecl) (P : Nat) (m : Mem) :
    readVal ⟨⟨T, us, pr⟩, actI u d P⟩ m (.local "i") tInt = cellVal m (P + 2) 4 true 4 :=
  readVal_eq rfl (declVol_I _ d P "i" (by simp)) (by simp [refBlock, Act.bind]) rfl

theorem read_w {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} (d : FunctionDecl) (P : Nat) (m : Mem) :
    readVal ⟨⟨T, us, pr⟩, actI u d P⟩ m (.local "w") u64 = cellVal m P 8 false 8 :=
  readVal_eq rfl (declVol_I _ d P "w" (by simp)) (by simp [refBlock, Act.bind, actW]) rfl

theorem wrap_u64 (H : UInt64) : wrapInt false 8 (H.toNat : Int) = H.toNat := by
  have := H.toNat_lt
  simp only [wrapInt, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reduceMul]
  omega

theorem wrap_i {j : Nat} (hj : j ≤ 8) : wrapInt true 4 (j : Int) = j := by
  simp only [wrapInt, ↓reduceIte, Nat.reduceMul]
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  omega

theorem freeAll_nil (m : Mem) : m.freeAll [] = m := rfl

theorem ulong_size : (T.intLayout .ulong).size = 8 := rfl
theorem ulong_align : (T.intLayout .ulong).align = 8 := rfl
theorem ulong_signed : T.isSigned .ulong = false := rfl
theorem int_size : (T.intLayout .int).size = 4 := rfl
theorem int_align : (T.intLayout .int).align = 4 := rfl
theorem int_signed : T.isSigned .int = true := rfl

theorem convInt_ulong (v : Int) : convInt T .ulong v = v % 2 ^ 64 := rfl
theorem convInt_ullong (v : Int) : convInt T .ullong v = v % 2 ^ 64 := rfl

theorem xor_val (H : UInt64) (b : UInt8) :
    convInt T .ulong ((intArith .bitXor false 64 (convInt T .ulong (H.toNat : Int)) (b.toNat : Int)).getD 0) =
      ((H ^^^ b.toUInt64).toNat : Int) := by
  have hH := H.toNat_lt
  have hb := b.toNat_lt
  have h1 : (H.toNat : Int) % 2 ^ 64 = H.toNat := by omega
  simp only [convInt_ulong, h1, intArith, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  have : (BitVec.ofNat 64 H.toNat ^^^ BitVec.ofNat 64 b.toNat).toNat = (H ^^^ b.toUInt64).toNat := by
    have hb64 : b.toNat < 2 ^ 64 := by omega
    simp [BitVec.toNat_xor, UInt64.toNat_xor, Nat.mod_eq_of_lt hb64]
  rw [this]
  have := (H ^^^ b.toUInt64).toNat_lt
  omega

theorem mul_val (X : UInt64) :
    convInt T .ulong ((intArith .mul false 64 (convInt T .ullong (X.toNat : Int)) 1099511628211).getD 0) =
      ((X * prime).toNat : Int) := by
  have hX := X.toNat_lt
  have h1 : (X.toNat : Int) % 2 ^ 64 = X.toNat := by omega
  rw [convInt_ullong, h1]
  show ((X.toNat : Int) * 1099511628211 % 2 ^ 64) % 2 ^ 64 = _
  rw [UInt64.toNat_mul]
  have : prime.toNat = 1099511628211 := rfl
  rw [this, Int.emod_emod]
  have e : ((X.toNat * 1099511628211 % 2 ^ 64 : Nat) : Int) = (X.toNat : Int) * 1099511628211 % 2 ^ 64 := by
    rw [Int.natCast_emod, Int.natCast_mul]; rfl
  exact e.symm


theorem intTy_int : intTy tInt = true := rfl
theorem intTy_u64 : intTy u64 = true := rfl
theorem intTy_ulong : intTy ulong = true := rfl
theorem ty_int : tInt.ty = .int .int := rfl
theorem ty_ulong : ulong.ty = .int .ulong := rfl

theorem byte_eq (W : UInt64) (j : Nat) (hj : j < 8) :
    (BitVec.ofInt 64 ((W.toNat : Int) / 2 ^ (8 * j)) &&& BitVec.ofInt 64 255).toNat = (byteAt W j).toNat := by
  have e1 : ((W.toNat : Int) / 2 ^ (8 * j)) = ((W.toNat / 2 ^ (8 * j) : Nat) : Int) := by
    rw [Int.natCast_ediv]; push_cast; rfl
  rw [e1, BitVec.ofInt_natCast, BitVec.toNat_and]
  have e2 : (BitVec.ofInt 64 255).toNat = 255 := rfl
  rw [e2, BitVec.toNat_ofNat]
  have hW := W.toNat_lt
  have h3 : W.toNat / 2 ^ (8 * j) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hW
  rw [Nat.mod_eq_of_lt h3]
  simp only [byteAt, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have h4 : (8 * j.toUInt64).toNat % 64 = 8 * j := by
    rw [UInt64.toNat_mul]; simp; omega
  rw [h4, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8
theorem pv_cond {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {d : FunctionDecl} {P : Nat} {m : Mem}
    {j : Int} (hi : cellVal m (P + 2) 4 true 4 = some j) :
    pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m condE = some (if j < 8 then 1 else 0) := by
  simp [pureVal, condE, rd, var, read_i, hi, Ast.Expr.ty, cmpIsInt, cmpNum, intTy_int]

theorem pv_ret {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {d : FunctionDecl} {P : Nat} {m : Mem} :
    pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m retE = cellVal m (P + 1) 8 false 8 := by
  simp [pureVal, retE, rd, var, read_h]

theorem pureVal_arith' {X : Ctx} {m : Mem} {o : ArithOp} {k : ArithKind} {a b : Expr} {f : Bool} {t : QualType}
    {c : ValueCat} {l : SrcPos} {s : Bool} {w : Nat} {x y : Int} (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hk : arithIntOf k = some (s, w)) (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.arith o k a b f) t c l) = intArith o s w x y := by
  simp [pureVal, ha, hb, hk, hx, hy]

theorem pv_byte {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {d : FunctionDecl} {P : Nat} {m : Mem}
    {W : UInt64} {j : Nat} (hj : j < 8) (hw : cellVal m P 8 false 8 = some (W.toNat : Int))
    (hi : cellVal m (P + 2) 4 true 4 = some (j : Int)) :
    pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m byteE = some ((byteAt W j).toNat : Int) := by
  have hm : intArith .mul true 32 8 (j : Int) = some (8 * (j : Int)) := by
    simp only [intArith, ↓reduceIte, checkS, FitsSigned]; rw [ite_eq_left (by constructor <;> omega)]
  have hs : intArith .shr false 64 (W.toNat : Int) (8 * (j : Int)) = some ((W.toNat : Int) / 2 ^ (8 * j)) := by
    simp only [intArith]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    have : (8 * (j : Int)).toNat = 8 * j := by omega
    rw [this]
  have h8 : pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m (.mk (.intConst 8) tInt .rvalue (ps 17 17 2331)) = some 8 := rfl
  have hiv : pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m (rd "i" tInt (ps 17 21 2335)) = some (j : Int) := by
    show readVal _ m (.local "i") tInt = _; rw [read_i, hi]
  have hwv : pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m (rd "w" u64 (ps 17 11 2325)) = some (W.toNat : Int) := by
    show readVal _ m (.local "w") u64 = _; rw [read_w, hw]
  have h255 : pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m c255E = some 255 := rfl
  have hmul : pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m mulIE = some (8 * (j : Int)) := by
    rw [mulIE, pureVal_arith' rfl rfl rfl h8 hiv, hm]
  have hsh : pureVal ⟨⟨T, us, pr⟩, actI u d P⟩ m shiftE = some ((W.toNat : Int) / 2 ^ (8 * j)) := by
    rw [shiftE, pureVal_arith' rfl rfl rfl hwv hmul, hs]
  rw [byteE, pureVal_arith' rfl rfl rfl hsh h255]
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [byte_eq W j hj]

theorem pureVal_const {X : Ctx} {m : Mem} {v : Int} {t : QualType} {c : ValueCat} {l : SrcPos} :
    pureVal X m (.mk (.intConst v) t c l) = some v := rfl

theorem hashAt_succ' (W : UInt64) (j : Nat) :
    (hashAt W j ^^^ (byteAt W j).toUInt64) * prime = hashAt W (j + 1) := by rw [hashAt_succ]; rfl

theorem inc_val {j : Nat} (hj : j < 8) :
    convInt T .int ((intArith .add true 32 (convInt T .int (j : Int)) 1).getD 0) = ((j + 1 : Nat) : Int) := by
  have e : ∀ k : Nat, k ≤ 8 → convInt T .int (k : Int) = k := fun k hk => wrap_i hk
  rw [e j (by omega), intArith_add_signed ⟨by simp; omega, by simp; omega⟩, Option.getD_some]
  have := e (j + 1) (by omega)
  push_cast at this ⊢
  exact this

theorem cellVal_freeAll_ne {m : Mem} {bs : List BlockId} {b : BlockId} (hb : b ∉ bs) (n : Nat) (s : Bool) (al : Nat) :
    cellVal (m.freeAll bs) b n s al = cellVal m b n s al := by
  simp only [cellVal, LffiBridge.freeAll_blocks_not_mem m bs hb]

theorem cell_iN {M0 : Mem} {P : Nat} (hcI : CellAt M0 (P + 2) 4 4) (X : Int) {j : Nat} (hj : j ≤ 8) :
    cellVal (storeMem (storeMem M0 (P + 1) 8 X) (P + 2) 4 j) (P + 2) 4 true 4 = some (j : Int) := by
  rw [cell_i hcI, wrap_i hj]

theorem lt_of_ite {j : Nat} (h : (if (j : Int) < 8 then (1 : Int) else 0) ≠ 0) : j < 8 := by
  by_cases hj : (j : Int) < 8
  · omega
  · simp [hj] at h

theorem eq_of_ite {j : Nat} (h : (if (j : Int) < 8 then (1 : Int) else 0) = 0) (hj : j ≤ 8) : j = 8 := by
  by_cases hj' : (j : Int) < 8
  · simp [hj'] at h
  · omega

theorem fnv_body (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec)
    (d : FunctionDecl) (stk : List Frame) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp)
    (m₁ m₂ : Mem) (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId)
    (hw : MInv m₁) (hcb : ConsBelow m₁)
    (hd : OfAbiList T (Linked.comps ⟨T, us, pr⟩ u) (Linked.enums ⟨T, us, pr⟩ u) m₁
      (fBody.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs)
    (hb : BindParams ⟨T, us, pr⟩ (Act.start u d fBody) m₂ fBody.params.toList vs a' m₃ bs) :
    ∃ w : BitVec 64, args = [.mk 64 w] ∧
      Exec ⟨T, us, pr⟩ E (log ++ [.callIn fa args ops])
        (FnvPost m₁ a' (recordEv stk (.callIn fa args ops)) (fnv1aWord (.ofBitVec w)).toNat)
        (.stmt fBody.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops)) m₃) := by
  change OfAbiList _ _ _ m₁ [.int .ulong] args m₂ vs at hd
  obtain _ | ⟨h1, h2⟩ := hd
  cases h2
  obtain _ | _ | _ | _ | _ | _ | _ | _ := h1
  rename_i n w _ _ hsz
  cases hsz
  refine ⟨w, rfl, ?_⟩
  change BindParams _ _ m₁ [{ var := lvW, incoming := u64, fenvAccess := false }] _ a' m₃ bs at hb
  cases hb
  case consFlt => exact absurd ‹u64.ty.nonAtomic = CType.float _› (fun h => by cases h)
  case cons hsz hacc hroomW hs hrest =>
    cases hsz
    cases hacc
    cases hrest
    have hcW : CellAt (m₁.alloc 8 8 [] (.object true)).1 m₁.next 8 8 :=
      cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    have hs' : (m₁.alloc 8 8 [] (.object true)).1.Initialise (.int 8 false) 8 (.blk m₁.next 0)
        (.int (convInt T .ulong (w.toNat : Int))) m₁.next 0 m₃ := hs
    have hm := initialise_cell_inv hcW hs'
    subst hm
    have hroomW' : ∃ pl, Mem.Consistent (m₁.alloc 8 8 [] (.object true)).1 pl := hroomW
    show Exec ⟨T, us, pr⟩ E (log ++ [.callIn fa [.mk 64 w] ops])
      (FnvPost m₁ ((Act.start u d fBody).bind "w" m₁.next) (recordEv stk (.callIn fa [.mk 64 w] ops)) _)
      (.stmt bodyStmt (.endBlock [m₁.next] .stop) ((Act.start u d fBody).bind "w" m₁.next)
        (recordEv stk (.callIn fa [.mk 64 w] ops))
        (storeMem (m₁.alloc 8 8 [] (.object true)).1 m₁.next 8 (convInt T .ulong (w.toNat : Int))))
    generalize hS : recordEv stk (.callIn fa [.mk 64 w] ops) = S
    generalize hlg : log ++ [.callIn fa [.mk 64 w] ops] = lg
    generalize hM3 : storeMem (m₁.alloc 8 8 [] (.object true)).1 m₁.next 8 (convInt T .ulong (w.toNat : Int)) = M3
    have hw3 : MInv M3 := hM3 ▸ minv_storeMem hcW ((VerifiedCC.Proof.CStep.alloc_pres hroomW') hw).1
    have hcb3 : ConsBelow M3 := hM3 ▸ hcb.alloc.storeMem
    have hn3 : M3.next = m₁.next + 1 := by rw [← hM3, storeMem_fields.2.2.1]; rfl
    clear hs hroomW hs' hroomW'
    show Exec ⟨T, us, pr⟩ E lg (FnvPost m₁ (actW u d m₁.next) S _) (.stmt bodyStmt (.endBlock [m₁.next] .stop) (actW u d m₁.next) S M3)
    have hAh : AllocLocals ⟨T, us, pr⟩ (actW u d m₁.next) M3 ["h"] ((actW u d m₁.next).bind "h" M3.next)
        (M3.alloc 8 8 [] (.object true) .unit (regLikeIn fBody lvH)).1 [M3.next] :=
      .cons (lv := lvH) (n := 8) rfl rfl (room_alloc hw3 hcb3 (show 0 < 8 by decide) (show 8 + 8 ≤ Mem.addrBound by decide)) .nil
    have hwh := (VerifiedCC.Proof.CStep.alloc_pres (allocLocals_one hAh |> fun _ =>
      room_alloc (vol := []) (kind := .object true) (owner := .unit) (rl := regLikeIn fBody lvH) hw3 hcb3
        (show 0 < 8 by decide) (show 8 + 8 ≤ Mem.addrBound by decide)) hw3).1
    have hcH : CellAt (M3.alloc 8 8 [] (.object true) .unit (regLikeIn fBody lvH)).1 M3.next 8 8 :=
      cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    refine exec_block hAh ?_
    generalize hMh : (M3.alloc 8 8 [] (.object true) .unit (regLikeIn fBody lvH)).1 = Mh at hwh hcH
    have hcbh : ConsBelow Mh := hMh ▸ hcb3.alloc
    have hnh : Mh.next = M3.next + 1 := by rw [← hMh]; rfl
    have hw1 := minv_storeMem (v := 14695981039346656037) hcH hwh
    have hcb1 := hcbh.storeMem (b := M3.next) (n := 8) (v := 14695981039346656037)
    have hn1 : (storeMem Mh M3.next 8 14695981039346656037).next = M3.next + 1 := by rw [storeMem_fields.2.2.1, hnh]
    generalize hMh1 : storeMem Mh M3.next 8 14695981039346656037 = Mh1 at hw1 hcb1 hn1
    have hAi : AllocLocals ⟨T, us, pr⟩ ((actW u d m₁.next).bind "h" M3.next) Mh1 ["i"]
        (((actW u d m₁.next).bind "h" M3.next).bind "i" Mh1.next)
        (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 [Mh1.next] :=
      .cons (lv := lvI) (n := 4) rfl rfl (room_alloc hw1 hcb1 (show 0 < 4 by decide) (show 4 + 4 ≤ Mem.addrBound by decide)) .nil
    have hcI : CellAt (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 Mh1.next 4 4 :=
      cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    -- Through the two declarations, to the loop.
    refine exec_nullSeq (exec_init (b := M3.next) (lv := lvH) (n := 8) (s := false) (al := 8) (by simp [Act.bind]) rfl rfl rfl rfl rfl hcH
      (v := 14695981039346656037) rfl ?_)
    rw [hMh1]
    refine exec_nullSeq (exec_block hAi (exec_nullSeq (exec_init (b := Mh1.next) (lv := lvI) (n := 4) (s := true) (al := 4) (by simp [Act.bind]) rfl
      rfl rfl rfl rfl hcI (v := 0) rfl ?_)))
    -- The memory at the loop: `M0`, with `i` stored.
    have hne1 : M3.next ≠ Mh.next := by rw [hnh]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
    have hM0eq : (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 =
        storeMem (Mh.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 M3.next 8 14695981039346656037 := by
      rw [← hMh1, alloc_storeMem hne1]
    have hwM0 := (VerifiedCC.Proof.CStep.alloc_pres (room_alloc (vol := []) (kind := .object true) (owner := .unit)
      (rl := regLikeIn fBody lvI) hw1 hcb1 (show 0 < 4 by decide) (show 4 + 4 ≤ Mem.addrBound by decide)) hw1).1
    have hag : Agree m₁ (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 := by
      have h1 : Agree m₁ M3 := hM3 ▸ ((Agree.refl m₁).alloc.storeMem (Nat.le_refl _))
      have h2 : Agree m₁ Mh := hMh ▸ h1.alloc
      have h3 : Agree m₁ Mh1 := hMh1 ▸ h2.storeMem (by rw [hn3]; exact Nat.le_succ _)
      exact h3.alloc
    have hcH0 : CellAt (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 M3.next 8 8 :=
      cellAt_alloc_ne (by rw [hn1]; exact Nat.ne_of_lt (Nat.lt_succ_self _)) (hMh1 ▸ cellAt_storeMem hcH)
    have hidem : storeMem (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 M3.next 8 14695981039346656037
        = (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 := by
      rw [hM0eq, storeMem_storeMem]
    have hcW0 : cellVal (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 m₁.next 8 false 8 =
        some (w.toNat : Int) := by
      have h1 : m₁.next ≠ Mh1.next := by rw [hn1, hn3]; bomega
      have h2 : m₁.next ≠ M3.next := by rw [hn3]; bomega
      rw [cellVal_alloc_ne h1, ← hMh1, cellVal_storeMem_ne h2, ← hMh, cellVal_alloc_ne h2, ← hM3,
        cellVal_storeMem' hcW]
      have e1 : convInt T .ulong (w.toNat : Int) = ((UInt64.ofBitVec w).toNat : Int) := by
        rw [convInt_ulong]; have : w.toNat < 2 ^ 64 := w.isLt
        exact Int.emod_eq_of_lt (by omega) (by show (w.toNat : Int) < ((2 ^ 64 : Nat) : Int); omega)
      rw [e1, wrap_u64]; rfl
    have hn0 : (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1.next = m₁.next + 3 := by
      show Mh1.next + 1 = _; rw [hn1, hn3]
    have hiB : Mh1.next = m₁.next + 2 := by rw [hn1, hn3]
    have hhB : M3.next = m₁.next + 1 := hn3
    clear hM0eq hcbh hcb3 hcH hwh hcb1
    generalize hM0 : (Mh1.alloc 4 4 [] (.object true) .unit (regLikeIn fBody lvI)).1 = M0 at hcI hwM0 hag hcH0 hidem hcW0 hn0
    rw [hiB, hhB] at *
    clear hAh hAi hiB hhB hne1 hn1 hnh hMh hMh1 hM0
    generalize hP : m₁.next = P at *
    replace hcW0 : cellVal M0 P 8 false 8 = some ((UInt64.ofBitVec w).toNat : Int) := hcW0
    lffi_exec using loop "for"
      (inv := fun mm => ∃ j : Nat, j ≤ 8 ∧
        mm = storeMem (storeMem M0 (P + 1) 8 (hashAt (.ofBitVec w) j).toNat) (P + 2) 4 j)
      (variant := fun mm => 8 - (cellOf mm (P + 2) 4 true 4).toNat)
    · rintro mm ⟨j, hj, rfl⟩
      lffi_exec (names := [hlt, hge])
      all_goals simp only [ulong_size, ulong_align, ulong_signed, int_size, int_align, int_signed,
        freeAll_nil, canon_h, canon_i] at *
      all_goals try simp only [cellOf, valOf, cell_h hcH0, cell_i hcI, wrap_u64, wrap_i hj,
        pv_cond (cell_i hcI _ _), Option.getD_some] at *
      all_goals try simp only [Option.isSome_some]
      all_goals try have hj8 := lt_of_ite hlt
      all_goals try simp only [pv_byte hj8 (cell_w hcW0 _ _) (cell_iN hcI _ hj), pureVal_const, Option.getD_some,
        Option.isSome_some, cmpOf, incOf, ↓reduceIte, xor_val, wrap_u64, mul_val, hashAt_succ', inc_val hj8] at *
      -- The exit: `i` is 8, and the return is of `h`.
      · obtain rfl := eq_of_ite hge hj
        rw [pv_ret, cellVal_freeAll_ne (by simp), cell_h hcH0, wrap_u64, Option.getD_some, hashAt_eight]
        exact .done (.inl ⟨_, _, _, rfl, rfl, rfl,
          final_ok hw hcb hP hwM0 hag hn0 (cellAt_of_cellVal hcW0) hcH0 hcI _ _⟩)
      · rw [show convInt T .int (j : Int) = j from wrap_i hj, intArith_add_signed ⟨by simp; omega, by simp; omega⟩]
        rfl
      · exact ⟨j + 1, hj8, rfl⟩
      · rw [wrap_i hj8]; omega
      · rw [pv_ret, cellVal_freeAll_ne (by simp), cell_h hcH0]; rfl
    · refine ⟨0, by omega, ?_⟩
      rw [show ((hashAt (.ofBitVec w) 0).toNat : Int) = 14695981039346656037 from rfl, hidem]
      rfl
end LffiBridge.Examples.Fnv1a
