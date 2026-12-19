/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
The body of `lffi_siphash13` (`sip_body`): its parameters bound to the
three words, its five locals allocated (`PSM`, the memory as it is
built), then its sixteen statements, the five rounds through
`st_round`, return `siphash13 k0 k1 m`, in a memory that once the
return frees the eight objects is well formed, closed if the entry
memory was, and agrees with the entry memory (`SipPost`).
-/
import LffiBridge.Examples.SipHashRound
import LffiBridge.Bridge

namespace LffiBridge.Examples.SipHash
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

/-! ### The memory as it is built -/

/-- The entry memory `m₁` with the first `k` of the body's objects
allocated, at `P = m₁.next`, …, and the first `n` of them holding `V 0`,
…, `V (n - 1)`. -/
structure PSM (m₁ : Mem) (P k n : Nat) (V : Nat → UInt64) (M : Mem) : Prop where
  minv : MInv M
  agree : Agree m₁ M
  cb : ConsBelow M
  base : m₁.next = P
  next : M.next = P + k
  cell : ∀ i, i < k → CellAt M (P + i) 8 8
  val : ∀ i, i < n → cellVal M (P + i) 8 false 8 = some ((V i).toNat : Int)

section
variable {m₁ : Mem} {P k n : Nat} {V : Nat → UInt64} {M : Mem}

theorem PSM.start (hw : MInv m₁) (hcb : ConsBelow m₁) (V : Nat → UInt64) : PSM m₁ m₁.next 0 0 V m₁ :=
  ⟨hw, Agree.refl _, hcb, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem PSM.room (h : PSM m₁ P k n V M) {o : Owner} {rl : Bool} :
    ∃ pl, Mem.Consistent (M.alloc 8 8 [] (.object true) o rl).1 pl :=
  room_alloc h.minv h.cb (by decide) (by decide)

theorem PSM.alloc (h : PSM m₁ P k n V M) (hnk : n ≤ k) {o : Owner} {rl : Bool} :
    PSM m₁ P (k + 1) n V (M.alloc 8 8 [] (.object true) o rl).1 where
  minv := ((VerifiedCC.Proof.CStep.alloc_pres h.room) h.minv).1
  agree := h.agree.alloc
  cb := h.cb.alloc
  base := h.base
  next := by show M.next + 1 = _; rw [h.next]; rfl
  cell i hi := by
    by_cases hik : i = k
    · subst hik; rw [← h.next]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    · exact cellAt_alloc_ne (by rw [h.next]; bomega) (h.cell i (by omega))
  val i hi := by rw [cellVal_alloc_ne (by rw [h.next]; bomega)]; exact h.val i hi

theorem PSM.store (h : PSM m₁ P k n V M) (hnk : n < k) (x : UInt64) :
    PSM m₁ P k (n + 1) (upd V n x) (storeMem M (P + n) 8 (x.toNat : Int)) where
  minv := minv_storeMem (h.cell n hnk) h.minv
  agree := h.agree.storeMem (by rw [h.base]; exact Nat.le_add_right _ _)
  cb := h.cb.storeMem
  base := h.base
  next := by rw [storeMem_fields.2.2.1]; exact h.next
  cell j hj := by
    by_cases hji : j = n
    · subst hji; exact cellAt_storeMem (h.cell j hj)
    · exact cellAt_storeMem_ne (by bomega) (h.cell j hj)
  val j hj := by
    by_cases hji : j = n
    · subst hji; rw [cellVal_storeMem' (h.cell j hnk), wrap_u64]; simp [upd]
    · rw [cellVal_storeMem_ne (by bomega), h.val j (by omega)]; simp [upd, hji]

theorem PSM.toSM (h : PSM m₁ P 8 n V M) : SM m₁ P n V M where
  minv := h.minv
  agree := h.agree
  base := h.base
  dead b hb := by simp [Mem.aliveB, h.minv.bounded b (by rw [h.next]; exact hb)]
  cell := h.cell
  val := h.val

end

/-! ### Binding the parameters, allocating the locals -/

section
variable {us : List Ast.Program} {pr : Nat → VerifiedCC.C.Profile} {m₁ : Mem} {P k : Nat} {V : Nat → UInt64}
  {M : Mem}

/-- A `uint64_t` argument `w` arrives as the integer `w.toNat`. -/
theorem ofAbi_u64 {cs es m a m' v} (h : OfAbi T cs es m (.int .ulong) a m' v) :
    ∃ w : BitVec 64, a = .mk 64 w ∧ m = m' ∧ v = .int (w.toNat : Int) := by
  cases h with
  | int _ _ hsz => cases hsz; exact ⟨_, rfl, rfl, rfl⟩

/-- **Binding a `uint64_t` parameter** to `X`: it is the `k`-th object. -/
theorem bind_u64 {lv : LocalVar} (hlt : lv.type = u64) (hla : lv.align = 8) {a : Act} {ps : List Param}
    {vs : List Val} {a' : Act} {m' : Mem} {bs : List BlockId} (X : UInt64) (h : PSM m₁ P k k V M)
    (hb : BindParams ⟨T, us, pr⟩ a M ({ var := lv, incoming := u64, fenvAccess := false } :: ps)
      (.int (X.toNat : Int) :: vs) a' m' bs) :
    ∃ bs', bs = (P + k) :: bs' ∧ ∃ M', PSM m₁ P (k + 1) (k + 1) (upd V k X) M' ∧
      BindParams ⟨T, us, pr⟩ (a.bind lv.name (P + k)) M' ps vs a' m' bs' := by
  obtain ⟨name, src, ty, al, ea, loc, ar, nr⟩ := lv
  simp only at hlt hla
  subst hlt hla
  cases hb
  case consFlt => exact absurd ‹u64.ty.nonAtomic = CType.float _› (fun h => by cases h)
  case cons hsz hacc hroom hs hrest =>
    cases hsz
    cases hacc
    have hcX : CellAt (M.alloc 8 8 [] (.object true)).1 M.next 8 8 :=
      cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    have hs' : (M.alloc 8 8 [] (.object true)).1.Initialise (.int 8 false) 8 (.blk M.next 0)
        (.int (convInt T .ulong (X.toNat : Int))) M.next 0 _ := hs
    obtain rfl := initialise_cell_inv hcX hs'
    refine ⟨_, by show M.next :: _ = _; rw [h.next],
      storeMem (M.alloc 8 8 [] (.object true)).1 M.next 8 (convInt T .ulong (X.toNat : Int)), ?_, ?_⟩
    · rw [convInt_u64, h.next]
      exact (h.alloc (Nat.le_refl _)).store (Nat.lt_succ_self _) X
    · have e : a.bind name (P + k) = a.bind name M.next := by rw [h.next]
      show BindParams _ (a.bind name (P + k)) _ ps vs a' m' _
      rw [e]; exact hrest

/-- **Allocating a `uint64_t` local**: it is the `k`-th object. -/
theorem alloc_u64 {n : Nat} (hnk : n ≤ k) {a : Act} {x : String} {lv : LocalVar} (hlv : a.localVar x = some lv)
    (hlt : lv.type = u64) (hla : lv.align = 8) (h : PSM m₁ P k n V M) :
    ∃ M', PSM m₁ P (k + 1) n V M' ∧ ∀ xs a'' m'' bs, AllocLocals ⟨T, us, pr⟩ (a.bind x (P + k)) M' xs a'' m'' bs →
      AllocLocals ⟨T, us, pr⟩ a M (x :: xs) a'' m'' ((P + k) :: bs) := by
  obtain ⟨name, src, ty, al, ea, loc, ar, nr⟩ := lv
  simp only at hlt hla
  subst hlt hla
  refine ⟨_, h.alloc hnk (o := .unit) (rl := regLikeIn a.body ⟨name, src, u64, 8, ea, loc, ar, nr⟩), fun xs a'' m'' bs hal => ?_⟩
  have e : P + k = M.next := h.next.symm
  rw [e] at hal ⊢
  exact .cons hlv rfl h.room hal

end

/-! ### The return -/

/-- The memory once the return frees the eight objects `bs`. -/
theorem SM.final {m₁ : Mem} {P n : Nat} {V : Nat → UInt64} {M : Mem} (h : SM m₁ P n V M) (hw : MInv m₁)
    (hcb : ConsBelow m₁) {bs : List Nat} (hnd : bs.Nodup) (hbs : ∀ b ∈ bs, P ≤ b ∧ b < P + 8)
    (hbs' : ∀ i, i < 8 → P + i ∈ bs) :
    MInv (M.freeAll bs) ∧ (m₁.EnvClosed → (M.freeAll bs).EnvClosed) ∧ ConsBelow (M.freeAll bs) ∧
      Agree m₁ (M.freeAll bs) := by
  have hld : VerifiedCC.Proof.CStep.LiveDistinct M bs := by
    refine ⟨hnd, fun b hb => ?_⟩
    obtain ⟨h1, h2⟩ := hbs b hb
    obtain ⟨blk, hb', hok⟩ := h.cell (b - P) (by bomega)
    rw [show P + (b - P) = b by bomega] at hb'
    exact ⟨blk, hb', hok.2.1⟩
  have hag : Agree m₁ (M.freeAll bs) := h.agree.freeAll fun b hb => by rw [h.base]; exact (hbs b hb).1
  refine ⟨(VerifiedCC.Proof.CStep.freeAll_pres _ h.minv hld).1, fun hc => envClosed_of_agree hag hw hc ?_,
    hcb.agree hag, hag⟩
  intro b hb
  by_cases hin : b ∈ bs
  · exact LffiBridge.freeAll_aliveB_mem M bs hin
  · simp only [Mem.aliveB, LffiBridge.freeAll_blocks_not_mem M bs hin]
    have hPb : P ≤ b := h.base ▸ hb
    have h8 : P + 8 ≤ b := by
      refine Nat.le_of_not_lt fun hlt => hin ?_
      have := hbs' (b - P) (by omega)
      rwa [show P + (b - P) = b by omega] at this
    have := h.dead b h8
    simpa [Mem.aliveB] using this

theorem SM.final8 {m₁ : Mem} {P n : Nat} {V : Nat → UInt64} {M : Mem} (h : SM m₁ P n V M) (hw : MInv m₁)
    (hcb : ConsBelow m₁) :
    MInv (M.freeAll [P + 3, P + 4, P + 5, P + 6, P + 7, P + 0, P + 1, P + 2]) ∧
      (m₁.EnvClosed → (M.freeAll [P + 3, P + 4, P + 5, P + 6, P + 7, P + 0, P + 1, P + 2]).EnvClosed) ∧
      ConsBelow (M.freeAll [P + 3, P + 4, P + 5, P + 6, P + 7, P + 0, P + 1, P + 2]) ∧
      Agree m₁ (M.freeAll [P + 3, P + 4, P + 5, P + 6, P + 7, P + 0, P + 1, P + 2]) := by
  refine h.final (bs := ([P + 3, P + 4, P + 5, P + 6, P + 7, P + 0, P + 1, P + 2] : List Nat)) hw hcb ?_ ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      Nat.add_left_cancel_iff]
    decide
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### The body -/

/-- The activation with the parameters bound. -/
abbrev actP (d : FunctionDecl) (P : Nat) : Act :=
  (((Act.start 0 d fBody).bind "k0" (P + 0)).bind "k1" (P + 1)).bind "m" (P + 2)

/-- **What the body reaches**: a return of `x` to `stk`, in an activation
of the same function, in a memory that, once the return frees its
scopes, is well formed, closed if the entry memory `m` was, records
constraints about allocated blocks only (`ConsBelow`), and agrees with
`m` (`Agree`). -/
def SipPost (m : Mem) (a : Act) (stk : List Frame) (x : Int) (st : VerifiedCC.C.State) : Prop :=
  ∃ (k : Cont) (a₁ : Act) (M : Mem), st = .ret (.int x) k a₁ stk M ∧ a₁.fn = a.fn ∧ a₁.unit = a.unit ∧
    MInv (M.freeAll k.scopes) ∧ (m.EnvClosed → (M.freeAll k.scopes).EnvClosed) ∧ ConsBelow (M.freeAll k.scopes) ∧
    Agree m (M.freeAll k.scopes)

theorem sip_body (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec)
    (d : FunctionDecl) (stk : List Frame) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp)
    (m₁ m₂ : Mem) (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId) {dR' : FunctionDecl} {bf : BlockId}
    (hR : RotlAt ⟨T, us, pr⟩ m₁ dR' bf) (hw : MInv m₁) (hcb : ConsBelow m₁)
    (hd : OfAbiList T (Linked.comps ⟨T, us, pr⟩ 0) (Linked.enums ⟨T, us, pr⟩ 0) m₁
      (fBody.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs)
    (hb : BindParams ⟨T, us, pr⟩ (Act.start 0 d fBody) m₂ fBody.params.toList vs a' m₃ bs) :
    ∃ w₀ w₁ w₂ : BitVec 64, args = [.mk 64 w₀, .mk 64 w₁, .mk 64 w₂] ∧
      Exec ⟨T, us, pr⟩ E (log ++ [.callIn fa args ops])
        (SipPost m₁ a' (recordEv stk (.callIn fa args ops))
          (siphash13 (.ofBitVec w₀) (.ofBitVec w₁) (.ofBitVec w₂)).toNat)
        (.stmt fBody.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops)) m₃) := by
  change OfAbiList _ _ _ m₁ [.int .ulong, .int .ulong, .int .ulong] args m₂ vs at hd
  obtain _ | ⟨h1, hd⟩ := hd
  obtain ⟨w₀, rfl, rfl, rfl⟩ := ofAbi_u64 h1
  obtain _ | ⟨h1, hd⟩ := hd
  obtain ⟨w₁, rfl, rfl, rfl⟩ := ofAbi_u64 h1
  obtain _ | ⟨h1, hd⟩ := hd
  obtain ⟨w₂, rfl, rfl, rfl⟩ := ofAbi_u64 h1
  cases hd
  refine ⟨w₀, w₁, w₂, rfl, ?_⟩
  generalize log ++ _ = lg
  generalize recordEv stk _ = S
  -- The parameters.
  change BindParams _ _ m₁ [{ var := lvK0, incoming := u64, fenvAccess := false },
    { var := lvK1, incoming := u64, fenvAccess := false }, { var := lvM, incoming := u64, fenvAccess := false }]
    [.int ((UInt64.ofBitVec w₀).toNat : Int), .int ((UInt64.ofBitVec w₁).toNat : Int),
      .int ((UInt64.ofBitVec w₂).toNat : Int)] a' m₃ bs at hb
  obtain ⟨bs, rfl, M, hM, hb⟩ := bind_u64 rfl rfl (.ofBitVec w₀) (PSM.start hw hcb (fun _ => 0)) hb
  obtain ⟨bs, rfl, M, hM, hb⟩ := bind_u64 rfl rfl (.ofBitVec w₁) hM hb
  obtain ⟨bs, rfl, M, hM, hb⟩ := bind_u64 rfl rfl (.ofBitVec w₂) hM hb
  cases hb
  generalize hP : m₁.next = P at hM ⊢
  -- The locals.
  obtain ⟨M, hM, hA₃⟩ := alloc_u64 (us := us) (pr := pr) (x := "v0") (a := actP d P) (by omega) rfl rfl rfl hM
  obtain ⟨M, hM, hA₄⟩ := alloc_u64 (us := us) (pr := pr) (x := "v1") (a := (actP d P).bind "v0" (P + 3)) (by omega) rfl rfl rfl hM
  obtain ⟨M, hM, hA₅⟩ := alloc_u64 (us := us) (pr := pr) (x := "v2")
    (a := ((actP d P).bind "v0" (P + 3)).bind "v1" (P + 4)) (by omega) rfl rfl rfl hM
  obtain ⟨M, hM, hA₆⟩ := alloc_u64 (us := us) (pr := pr) (x := "v3")
    (a := (((actP d P).bind "v0" (P + 3)).bind "v1" (P + 4)).bind "v2" (P + 5)) (by omega) rfl rfl rfl hM
  obtain ⟨M, hM, hA₇⟩ := alloc_u64 (us := us) (pr := pr) (x := "b")
    (a := ((((actP d P).bind "v0" (P + 3)).bind "v1" (P + 4)).bind "v2" (P + 5)).bind "v3" (P + 6)) (by omega) rfl rfl rfl hM
  refine exec_block (hA₃ _ _ _ _ (hA₄ _ _ _ _ (hA₅ _ _ _ _ (hA₆ _ _ _ _ (hA₇ _ _ _ _ .nil))))) ?_
  have hS := hM.toSM
  clear hA₃ hA₄ hA₅ hA₆ hA₇ hM
  rw [List.toList_toArray]
  simp only [stmts]
  generalize hA : ((((((actP d P).bind "v0" (P + 3)).bind "v1" (P + 4)).bind "v2" (P + 5)).bind "v3" (P + 6)).bind
    "b" (P + 7)) = A
  have ha : A.body = fBody := by rw [← hA]; rfl
  have hu : A.unit = 0 := by rw [← hA]; rfl
  have hk0 : A.locals "k0" = some (P + 0) := by rw [← hA]; simp [Act.bind]
  have hk1 : A.locals "k1" = some (P + 1) := by rw [← hA]; simp [Act.bind]
  have hm : A.locals "m" = some (P + 2) := by rw [← hA]; simp [Act.bind]
  have h0 : A.locals "v0" = some (P + 3) := by rw [← hA]; simp [Act.bind]
  have h1 : A.locals "v1" = some (P + 4) := by rw [← hA]; simp [Act.bind]
  have h2 : A.locals "v2" = some (P + 5) := by rw [← hA]; simp [Act.bind]
  have h3 : A.locals "v3" = some (P + 6) := by rw [← hA]; simp [Act.bind]
  have h7 : A.locals "b" = some (P + 7) := by rw [← hA]; simp [Act.bind]
  have hl : ∀ x, A.localVar x = (Act.start 0 d fBody).localVar x := by intro x; rw [← hA]; rfl
  -- The declarations.
  refine exec_nullSeq (st_initXor (C := 0x736f6d6570736575) rfl hS (by omega) ha h0 (hl _) rfl hk0 (by omega)
    fun M hS => ?_)
  refine exec_nullSeq (st_initXor (C := 0x646f72616e646f6d) rfl hS (by omega) ha h1 (hl _) rfl hk1 (by omega)
    fun M hS => ?_)
  refine exec_nullSeq (st_initXor (C := 0x6c7967656e657261) rfl hS (by omega) ha h2 (hl _) rfl hk0 (by omega)
    fun M hS => ?_)
  refine exec_nullSeq (st_initXor (C := 0x7465646279746573) rfl hS (by omega) ha h3 (hl _) rfl hk1 (by omega)
    fun M hS => ?_)
  refine exec_nullSeq (st_initB hS (by omega) h7 (hl _) rfl fun M hS => ?_)
  -- The compressions and the finalisation.
  refine exec_nullSeq (st_cmpV (.inr rfl) hS ha h3 (by omega) hm (by omega) fun M hS => ?_)
  refine exec_nullSeq (st_round (rpos 0) hR hcb hS ha hu h0 h1 h2 h3 fun M hS => ?_)
  refine exec_nullSeq (st_cmpV (.inr rfl) hS ha h0 (by omega) hm (by omega) fun M hS => ?_)
  refine exec_nullSeq (st_cmpV (.inr rfl) hS ha h3 (by omega) h7 (by omega) fun M hS => ?_)
  refine exec_nullSeq (st_round (rpos 1) hR hcb hS ha hu h0 h1 h2 h3 fun M hS => ?_)
  refine exec_nullSeq (st_cmpV (.inr rfl) hS ha h0 (by omega) h7 (by omega) fun M hS => ?_)
  refine exec_nullSeq (st_cmpFF hS ha h2 (by omega) fun M hS => ?_)
  refine exec_nullSeq (st_round (rpos 2) hR hcb hS ha hu h0 h1 h2 h3 fun M hS => ?_)
  refine exec_nullSeq (st_round (rpos 3) hR hcb hS ha hu h0 h1 h2 h3 fun M hS => ?_)
  refine exec_nullSeq (st_round (rpos 4) hR hcb hS ha hu h0 h1 h2 h3 fun M hS => ?_)
  -- The return.
  refine exec_nullSeq (exec_ret (x := ((siphash13 (.ofBitVec w₀) (.ofBitVec w₁) (.ofBitVec w₂)).toNat : Int))
    ((pv_retE ha h0 h1 h2 h3 (hS.val 3 (by omega)) (hS.val 4 (by omega)) (hS.val 5 (by omega))
      (hS.val 6 (by omega)) _ _ _ _ _ _ _ _ _ _ _).trans ?_) (.done ?_))
  · rfl
  · refine ⟨_, _, _, rfl, by rw [← hA]; rfl, by rw [← hA]; rfl, ?_⟩
    exact hS.final8 hw hcb

end LffiBridge.Examples.SipHash
