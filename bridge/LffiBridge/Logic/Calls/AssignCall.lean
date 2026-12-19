/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Logic.Calls.Call2

/-!
# Assignment of a call's result to an integer variable

`x = f(e₁, e₂)`, for a non-volatile integer variable `x` whose object is
a cell (`AsgL`), a function designator `f` and pure arguments: the
assignment's forms as it is evaluated (`AC`), and every execution of it
(`exec_assignCall`, from `exec_calls`): the operands are evaluated, in
any order, up to the call ready to be made; the call (a premise, given
by the callee's specification) returns the integer `v` into the
assignment in some memory `M` meeting `Mr`; the store of `v` is made,
directly or deferred (`Red.defer`, then `Red.pendFire`).

`VerifiedCCLogic/Assign.lean` (`Asg`, `AS`, `exec_assign`) is the pure
right operand's version; the lemmas here are its, for a right operand
that is a call, then a value.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The left operand of the assignment: an integer variable whose object
is the cell `b`, read with chunk `.int n s` and alignment `al`. -/
structure AsgL (X : Ctx) (m : Mem) (lhs : Ast.Expr) (b n : Nat) (s : Bool) (al : Nat) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ intTy t = true ∧ declVol X r = false ∧
    accessOf X.L.target t = some (.int n s, al)
  cell : CellAt m b n al

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

theorem AsgL.mem {m' : Mem} (h : AsgL X m lhs b n s al) (hc : CellAt m' b n al) : AsgL X m' lhs b n s al :=
  ⟨h.var, hc⟩

/-- The left operand's forms do not depend on the memory. -/
theorem AsgL.pe_mem (h : AsgL X m lhs b n s al) {m₁ m₂ : Mem} {kl : RExpr} (hl : PE X m₁ lhs kl) : PE X m₂ lhs kl := by
  obtain ⟨r, t, l, rfl, hb, -⟩ := h.var
  rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
  · exact .src (.inr ⟨r, t, l, rfl, by simp [hb]⟩)
  · exact .loc hb'

theorem AsgL.red_val (h : AsgL X m lhs b n s al) {ty : QualType} {kl : RExpr} (hl : PE X m lhs kl)
    {fp : Footprint} (hf : Reads fp) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, .val (.int v) fp]) m (.val v' fp') m') :
    v' = .int v ∧ m' = storeMem m b n v ∧ fp'.getLast? = some (asgTouch lhs b n s) ∧ Reads fp'.dropLast := by
  have hcell := h.cell
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  cases hred
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (simp [Ast.Expr.ty, htk] at *; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (Expr.mk _ t _ _).ty = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨b'', hb'', hkl⟩ := hl.var_done (by simp [RExpr.done])
  rw [hb] at hb''; cases hb''; cases hkl
  obtain ⟨rfl, rfl, rfl⟩ := store_cell_inv hcell hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgTouch, Chunk.size]
  · simpa using hf

theorem AsgL.red_node (h : AsgL X m lhs b n s al) {ty : QualType} {kl : RExpr} (hl : PE X m lhs kl)
    {fp : Footprint} (hf : Reads fp) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, .val (.int v) fp]) m r' m') :
    (∃ fp, r' = .val (.int v) fp ∧ m' = storeMem m b n v) ∨
      (∃ fp, r' = .pend (asgPend b n v) (.val (.int v) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hf hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_val hl hf hin
      rw [hl'] at hlast
      cases hlast
      refine .inr ⟨fp₀, ?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := h.cell
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n v).map VerifiedCC.Spike.AByte.int).length = n := by simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n v).map VerifiedCC.Spike.AByte.int)
        rw [hlen] at this
        simp [asgPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := h.cell
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | @pendLift _ _ _ i _ _ _ _ hk =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; cases hl
      | 1, hk => simp at hk
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

theorem AsgL.red_exists (h : AsgL X m lhs b n s al) {ty : QualType} {kl : RExpr} (hl : PE X m lhs kl)
    {fp : Footprint} (hf : Reads fp) (hdl : kl.done.isSome) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, .val (.int v) fp]) m r' m' := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  exact ⟨_, _, .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (noConflict_reads (by simp [reads_nil, hf])) (store_cell h.cell v) (not_writeClash_reads (by simpa using hf) _)⟩

theorem AsgL.not_redUB (h : AsgL X m lhs b n s al) {ty : QualType} {kl : RExpr} (hl : PE X m lhs kl)
    {fp : Footprint} (hf : Reads fp) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, .val (.int v) fp]) m := by
  have hcell := h.cell
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn ((h.mem (cellAt_revealMore hrm hcell)).red_exists (h.pe_mem hl) hf (hs.1 _ (by simp)))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok⟩ := hcell
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2 hvt
  | volCplxStore hvol => simp [Ast.Expr.ty, htv] at hvol
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk] at htc
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

/-- The assignment node, its right operand a value. -/
theorem AsgL.inert_node (h : AsgL ⟨L, a⟩ m lhs b n s al) {ty : QualType} {kl : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) {fp : Footprint} (hf : Reads fp) :
    Inert L a m (.op (.assign lhs rhs) ty [kl, .val (.int v) fp]) := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [Ast.Expr.ty, htv] at hvol
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRedex, Ast.Expr.ty, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, Ast.Expr.ty, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hf
    slice := fun hs => h.red_exists hl hf (hs.1 _ (by simp)) }

theorem AsgL.red_pend (h : AsgL ⟨L, a⟩ m lhs b n s al) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgPend b n v) (.val (.int v) fp)) m r' m') :
    r' = .val (.int v) fp ∧ m' = storeMem m b n v := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := h.cell
    simp only [asgPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', asgPend]⟩

theorem AsgL.inert_pend (h : AsgL ⟨L, a⟩ m lhs b n s al) {fp : Footprint} :
    Inert L a m (.pend (asgPend b n v) (.val (.int v) fp)) := by
  have hfire : ∀ m₁, CellAt m₁ b n al → ∃ r' m', Red ⟨L, a⟩ (.pend (asgPend b n v) (.val (.int v) fp)) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [asgPend] using hb) hok.2.1⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (cellAt_revealMore hrm h.cell))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.cell }

end


/-! ### The node with the call not yet returned -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat}

theorem red_assign_open_val {X : Ctx} {m m' : Mem} {ty : QualType} {kl kr : RExpr} {v : Val} {fp : Footprint}
    (hd : kr.done = none) (h : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v fp) m') : False := by
  cases h <;> first
    | (simp [RExpr.done] at hd; done)
    | (simp_all [compoundLhs, storeLhs]; done)

/-- The assignment node has no step while its right operand is not done
(and not a pending store). -/
theorem red_assign_open {X : Ctx} {m m' : Mem} {ty : QualType} {kl kr x : RExpr} (hd : kr.done = none)
    (hp : ∀ st e, kr ≠ .pend st e) (hl : ∀ st e, kl ≠ .pend st e)
    (h : Red X (.op (.assign lhs rhs) ty [kl, kr]) m x m') : False := by
  cases h <;> first
    | (simp [RExpr.done] at hd; done)
    | (simp_all [compoundLhs, storeLhs]; done)
    | skip
  case defer => exact red_assign_open_val hd ‹_›
  case pendLift i _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; exact hl _ _ hi
    | 1, hi => simp at hi; exact hp _ _ hi

/-- The assignment node, its right operand not done. -/
theorem inert_assign_open (h : AsgL ⟨L, a⟩ m lhs b n s al) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hd : kr.done = none) (hp : ∀ st e, kr ≠ .pend st e) :
    Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  have hns : ¬ RedInSlice L.target (.op (.assign (.mk (.var r) t .lvalue l) rhs) ty [kl, kr]) := by
    intro hs; have := hs.1 kr (by simp); simp [hd] at this
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [Ast.Expr.ty, htv] at hvol
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp_all [VolRedex, RExpr.done]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, Ast.Expr.ty, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed _ hs _ => exact hns hs
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc =>
        rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp_all [accessed, RExpr.done]
      | volCplxStore hvol => simp [Ast.Expr.ty, htv] at hvol
      | nullptrAccess hn =>
        rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp_all [NullptrRedex, RExpr.done]
      | bitField _ hbf => cases hbf; cases hl
      | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
      | volAgg hacc =>
        rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp_all [accessed, RExpr.done]
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => (hns hs).elim }


end

/-! ### The forms of `x = f(e₁, e₂)` -/

section
variable (X : Ctx) (m : Mem) (Mr : Mem → Prop) (lhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
  (rf : VarRef) (tf : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e₁ e₂ : Ast.Expr) (fty : FunType)
  (gen : Bool) (cty : QualType) (ccat : ValueCat) (cl : SrcPos) (bf : BlockId) (b n : Nat) (v : Int)

/-- **The forms of `lhs = f(e₁, e₂)`**: in `m` before the call (the
source, and the node with its operands partly evaluated); after the call
returned `v` in a memory `M` meeting `Mr` (the node over the value, the
deferred store over it, and the value, the store made). -/
inductive AC : Mem → RExpr → Prop
  | src : AC m (.src (.mk (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty cat loc))
  | node {kl kr} : PE X m lhs kl → Call2 X m rf tf lv pT lf e₁ e₂ fty gen cty ccat cl bf kr →
      AC m (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty [kl, kr])
  | ret {M kl fp} : Mr M → PE X M lhs kl → Reads fp →
      AC M (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty [kl, .val (.int v) fp])
  | pend {M fp} : Mr M → AC M (.pend (asgPend b n v) (.val (.int v) fp))
  | done {M fp} : Mr M → AC (storeMem M b n v) (.val (.int v) fp)
end

/-- The work left in `lhs = rhs` when `rhs` contains a call. -/
def acμ (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => esz lhs + esz rhs + 3
  | .op _ _ [kl, kr] => μ kl + μ kr + 2
  | .pend _ _ => 1
  | _ => 0

section
variable {L : Linked} {a : Act} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont} {stk : List Frame}
  {m : Mem} {Mr : Mem → Prop} {lhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {rf : VarRef} {tf : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e₁ e₂ : Ast.Expr} {fty : FunType}
  {gen : Bool} {cty : QualType} {ccat : ValueCat} {cl : SrcPos} {bf : BlockId} {b n : Nat} {s : Bool} {al : Nat}
  {v x y : Int}

/-- **`lhs = f(e₁, e₂)` evaluates to the value the call returns, and
stores it.** Every execution from the source: the operands are evaluated
in `m` (in any order) up to the call ready to be made (`ready2`, the
arguments' values `x` and `y`); every call step from there is silent and
reaches the node over the call's value `v` in some memory `M` meeting
`Mr` (`hcall`, from the callee's specification), where the cell is still
one; and the store of `v` is made in `M`. -/
theorem exec_assignCall (hc : NotAsm c) (hA : AsgL ⟨L, a⟩ m lhs b n s al) (hAr : ∀ M, Mr M → CellAt M b n al)
    (hbf : refBlock ⟨L, a⟩ rf = some bf) (hx : pureVal ⟨L, a⟩ m e₁ = some x) (hy : pureVal ⟨L, a⟩ m e₂ = some y)
    (hcall : ∀ kl fpa fpb, PE ⟨L, a⟩ m lhs kl → Reads fpa → Reads fpb →
      (∃ l st, CallStep L E log (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
        [kl, ready2 rf tf lv pT lf e₁ e₂ fty gen cty bf x y fpa fpb]) c k a stk m l st) ∧
      ∀ l st, CallStep L E log (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
        [kl, ready2 rf tf lv pT lf e₁ e₂ fty gen cty bf x y fpa fpb]) c k a stk m l st →
        l = none ∧ Exec L E log (fun s' => ∃ M fp, s' = .expr (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen
          cty ccat cl)) ty [kl, .val (.int v) fp]) c k a stk M ∧ Mr M ∧ Reads fp) st) :
    Exec L E log (fun st => ∃ M fp, Mr M ∧ st = .expr (.val (.int v) fp) c k a stk (storeMem M b n v))
      (.expr (.src (.mk (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty cat loc)) c k a stk m) := by
  have hg₁ : (pureVal ⟨L, a⟩ m e₁).isSome := by simp [hx]
  have hg₂ : (pureVal ⟨L, a⟩ m e₂).isSome := by simp [hy]
  have hpe : ∀ {M : Mem} {kl : RExpr}, PE ⟨L, a⟩ M lhs kl → ∀ st e, kl ≠ .pend st e := by
    intro M kl hl st e he; subst he; exact PE.not_pend hl
  refine exec_calls (AC ⟨L, a⟩ m Mr lhs ty cat loc rf tf lv pT lf e₁ e₂ fty gen cty ccat cl bf b n v)
    (acμ lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) hc ?_ ?_ ?_ ?_ ?_ m _ .src
  -- A done form is the value, the store made.
  · intro M r hP hd
    cases hP with
    | done hM => exact .done ⟨_, _, hM, rfl⟩
    | _ => simp [RExpr.done] at hd
  -- The shapes.
  · intro M r hP hd
    cases hP with
    | src =>
      refine ⟨(Redexes.src (by intros; simp)).plug, (Redexes.src (by intros; simp)).plugRet, not_exprConflict_src, ?_⟩
      intro _ _ _ _ _ _ _ _ hp; cases (plug_src hp).1
    | node hl hkr =>
      have hR : Redexes L a m _ := Redexes.op (.inl (inert_assign_open (rhs := call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)
        (ty := ty) hA hl hkr.done hkr.not_pend)) (fun k hk => by
          simp at hk; rcases hk with rfl | rfl
          · exact .pe hl
          · exact hkr.redexes)
      refine ⟨hR.plug, hR.plugRet, not_exprConflict_of_reads (by
        simpa [RExpr.touched, touchedList] using reads_append hl.reads hkr.reads), ?_⟩
      intro _ _ _ _ _ _ _ _ hp hdk _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · cases he
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; cases he₀
      · obtain ⟨-, fpa, fpb, ha, hb, rfl⟩ := hkr.call_pos hx hy hp' hdk
        exact (hcall _ _ _ hl ha hb).1
    | ret hM hl hf =>
      have hR : Redexes L a M _ := Redexes.op (.inl ((hA.mem (hAr _ hM)).inert_node
        (rhs := call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl) (ty := ty) (v := v) (hA.pe_mem hl) hf)) (fun k hk => by
          simp at hk; rcases hk with rfl | rfl
          · exact .pe hl
          · exact .val)
      refine ⟨hR.plug, hR.plugRet, not_exprConflict_of_reads (by
        simpa [RExpr.touched, touchedList] using reads_append hl.reads hf), ?_⟩
      intro _ _ _ _ _ _ _ _ hp _ _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · cases he
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; cases he₀
      · cases (plug_val hp').1
    | pend hM =>
      have hA' := hA.mem (hAr _ hM)
      refine ⟨fun r₀ x r' hp => ?_, fun r₀ x r' hp => ?_, not_exprConflict_pend, ?_⟩
      · cases hp with
        | here => exact .inl hA'.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
      · cases hp with
        | here => exact .inl hA'.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
      · intro _ _ _ _ _ _ _ _ hp
        cases hp with
        | pend hp' => cases (plug_val hp').1
    | done => simp [RExpr.done] at hd
  -- A step exists.
  · intro M r hP hd
    cases hP with
    | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
    | @node kl kr hl hkr =>
      have hnc : ¬ ExprConflict (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty [kl, kr]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hkr.reads)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        rcases hkr.progress hx hy with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨fpa, fpb, ha, hb, rfl⟩
        · exact step_of_red hnc hb (.kid (i := 1) rfl hp) hr
        · obtain ⟨⟨l, st, hcs⟩, h2⟩ := hcall _ _ _ hl ha hb
          obtain ⟨rfl, -⟩ := h2 _ _ hcs
          refine ⟨st, .call hnc hcs ?_⟩
          simp only [RExpr.rmwOpen, heldRead, rmwOpenList, hl.rmwOpen, Bool.or_false]
    | @ret M kl fp hM hl hf =>
      have hA' := hA.mem (hAr _ hM)
      have hl' := hA.pe_mem (m₂ := M) hl
      have hnc : ¬ ExprConflict (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
          [kl, .val (.int v) fp]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hf)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl' hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        obtain ⟨r', m', hred⟩ := hA'.red_exists (rhs := call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl) (ty := ty)
          (v := v) hl' hf (by simp [hdl])
        exact step_of_red hnc rfl .here hred
    | pend hM =>
      obtain ⟨blk, hb, hok⟩ := hAr _ hM
      exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hok.2.1)
    | done => simp [RExpr.done] at hd
  -- Ordinary steps keep the forms.
  · intro M r hP hd r₀ x r' m' hp hi hred
    cases hP with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        obtain ⟨rr, tt, ll, rfl, hb, -⟩ := hA.var
        refine ⟨.node (.src (.inr ⟨rr, tt, ll, rfl, by simp [hb]⟩)) .src, ?_⟩
        simp [acμ, μ]
      | vmUnfold hk => simp [vmKids] at hk
    | node hl hkr =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨_, hp', rfl⟩
      · exact (red_assign_open hkr.done hkr.not_pend (hpe hl) hred).elim
      · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
        exact ⟨.node hl' hkr, by simp only [acμ]; omega⟩
      · obtain ⟨rfl, hkr', hlt⟩ := hkr.step hbf hg₁ hg₂ hp' hi hred
        exact ⟨.node hl hkr', by simp only [acμ]; omega⟩
    | ret hM hl hf =>
      have hA' := hA.mem (hAr _ hM)
      have hl' := hA.pe_mem (m₂ := M) hl
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨_, hp', rfl⟩
      · rcases hA'.red_node hl' hf hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done hM, by simp [acμ]⟩
        · exact ⟨.pend hM, by simp [acμ]⟩
      · obtain ⟨rfl, hl'', hlt⟩ := pe_plug_red hl' hp' hred
        exact ⟨.ret hM hl'' hf, by simp only [acμ]; omega⟩
      · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | pend hM =>
      have hA' := hA.mem (hAr _ hM)
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := hA'.red_pend hred
        exact ⟨.done hM, by simp [acμ]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  -- Calls.
  · intro M r hP hd l st hcs
    obtain ⟨fn, args, fty', gen', ty', kids, x', e', hp, hdk, -⟩ := callStep_plug hcs
    cases hP with
    | src => cases (plug_src hp).1
    | @node kl kr hl hkr =>
      rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · cases he
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; cases he₀
      · obtain ⟨-, fpa, fpb, ha, hb, rfl⟩ := hkr.call_pos hx hy hp' hdk
        obtain ⟨hl0, hE⟩ := (hcall _ _ _ hl ha hb).2 _ _ hcs
        refine ⟨hl0, hE.mono ?_⟩
        rintro s' ⟨M', fp, rfl, hM', hf⟩
        exact .inr ⟨M', _, rfl, .ret hM' (hA.pe_mem hl) hf, by simp [acμ, μ, μl]⟩
    | ret hM hl hf =>
      rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · cases he
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; cases he₀
      · cases (plug_val hp').1
    | pend hM =>
      cases hp with
      | pend hp' => cases (plug_val hp').1
    | done => cases (plug_val hp).1

end

end VerifiedCC.Logic
