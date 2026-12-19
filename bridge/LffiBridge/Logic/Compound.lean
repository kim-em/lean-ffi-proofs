/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic

/-!
# Compound assignment to an integer variable

`x op= e` (C17 6.5.16.2) for a non-volatile integer variable `x` (a
frontend type `.int k` other than `_Bool`, `intTy`; not an enumerated
type) whose object is a cell holding a value, and a pure integer
expression `e` (`pureVal`), against `Red.compound`. The semantics has
no desugaring: the node reads `x` once, converts it to the computation
type with `toCompute`, combines it with the value of `e` by `intArith`
(undefined on signed overflow, so `Cmp` asks for a result), converts
back with `fromCompute`, and stores. The value is the stored value.

On the way the evaluation passes through the forms of `CS`, which are
those of `VerifiedCCLogic.Assign`'s `AS` (the source, the node with its
operands partly evaluated, the pending store, the value) and one more:
the read of `x` made early (`Red.compoundRead`), while `e` is still
being evaluated, held as a third operand of the node, after which the
node steps by `Red.compoundHeld` in the memory with the held bytes put
back, which is the memory itself, as nothing the evaluation of a pure
`e` does writes. The store is made directly or deferred (`Red.defer`)
and then made by `Red.pendFire`; either way the memory is `storeMem`.

The conversions are `Conv.int` (`intConvKind` kinds), so each is
`convInt` and leaves the memory as it is.

Not part of lean-verified-c-compiler at 00d3b2ff (kim-em/lean-verified-c-compiler#730);
written from outside against its public rules, in the style of
`VerifiedCCLogic/IncDec.lean`.
-/

namespace LffiBridge.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

/-! ### Conversions between integer types -/

theorem conv_int_inv {T : Target} {P : Program} {m : Mem} {k : ConvKind} {k₁ k₂ : IntKind} {v : Int} {m' : Mem}
    {w : Val} (hk : intConvKind k = true) (h : Conv T P m k (.int k₁) (.int k₂) (.int v) m' w) :
    m' = m ∧ w = .int (convInt T k₂ v) := by
  cases h <;> simp_all [intConvKind]

theorem conv_int {T : Target} {P : Program} {m : Mem} {k : ConvKind} {k₁ k₂ : IntKind} (v : Int)
    (hk : intConvKind k = true) : Conv T P m k (.int k₁) (.int k₂) (.int v) m (.int (convInt T k₂ v)) := by
  refine .int ?_ rfl rfl
  cases k <;> simp_all [intConvKind]

/-! ### The judgment -/

/-- A compound assignment `lhs o= rhs` with arithmetic `k` in the
computation type `ct`, conversions `tc` (to it) and `fc` (back): `lhs`
is a non-volatile integer variable of kind `kl` with cell `b` holding
`x`, `rhs` has the value `y`, and the arithmetic on the converted `x`
and `y` gives `z`. The stored value is `convInt T kl z`. -/
structure Cmp (X : Ctx) (m : Mem) (o : ArithOp) (k : ArithKind) (lhs rhs : Ast.Expr) (ct : QualType)
    (tc fc : ConvKind) (b n : Nat) (s : Bool) (al : Nat) (x y z : Int) (kl : IntKind) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ intTy t = true ∧ declVol X rr = false ∧
    accessOf X.L.target t = some (.int n s, al) ∧ t.ty = .int kl
  cell : cellVal m b n s al = some x
  val : pureVal X m rhs = some y
  arith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧ intConvKind tc = true ∧
    intConvKind fc = true ∧ intArith o sg w (convInt X.L.target kc x) y = some z

/-- The read of the operation. -/
def cmpRead (lhs : Ast.Expr) (b n : Nat) (s : Bool) : Touch :=
  ⟨false, b, 0, n, false, false, lvRepr lhs, touchKind (.int n s) lhs⟩

/-- The write of the operation. -/
def cmpTouch (lhs : Ast.Expr) (b n : Nat) (s : Bool) : Touch :=
  ⟨true, b, 0, n, false, false, lvRepr lhs, touchKind (.int n s) lhs⟩

/-- The pending store of the operation (`Red.defer`, a read-modify-write). -/
def cmpPend (b n : Nat) (w : Int) : PendStore :=
  ⟨b, 0, (bytesOfInt n w).map VerifiedCC.Spike.AByte.int, true⟩

/-- The bytes an early read of the cell `b` holds: its first `n`. -/
def HeldOf (m : Mem) (b n : Nat) (bs : List AByte) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ bs = Mem.getBytes blk 0 n

/-- The forms of the evaluation. -/
inductive CS (X : Ctx) (m : Mem) (o : ArithOp) (k : ArithKind) (lhs rhs : Ast.Expr) (ct : QualType)
    (tc fc : ConvKind) (fe : Bool) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b n : Nat) (w : Int) :
    RExpr → Mem → Prop
  | src : CS X m o k lhs rhs ct tc fc fe ty cat loc b n w (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → PE X m rhs kr →
      CS X m o k lhs rhs ct tc fc fe ty cat loc b n w (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl, kr]) m
  | held {kr bs} : PE X m rhs kr → HeldOf m b n bs →
      CS X m o k lhs rhs ct tc fc fe ty cat loc b n w
        (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0) [], kr, .val (.agg bs) []]) m
  | pend {fp} : CS X m o k lhs rhs ct tc fc fe ty cat loc b n w (.pend (cmpPend b n w) (.val (.int w) fp)) m
  | done {fp} : CS X m o k lhs rhs ct tc fc fe ty cat loc b n w (.val (.int w) fp) (storeMem m b n w)

/-- The work left: a node of two operands has one step more to go than
one of three (the early read). -/
def cmpW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + ew rhs + 4
  | .op _ _ kids => Wl kids + 5 - kids.length
  | .pend _ _ => 1
  | _ => 0

theorem plug_triple {nd : ExprNode} {ty : QualType} {k₀ k₁ k₂ r₀ x r' : RExpr}
    (h : Plug (.op nd ty [k₀, k₁, k₂]) r₀ x r') :
    (r₀ = .op nd ty [k₀, k₁, k₂] ∧ r' = x) ∨ (∃ k', Plug k₀ r₀ x k' ∧ r' = .op nd ty [k', k₁, k₂]) ∨
      (∃ k', Plug k₁ r₀ x k' ∧ r' = .op nd ty [k₀, k', k₂]) ∨ (∃ k', Plug k₂ r₀ x k' ∧ r' = .op nd ty [k₀, k₁, k']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp, rfl⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr (.inl ⟨_, hp, rfl⟩))
    | 2, hk => simp at hk; subst hk; exact .inr (.inr (.inr ⟨_, hp, rfl⟩))

theorem plugRet_triple {nd : ExprNode} {ty : QualType} {k₀ k₁ k₂ r₀ x r' : RExpr}
    (h : PlugRet (.op nd ty [k₀, k₁, k₂]) r₀ x r') :
    r₀ = .op nd ty [k₀, k₁, k₂] ∨ (∃ k', PlugRet k₀ r₀ x k') ∨ (∃ k', PlugRet k₁ r₀ x k') ∨
      (∃ k', PlugRet k₂ r₀ x k') := by
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr (.inl ⟨_, hp⟩))
    | 2, hk => simp at hk; subst hk; exact .inr (.inr (.inr ⟨_, hp⟩))

theorem getElem_triple_pend {k₀ k₁ k₂ r : RExpr} {i : Nat} {st : PendStore}
    (h : [k₀, k₁, k₂][i]? = some (.pend st r)) : k₀ = .pend st r ∨ k₁ = .pend st r ∨ k₂ = .pend st r := by
  match i, h with
  | 0, h => simp at h; exact .inl h
  | 1, h => simp at h; exact .inr (.inl h)
  | 2, h => simp at h; exact .inr (.inr h)

theorem dropLast_pair {α : Type} (l : List α) (a c : α) : (l ++ [a, c]).dropLast = l ++ [a] := by
  rw [show l ++ [a, c] = (l ++ [a]) ++ [c] by simp, List.dropLast_concat]

/-- Putting back a block's own bytes leaves the memory as it is. -/
theorem update_getBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (n : Nat) :
    m.update b (Mem.setBytes blk 0 (Mem.getBytes blk 0 n)) = m := by
  have hblk : Mem.setBytes blk 0 (Mem.getBytes blk 0 n) = blk := by
    cases blk
    simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
    funext j
    simp only [Mem.getBytes, List.length_map, List.length_range]
    split
    · rename_i hj
      have hj2 : j < n := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj2]
    · rfl
  rw [hblk]
  cases m
  simp only [Mem.update, Mem.mk.injEq, and_true]
  funext b'
  split
  · subst b'; exact hb.symm
  · rfl

section
variable {X : Ctx} {m : Mem} {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr} {ct : QualType} {tc fc : ConvKind}
  {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

/-- **The step of the node with its operands evaluated that makes a
value**: the read, the conversions, the arithmetic and the store. -/
theorem Cmp.red_val (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kk kr : RExpr} (hl : PE X m lhs kk) (hr : PE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kk, kr]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = storeMem m b n (convInt X.L.target kl z) ∧
      fp'.getLast? = some (cmpTouch lhs b n s) ∧ Reads fp'.dropLast := by
  have hcell := h.cell
  have hv := h.val
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, htc, hfc, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  cases hred
  case compound =>
    have hacc := ‹accessOf X.L.target (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    have hc1 := ‹Conv _ _ _ tc _ _ _ _ _›
    have hc2 := ‹Conv _ _ _ fc _ _ _ _ _›
    simp only [Ast.Expr.ty] at hacc hc1 hc2
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨x', f₂, hx, hf, hkr⟩ := hr.done_val (by simp [RExpr.done]) (by simp [hv])
    cases hkr
    rw [hv] at hx; cases hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cell_inv hcell hload
    rw [htk, hct] at hc1
    obtain ⟨rfl, hcv⟩ := conv_int_inv htc hc1
    cases hcv
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    rw [htk, hct] at hc2
    obtain ⟨rfl, rfl⟩ := conv_int_inv hfc hc2
    obtain ⟨-, -, rfl⟩ := store_cell_inv (cellAt_of_cellVal hcell) hst
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [cmpTouch, Chunk.size]
    · intro t ht
      rw [dropLast_pair] at ht
      simp only [List.nil_append, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact hf t ht
      · rfl
  case fcompound => simp_all [arithFltOf, arithIntOf]; cases k <;> simp_all
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (cases hl; done)
    | (rename_i h; rcases getElem_pair_pend hl hr h with ⟨⟩)
    | skip

/-- The node with its operands evaluated has a step, in any memory where
the cell holds `x`. -/
theorem Cmp.red_exists (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kk kr : RExpr} (hl : PE X m lhs kk) (hr : PE X m rhs kr) (hdl : kk.done.isSome) (hdr : kr.done.isSome)
    {m₁ : Mem} (hc : cellVal m₁ b n s al = some x) :
    ∃ v fp m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kk, kr]) m₁ (.val v fp) m' := by
  have hv := h.val
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, htc, hfc, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨y', f₂, hy, hf, rfl⟩ := hr.done_val hdr (by simp [hv])
  rw [hv] at hy; cases hy
  refine ⟨_, _, _, .compound (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    ⟨noConflict_reads (by simp [reads_nil, hf]), conflict_reads (fun t ht => by simp at ht; subst ht; rfl)
      (fun t ht => hf t (List.mem_filter.1 ht).1)⟩
    (loadV_cell hc) (by simp only [Ast.Expr.ty]; rw [htk, hct]; exact conv_int x htc) hk har
    (by simp only [Ast.Expr.ty]; rw [htk, hct]; exact conv_int z hfc)
    (store_cell (cellAt_of_cellVal hc) _) (not_writeClash_reads (by simpa using hf) _)⟩

/-- The node of three operands, its read held, its right operand a
value: its step is the compound's in the memory itself (`compoundHeld`,
the held bytes being the cell's own). -/
theorem Cmp.red_held_val (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} {bs : List AByte} (hbs : HeldOf m b n bs) (hr : PE X m rhs kr)
    {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0) [], kr, .val (.agg bs) []])
      m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = storeMem m b n (convInt X.L.target kl z) ∧
      fp'.getLast? = some (cmpTouch lhs b n s) ∧ Reads fp'.dropLast := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨blk, hblk, rfl⟩ := hbs
  cases hred
  case compoundHeld =>
    rename_i l' c' al' b' off' blk' hacc hcl hb' hres hin
    simp only [compoundLhs, Option.some.injEq] at hcl; subst hcl
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    rw [hblk] at hb'; cases hb'
    rw [update_getBytes hblk] at hin
    exact h.red_val (.loc hb) hr hin
  all_goals simp_all [compoundLhs]

/-- **The steps of the node of two operands**: the store, made or
deferred, or the early read. -/
theorem Cmp.red_node (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kk kr : RExpr} (hl : PE X m lhs kk) (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kk, kr]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧ m' = storeMem m b n (convInt X.L.target kl z)) ∨
      (∃ fp, r' = .pend (cmpPend b n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) ∨
      (∃ bs, kk = .loc (.blk b 0) [] ∧ r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b 0) [], kr, .val (.agg bs) []] ∧ HeldOf m b n bs ∧ m' = m) := by
  have hcell := cellAt_of_cellVal h.cell
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      refine .inr (.inl ⟨fp₀, ?_, ?_⟩)
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [cmpTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.Spike.AByte.int).length = n := by
          simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.Spike.AByte.int)
        rw [hlen] at this
        simp [cmpPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [cmpTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pend hl hr hk)
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      rename_i p f₁ l' c' al' b' off' m₁ x' blk bs hvol hacc hheld hcl hdn hok hnc hload hm hblk
      simp only [compoundLhs, Option.some.injEq] at hcl; subst hcl
      obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
      obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
      rw [hb] at hb''; cases hb''; cases hkk
      simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_inv h.cell hload
      simp only [heldBytes, Option.some.injEq, Chunk.size] at hheld
      exact .inr (.inr ⟨bs, rfl, rfl, ⟨blk, hblk, hheld.symm⟩, rfl⟩)
    all_goals first
      | (cases hl; done)
      | (simp [vmStride] at *; done)
      | (rename_i h'; exact absurd h' (fun hk => getElem_pair_pend hl hr hk))
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

theorem PE.not_callReadyIn {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : ¬ CallReadyIn r := by
  rintro ⟨f, args, fty, gen, ty, kids, x, e', hp, -⟩
  obtain ⟨e₀, he₀, -⟩ := plug_PE hp h
  cases he₀

/-- **The steps of the node with its read held**: the store, made or
deferred. -/
theorem Cmp.red_held (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} {bs : List AByte} (hbs : HeldOf m b n bs) (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0) [], kr, .val (.agg bs) []])
      m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧ m' = storeMem m b n (convInt X.L.target kl z)) ∨
      (∃ fp, r' = .pend (cmpPend b n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) := by
  have hcell := cellAt_of_cellVal h.cell
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_held_val hbs hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_held_val hbs hr hin
      rw [hl'] at hlast
      cases hlast
      refine .inr ⟨fp₀, ?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [cmpTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.Spike.AByte.int).length = n := by
          simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.Spike.AByte.int)
        rw [hlen] at this
        simp [cmpPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [cmpTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk =>
      rcases getElem_triple_pend hk with h' | h' | h'
      · cases h'
      · subst h'; exact hr.not_pend.elim
      · cases h'
  | .op _ _ _, hred =>
    cases hred
    case compoundDrop => exact absurd ‹CallReadyIn _› (PE.not_callReadyIn hr)
    all_goals first
      | (simp [vmStride, compoundLhs, heldRead] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)

end

section
variable {X : Ctx} {m : Mem} {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr} {ct : QualType} {tc fc : ConvKind}
  {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem reveal_contents {m m' : Mem} {b₀ a : Nat} (h : m.Reveal b₀ m' a) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : ∃ blk', m'.blocks b = some blk' ∧ blk'.contents = blk.contents := by
  cases h with
  | known => exact ⟨blk, hb, rfl⟩
  | fresh hb₀ _ _ _ =>
    by_cases hbb : b = b₀
    · subst hbb; rw [hb] at hb₀; cases hb₀; exact ⟨{ blk with addr := some a }, by simp [Mem.update], rfl⟩
    · exact ⟨blk, by simp [Mem.update, hbb, hb], rfl⟩

theorem revealMore_contents {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : ∃ blk', m'.blocks b = some blk' ∧ blk'.contents = blk.contents := by
  induction h generalizing blk with
  | refl => exact ⟨blk, hb, rfl⟩
  | step hr _ ih =>
    obtain ⟨blk₁, hb₁, hc₁⟩ := reveal_contents hr hb
    obtain ⟨blk₂, hb₂, hc₂⟩ := ih hb₁
    exact ⟨blk₂, hb₂, hc₂.trans hc₁⟩

theorem HeldOf.revealMore {m m' : Mem} (h : Mem.RevealMore m m') {bs : List AByte} (hh : HeldOf m b n bs) :
    HeldOf m' b n bs := by
  obtain ⟨blk, hb, rfl⟩ := hh
  obtain ⟨blk', hb', hc⟩ := revealMore_contents h hb
  exact ⟨blk', hb', by simp [Mem.getBytes, hc]⟩

/-- The node with its read held and its right operand evaluated has a
step, in any memory where the cell holds `x` and the held bytes are the
cell's. -/
theorem Cmp.red_exists_held (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} {bs : List AByte} (hr : PE X m rhs kr) (hdr : kr.done.isSome) {m₁ : Mem}
    (hc : cellVal m₁ b n s al = some x) (hbs : HeldOf m₁ b n bs) :
    ∃ r' m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0) [], kr, .val (.agg bs) []])
      m₁ r' m' := by
  have hv := h.val
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨y', f₂, hy, hf, rfl⟩ := hr.done_val hdr (by simp [hv])
  obtain ⟨blk, hblk, rfl⟩ := hbs
  obtain ⟨v', fp', m', hred⟩ := h.red_exists (fe := fe) (ty := ty) (.loc hb) hr (by simp [RExpr.done])
    (by simp [RExpr.done]) hc
  obtain ⟨blkc, hbc, hok⟩ := cellAt_of_cellVal hc
  rw [hblk] at hbc; cases hbc
  have hred' : Red X (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l) rhs ct tc fc fe) ty
      [.loc (.blk b 0) [], .val (.int y') f₂]) (m₁.update b (Mem.setBytes blk 0 (Mem.getBytes blk 0 n)))
      (.val v' fp') m' := by
    rw [update_getBytes hblk]; exact hred
  have hres : m₁.Resolve (m₁.norm (.blk b 0)) (Chunk.int n s).size al b 0 := by
    simpa [Mem.norm, Chunk.size] using resolve_cell hblk hok
  exact ⟨_, _, .compoundHeld (l := .mk (.var rr) t .lvalue l) rfl (by simpa [Ast.Expr.ty] using ha) hres hblk
    (by simpa [Chunk.size] using hred')⟩

/-- **The node of two operands is not undefined.** -/
theorem Cmp.not_redUB (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kk kr : RExpr} (hl : PE X m lhs kk) (hr : PE X m rhs kr) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kk, kr]) m := by
  have hcell := h.cell
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, htc, hfc, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨_, _, _, hred⟩ := h.red_exists (fe := fe) (ty := ty) hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (by rw [cellVal_revealMore hrm]; exact hcell)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, s', al', hrt, ha', hres⟩ := hrc
    rcases hl.var_cases with rfl | ⟨b'', hb'', rfl⟩
    · simp [readTarget] at hrt
    rw [hb] at hb''; cases hb''
    cases kr <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq, Chunk.int.injEq] at ha'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha'
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    have hc := hcell
    rw [← cellVal_revealMore hrm] at hc
    obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellVal_some hc
    obtain ⟨x', hx'⟩ := cellVal_byte hc hblk hok.1
    cases hpk with
    | mk hb₀ _ _ hu => rw [hblk] at hb₀; cases hb₀; rw [hx'] at hu; cases hu
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok⟩ := cellAt_of_cellVal hcell
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2 hvt
  | bfFcompoundBack => cases hl
  | fcompoundBack hsl =>
    obtain ⟨-, ⟨fk, f, hct', -, -⟩, -⟩ := hsl
    rw [hct] at hct'; cases hct'
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk'] at htc
  | earlyRead hcl hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hcl; subst hcl
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact hno ⟨_, _, _, _, load_cell (by rw [cellVal_revealMore hrm]; exact hcell)⟩
  | earlyVolObj hcl hvol hacc hsl hdn hok hload hb₁ _ hvt =>
    simp only [compoundLhs, Option.some.injEq] at hcl; subst hcl
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    cases hload with
    | mk hres _ _ =>
      obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      obtain ⟨blk, hbk, hok⟩ := cellAt_of_cellVal hcell
      rw [hbk] at hb₁; cases hb₁
      exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2 hvt
  | volVa hva => simp [vaAccessed] at hva

/-- **The node with its read held is not undefined.** -/
theorem Cmp.not_redUB_held (h : Cmp X m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} {bs : List AByte} (hr : PE X m rhs kr) (hbs : HeldOf m b n bs) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0) [], kr, .val (.agg bs) []]) m := by
  have hcell := h.cell
  obtain ⟨rr, t, l, hlhs, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists_held hr (hs.1 _ (by simp)) (by rw [cellVal_revealMore hrm]; exact hcell)
      (hbs.revealMore hrm))
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held hcl hacc hres hb₁ hu' =>
    subst hlhs
    simp only [compoundLhs, Option.some.injEq] at hcl; subst hcl
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hblk, rfl⟩ := hbs
    rw [hblk] at hb₁; cases hb₁
    rw [update_getBytes hblk] at hu'
    exact h.not_redUB (.loc hb) hr hu'

end

section
variable {L : Linked} {a : Act} {m : Mem} {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr} {ct : QualType}
  {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem Cmp.inert_node (h : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kk kr : RExpr} (hl : PE ⟨L, a⟩ m lhs kk) (hr : PE ⟨L, a⟩ m rhs kr) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kk, kr]) := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notVolRMWRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRMWRedex, Ast.Expr.ty, htv]
    notUB := h.not_redUB hl hr
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists (fe := fe) (ty := ty) hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.cell
      exact ⟨_, _, hred⟩ }

theorem Cmp.inert_held (h : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} {bs : List AByte} (hr : PE ⟨L, a⟩ m rhs kr) (hbs : HeldOf m b n bs) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0) [], kr, .val (.agg bs) []]) := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB_held hr hbs
    slice := fun hs => h.red_exists_held hr (hs.1 _ (by simp)) h.cell hbs }

theorem Cmp.inert_pend (h : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl) {w : Int} {e : RExpr} :
    Inert L a m (.pend (cmpPend b n w) e) := by
  have hc := cellAt_of_cellVal h.cell
  have hfire : ∀ m₁, CellAt m₁ b n al → ∃ r' m', Red ⟨L, a⟩ (.pend (cmpPend b n w) e) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [cmpPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (cellAt_revealMore hrm hc))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hc }

theorem Cmp.red_pend (h : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl) {w : Int} {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (cmpPend b n w) e) m r' m') : r' = e ∧ m' = storeMem m b n w := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := cellAt_of_cellVal h.cell
    simp only [cmpPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', cmpPend]⟩

theorem not_exprConflict_held {nd : ExprNode} {ty : QualType} {b : BlockId} {kr : RExpr} {bs : List AByte}
    {rr : VarRef} {t : QualType} {l : SrcPos} (hb : refBlock ⟨L, a⟩ rr = some b) (hr : PE ⟨L, a⟩ m rhs kr) :
    ¬ ExprConflict (.op nd ty [.loc (.blk b 0) [], kr, .val (.agg bs) []]) := by
  have hl : PE ⟨L, a⟩ m (.mk (.var rr) t .lvalue l) (.loc (.blk b 0) []) := .loc hb
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_triple hp with ⟨he, -⟩ | ⟨k', hp', -⟩ | ⟨k', hp', -⟩ | ⟨k', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [RExpr.loc (.blk b 0) [], kr, .val (.agg bs) []], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl | rfl
      · exact hl.reads
      · exact hr.reads
      · simp [RExpr.touched, reads_nil]
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hr.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · exact not_exprConflict_val ⟨n', ty', kids, _, _, hp', hc⟩

end

theorem plug_loc {p : Ptr} {f : Footprint} {r₀ x r' : RExpr} (h : Plug (.loc p f) r₀ x r') : r₀ = .loc p f ∧ r' = x := by
  cases h; exact ⟨rfl, rfl⟩

theorem plugRet_loc {p : Ptr} {f : Footprint} {r₀ x r' : RExpr} (h : PlugRet (.loc p f) r₀ x r') : r₀ = .loc p f := by
  cases h; rfl

theorem inert_loc {L : Linked} {a : Act} {m : Mem} {b : BlockId} : Inert L a m (.loc (.blk b 0) []) where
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
    intro h
    cases h <;> simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed]
    all_goals first | (cases ‹BFRedex _ _›) | skip
  slice := by simp [RedInSlice]

section
variable {L : Linked} {a : Act} {m : Mem} {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr} {ct : QualType}
  {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem not_exprConflict_pair {nd : ExprNode} {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : PE ⟨L, a⟩ m rhs kr) : ¬ ExprConflict (.op nd ty [kl, kr]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨kr', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [kl, kr], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact hl.reads
      · exact hr.reads
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hr.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩

/-- **The steps of the evaluation.** -/
theorem step_CS {E : EnvSpec} {log : List Event} (ha : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem}
    (h : CS ⟨L, a⟩ m o k lhs rhs ct tc fc fe ty cat loc b n (convInt L.target kl z) e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      CS ⟨L, a⟩ m o k lhs rhs ct tc fc fe ty cat loc b n (convInt L.target kl z) e' m'' ∧
      cmpW lhs rhs e' < cmpW lhs rhs e := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) :=
      inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m lhs := by
      obtain ⟨rr, t, l, rfl, hb, -⟩ := ha.var
      exact .inr ⟨rr, t, l, rfl, by simp [hb]⟩
    have hr : Good ⟨L, a⟩ m rhs := .inl (by simp [ha.val])
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) (.src hr), by simp [cmpW, Wl, W] <;> omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kk kr hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kk, kr]) r₀ x r' →
        Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kk, kr]) r₀ x r' →
        Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_pair hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ | ⟨bs, rfl, rfl, hbs, rfl⟩
      · exact ⟨.done, by simp [cmpW]⟩
      · exact ⟨.pend, by simp [cmpW]⟩
      · exact ⟨.held hr hbs, by simp [cmpW, Wl, W]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx) hr, by simp [cmpW, Wl]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hl (back hx), by simp [cmpW, Wl]; omega⟩
  | @held kr bs hr hbs =>
    obtain ⟨rr, t, ll, hlhs, hb, -⟩ := ha.var
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b 0) [], kr, .val (.agg bs) []]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_triple hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_held hr hbs
      · obtain ⟨rfl, -⟩ := plug_loc hp'; exact inert_loc
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b 0) [], kr, .val (.agg bs) []]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_triple hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_held hr hbs
      · rw [plugRet_loc hp']; exact inert_loc
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ :=
      step_inert hpos hposr (not_exprConflict_held (t := t) (l := ll) hb hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨k₂', hp', rfl⟩
    · rcases ha.red_held hbs hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [cmpW]⟩
      · exact ⟨.pend, by simp [cmpW]⟩
    · obtain ⟨rfl, rfl⟩ := plug_loc hp'; cases hred
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.held (back hx) hbs, by simp [cmpW, Wl, W]; omega⟩
    · obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
  | @pend fp =>
    have hpos : ∀ r₀ x₀ r', Plug (.pend (cmpPend b n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (cmpPend b n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done, by simp [cmpW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_CS_exists {E : EnvSpec} {log : List Event} (ha : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem} {w : Int}
    (h : CS ⟨L, a⟩ m o k lhs rhs ct tc fc fe ty cat loc b n w e m') (hd : e.done = none) {c : ExprCont}
    {kc : Cont} {stk : List Frame} : ∃ st, Step L E log (.expr e c kc a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kk kr hl hr =>
    have hnc := not_exprConflict_pair (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty) hl hr
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
        exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨_, _, _, hred⟩ := ha.red_exists (fe := fe) (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.cell
        exact step_of_red hnc rfl .here hred
  | @held kr bs hr hbs =>
    obtain ⟨rr, t, ll, hlhs, hb, -⟩ := ha.var
    have hnc := not_exprConflict_held (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty) (t := t) (l := ll)
      (bs := bs) hb hr
    cases hdr : kr.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
      exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
    | some _ =>
      obtain ⟨_, _, hred⟩ := ha.red_exists_held (fe := fe) (ty := ty) hr (by simp [hdr]) ha.cell hbs
      exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal ha.cell
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [cmpPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **A compound assignment evaluates silently to the value it stores**,
`convInt T kl z`, with that value stored in the cell. -/
theorem exec_compound {E : EnvSpec} {log : List Event} (ha : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame}
    (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl z)))
      (.expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m) := by
  suffices key : ∀ e m', CS ⟨L, a⟩ m o k lhs rhs ct tc fc fe ty cat loc b n (convInt L.target kl z) e m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl z))) (.expr e c kc a stk m') from key _ _ .src
  intro e
  induction hw : cmpW lhs rhs e using Nat.strongRecOn generalizing e with
  | ind w ih =>
    intro m' h
    cases hd : e.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_CS_exists ha h hd) (fun l st hs => (step_CS ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, e', m'', rfl, h', hw'⟩ := step_CS ha h hd hc hs
      exact ih _ (hw ▸ hw') e' rfl m'' h'

end

end LffiBridge.Logic
