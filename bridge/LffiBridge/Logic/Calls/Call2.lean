/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Logic.Calls.Call1

/-!
# A direct call with two pure arguments, up to the call

`Call1.lean` (lvcc `sample-theorems-fib`, `TrackerTheorems/Logic/Call1.lean`)
for two arguments: `f(e₁, e₂)` for a function designator `f` (a variable,
decayed: `FnF`) and pure arguments `e₁`, `e₂` (`PE`), as it is evaluated
(`Call2`), up to the call ready to be made (`ready2`), with the memory
unchanged.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The call `f(e₁, e₂)`. -/
abbrev call2E (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e₁ e₂ : Ast.Expr)
    (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) : Ast.Expr :=
  .mk (.call (decayE r t lv pT lf) #[e₁, e₂] fty gen) ty cat l

/-- The call ready to be made: `f`'s block `bf`, the arguments' values. -/
abbrev ready2 (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e₁ e₂ : Ast.Expr)
    (fty : FunType) (gen : Bool) (ty : QualType) (bf : BlockId) (x y : Int) (fpa fpb : Footprint) : RExpr :=
  .op (.call (decayE r t lv pT lf) #[e₁, e₂] fty gen) ty
    [.val (.ptr (.blk bf 0)) [], .val (.int x) fpa, .val (.int y) fpb]

/-! ### Positions in a node with three operands -/

theorem plug_triple {nd : ExprNode} {ty : QualType} {k₁ k₂ k₃ r₀ x r' : RExpr}
    (h : Plug (.op nd ty [k₁, k₂, k₃]) r₀ x r') :
    (r₀ = .op nd ty [k₁, k₂, k₃] ∧ r' = x) ∨ (∃ k', Plug k₁ r₀ x k' ∧ r' = .op nd ty [k', k₂, k₃]) ∨
      (∃ k', Plug k₂ r₀ x k' ∧ r' = .op nd ty [k₁, k', k₃]) ∨
      (∃ k', Plug k₃ r₀ x k' ∧ r' = .op nd ty [k₁, k₂, k']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | @kid _ _ _ i _ _ _ _ hk hp =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp, rfl⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr (.inl ⟨_, hp, rfl⟩))
    | 2, hk => simp at hk; subst hk; exact .inr (.inr (.inr ⟨_, hp, rfl⟩))

theorem plugRet_triple_eq {nd : ExprNode} {ty : QualType} {k₁ k₂ k₃ r₀ x r' : RExpr}
    (h : PlugRet (.op nd ty [k₁, k₂, k₃]) r₀ x r') :
    (r₀ = .op nd ty [k₁, k₂, k₃] ∧ r' = x) ∨ (∃ k', PlugRet k₁ r₀ x k' ∧ r' = .op nd ty [k', k₂, k₃]) ∨
      (∃ k', PlugRet k₂ r₀ x k' ∧ r' = .op nd ty [k₁, k', k₃]) ∨
      (∃ k', PlugRet k₃ r₀ x k' ∧ r' = .op nd ty [k₁, k₂, k']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | @kid _ _ _ i _ _ _ _ hk hp =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp, rfl⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr (.inl ⟨_, hp, rfl⟩))
    | 2, hk => simp at hk; subst hk; exact .inr (.inr (.inr ⟨_, hp, rfl⟩))

section
variable (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos)
  (e₁ e₂ : Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bf : BlockId)

/-- **The call `f(e₁, e₂)` as it is evaluated in `m`**, before the call. -/
inductive Call2 : RExpr → Prop
  | src : Call2 (.src (call2E r t lv pT lf e₁ e₂ fty gen ty cat l))
  | op {kf ka kb} : FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf → PE X m e₁ ka →
      PE X m e₂ kb → Call2 (.op (.call (decayE r t lv pT lf) #[e₁, e₂] fty gen) ty [kf, ka, kb])
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {e₁ e₂ : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}

theorem red_call2_src {x : RExpr} (h : Red X (.src (call2E r t lv pT lf e₁ e₂ fty gen ty cat l)) m x m') :
    x = .op (.call (decayE r t lv pT lf) #[e₁, e₂] fty gen) ty
      [.src (decayE r t lv pT lf), .src e₁, .src e₂] ∧ m' = m := by
  obtain ⟨rfl, rfl⟩ := red_call_src h; exact ⟨rfl, rfl⟩

theorem Call2.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : Call2 ⟨L, a⟩ m r t lv pT lf e₁ e₂ fty gen ty cat l bf k)
    (hb : refBlock ⟨L, a⟩ r = some bf) (hg₁ : (pureVal ⟨L, a⟩ m e₁).isSome) (hg₂ : (pureVal ⟨L, a⟩ m e₂).isSome)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ Call2 ⟨L, a⟩ m r t lv pT lf e₁ e₂ fty gen ty cat l bf k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call2_src hr
    refine ⟨rfl, .op .src (.src (.inl hg₁)) (.src (.inl hg₂)), ?_⟩
    simp [μ, μl, esz, esz_eq_ew hg₁, esz_eq_ew hg₂]
  | op hf ha hb' =>
    rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step hb hp₁ hr
      exact ⟨rfl, .op hf' ha hb', by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, ha', hlt⟩ := pe_plug_red ha hp₁ hr
      exact ⟨rfl, .op hf ha' hb', by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, hb'', hlt⟩ := pe_plug_red hb' hp₁ hr
      exact ⟨rfl, .op hf ha hb'', by simp only [μ, μl]; omega⟩

theorem Call2.redexes {L : Linked} {a : Act} {k : RExpr} (h : Call2 ⟨L, a⟩ m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hf ha hb =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simp; rintro rfl; exact ha.not_pend
      | 2 => simp; rintro rfl; exact hb.not_pend
      | _ + 3 => simp
    · simp at hk; rcases hk with rfl | rfl | rfl
      · exact hf.redexes
      · exact .pe ha
      · exact .pe hb

theorem Call2.reads {k : RExpr} (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf ha hb =>
    simpa [RExpr.touched, touchedList] using reads_append hf.reads (reads_append ha.reads hb.reads)

theorem Call2.rmwOpen {k : RExpr} (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf ha hb =>
    simp only [RExpr.rmwOpen, heldRead, rmwOpenList, hf.rmwOpen, ha.rmwOpen, hb.rmwOpen, Bool.or_false]
    split <;> simp_all [compoundLhs]

theorem Call2.done {k : RExpr} (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) : k.done = none := by
  cases h <;> rfl

theorem Call2.not_pend {k : RExpr} (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) :
    ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem Call2.alike {k : RExpr} (hm : ReadsAlike X m' m) (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) :
    Call2 X m' r t lv pT lf e₁ e₂ fty gen ty cat l bf k := by
  cases h with
  | src => exact .src
  | op hf ha hb => exact .op (hf.alike hm) (ha.alike hm) (hb.alike hm)

theorem Call2.not_plugRet_hole {k y k' : RExpr} {fp : Footprint}
    (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | op hf ha hb =>
    rcases plugRet_triple_eq hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · exact hf.not_plugRet_hole hp₁
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ ha; cases he₀
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ hb; cases he₀

/-- A call with its operands done is the call node itself, ready. -/
theorem Call2.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) {v w : Int} (hv : pureVal X m e₁ = some v)
    (hw : pureVal X m e₂ = some w)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ fpa fpb, Reads fpa ∧ Reads fpb ∧ k = ready2 r t lv pT lf e₁ e₂ fty gen ty bf v w fpa fpb := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf ka kb hf ha hb =>
    rcases plug_triple hp with ⟨he, rfl⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
      have hdf := hd kf (by simp); have hda := hd ka (by simp); have hdb := hd kb (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, rfl⟩ := hf.done hff
      obtain ⟨v', fpa, hv', hra, rfl⟩ := ha.done_val hda (by simp [hv])
      obtain ⟨w', fpb, hw', hrb, rfl⟩ := hb.done_val hdb (by simp [hw])
      rw [hv] at hv'; cases hv'
      rw [hw] at hw'; cases hw'
      exact ⟨rfl, fpa, fpb, hra, hrb, rfl⟩
    · exact (hf.not_plug_call hp₁).elim
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ ha; cases he₀
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hb; cases he₀

/-- The call not yet ready has a step. -/
theorem Call2.progress {k : RExpr} (h : Call2 X m r t lv pT lf e₁ e₂ fty gen ty cat l bf k) {v w : Int}
    (hv : pureVal X m e₁ = some v) (hw : pureVal X m e₂ = some w) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ fpa fpb, Reads fpa ∧ Reads fpb ∧ k = ready2 r t lv pT lf e₁ e₂ fty gen ty bf v w fpa fpb := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf ka kb hf ha hb =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb', hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb', hr⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      cases hda : ka.done with
      | none =>
        obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red ha hda
        exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀.not_builtin, hr⟩
      | some fa =>
        obtain ⟨v', fpa, hv', hra, rfl⟩ := ha.done_val (by simp [hda]) (by simp [hv])
        rw [hv] at hv'; cases hv'
        cases hdb : kb.done with
        | none =>
          obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hb hdb
          exact .inl ⟨r₀, x, _, .kid (i := 2) rfl hp, he₀.not_builtin, hr⟩
        | some fb =>
          obtain ⟨w', fpb, hw', hrb, rfl⟩ := hb.done_val (by simp [hdb]) (by simp [hw])
          rw [hw] at hw'; cases hw'
          exact .inr ⟨fpa, fpb, hra, hrb, rfl⟩
end

/-! ### The call ready to be made -/

section
variable {L : Linked} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e₁ e₂ : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bf : BlockId} {v w : Int} {fpa fpb : Footprint}

theorem ready2_redexes : Redexes L a m (ready2 r t lv pT lf e₁ e₂ fty gen ty bf v w fpa fpb) :=
  .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => by
      match i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | _ + 3 => simp⟩)
    (fun k hk => by simp at hk; rcases hk with rfl | rfl | rfl <;> exact .val)

theorem ready2_reads (hfa : Reads fpa) (hfb : Reads fpb) :
    Reads (ready2 r t lv pT lf e₁ e₂ fty gen ty bf v w fpa fpb).touched := by
  simpa [RExpr.touched, touchedList] using reads_append reads_nil (reads_append hfa hfb)

theorem ready2_rmwOpen : (ready2 r t lv pT lf e₁ e₂ fty gen ty bf v w fpa fpb).rmwOpen = false := by
  simp [RExpr.rmwOpen, heldRead, rmwOpenList]

theorem ready2_done : (ready2 r t lv pT lf e₁ e₂ fty gen ty bf v w fpa fpb).done = none := rfl

end

end VerifiedCC.Logic
