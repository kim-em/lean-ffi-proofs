/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Logic.Calls.AssignCall

/-!
# `x = f(e₁, e₂)` for a function of the units

The call premise of `exec_assignCall`, for a callee that is a definition
of the units (`CallStep.internal`): at the call ready to be made, the
designator's block `bf` is a live function block of a non-variadic
definition with no volatile parameter, so the only call step is into its
body, silently (`callStep_internal`), with the parameters bound to the
arguments (`BindParams`). A specification of the body (`hspec`: from any
binding, with any frame stack, every execution returns `v` from an
activation that is not `_Noreturn`, in a memory that meets `Mr` once its
scopes are freed) then returns into the assignment (`exec_retInternal`):
the node over the value `v`, in that memory (`assignCall_internal`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

section
variable {X : Ctx} {M : Mem} {lhs : Ast.Expr} {ty : QualType}
  {rf : VarRef} {tf : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e₁ e₂ : Ast.Expr} {fty : FunType}
  {gen : Bool} {cty : QualType} {ccat : ValueCat} {cl : SrcPos} {bf : BlockId} {x y : Int} {fpa fpb : Footprint}

/-- The only call node of the assignment with its call ready is that call. -/
theorem plug_assignReady {kl : RExpr} (hl : PE X M lhs kl) {z e' : RExpr}
    {fn : Ast.Expr} {args : Array Ast.Expr} {fty' : FunType} {gen' : Bool} {ty' : QualType} {kids : List RExpr}
    (hp : Plug (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
      [kl, ready2 rf tf lv pT lf e₁ e₂ fty gen cty bf x y fpa fpb]) (.op (.call fn args fty' gen') ty' kids) z e') :
    kids = [.val (.ptr (.blk bf 0)) [], .val (.int x) fpa, .val (.int y) fpb] ∧
      e' = .op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty [kl, z] := by
  rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', rfl⟩
  · cases he
  · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; cases he₀
  · rcases plug_triple hp' with ⟨he, rfl⟩ | ⟨_, hp'', -⟩ | ⟨_, hp'', -⟩ | ⟨_, hp'', -⟩
    · cases he; exact ⟨rfl, rfl⟩
    all_goals cases (plug_val hp'').1
end

section
variable {L : Linked} {a : Act} {E : EnvSpec} {log : List Event} {c : ExprCont} {k : Cont} {stk : List Frame}
  {m : Mem} {Mr : Mem → Prop} {lhs : Ast.Expr} {ty : QualType}
  {rf : VarRef} {tf : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e₁ e₂ : Ast.Expr} {fty : FunType}
  {gen : Bool} {cty : QualType} {ccat : ValueCat} {cl : SrcPos} {bf : BlockId} {v x y : Int}
  {blk : Block} {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}

/-- **The call premise of `exec_assignCall` for a function of the units**,
from a specification of its body (module documentation). -/
theorem assignCall_internal (hblk : m.blocks bf = some blk) (hal : blk.alive = true)
    (hkind : blk.kind = .function (some u) sym) (hdef : L.funDefIn u sym = some (d, body))
    (hva : d.type.variadic = false) (hvol : hasVolParam body = false)
    (hcompat : L.CompatTy u a.unit (.function d.type) (.function fty))
    (hargs : ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic
      (#[e₁, e₂].toList.map (·.ty.ty)) (body.params.toList.map (·.incoming.ty.nonAtomic)) [.int x, .int y])
    (hbind : ∃ a' m' bs, BindParams L (Act.start u d body) m body.params.toList [.int x, .int y] a' m' bs)
    (hspec : ∀ a' m' bs stk', BindParams L (Act.start u d body) m body.params.toList [.int x, .int y] a' m' bs →
      Exec L E log (fun st => ∃ k' a'' M, st = .ret (.int v) k' a'' stk' M ∧ ¬ L.NoreturnFn a''.fn ∧
        Mr (M.freeAll k'.scopes)) (.stmt body.body (.endBlock bs .stop) a' stk' m')) :
    ∀ kl fpa fpb, PE ⟨L, a⟩ m lhs kl → Reads fpa → Reads fpb →
      (∃ l st, CallStep L E log (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
        [kl, ready2 rf tf lv pT lf e₁ e₂ fty gen cty bf x y fpa fpb]) c k a stk m l st) ∧
      ∀ l st, CallStep L E log (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
        [kl, ready2 rf tf lv pT lf e₁ e₂ fty gen cty bf x y fpa fpb]) c k a stk m l st →
        l = none ∧ Exec L E log (fun s' => ∃ M fp, s' = .expr (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen
          cty ccat cl)) ty [kl, .val (.int v) fp]) c k a stk M ∧ Mr M ∧ Reads fp) st := by
  intro kl fpa fpb hl hfa hfb
  have hnc : NoConflict [[], fpa, fpb] := noConflict_reads (by simp [reads_nil, hfa, hfb])
  have hpass : ∀ w ∈ [Val.int x, Val.int y], Passable m w := by simp [Passable, Val.Indet]
  refine ⟨?_, ?_⟩
  · obtain ⟨a', m', bs, hb⟩ := hbind
    exact ⟨_, _, .internal (.kid (i := 1) rfl .here) rfl hnc rfl hblk hal hkind hdef hva hcompat hargs hpass hvol hb⟩
  · intro l st hcs
    have hint : CallsInternal L m (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
        [kl, ready2 rf tf lv pT lf e₁ e₂ fty gen cty bf x y fpa fpb]) := by
      intro _ _ _ _ _ _ _ _ p vs fps b blk' hp hv hn hb'
      obtain ⟨rfl, -⟩ := plug_assignReady hl hp
      simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, -⟩, -⟩ := hv
      cases hn
      rw [hblk] at hb'; cases hb'
      exact ⟨u, sym, d, body, hkind, hdef, hva, hvol⟩
    obtain ⟨rfl, fn, args, fty', gen', ty', kids, e', p, vs, fps, b, blk', u', sym', d', body', a', m', bs,
      hp, hv, hn, hb', hk', hf', hbind', rfl⟩ := callStep_internal hint hcs
    obtain ⟨rfl, rfl⟩ := plug_assignReady hl hp
    simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := hv
    cases hn
    rw [hblk] at hb'; cases hb'
    rw [hkind] at hk'; cases hk'
    rw [hdef] at hf'; cases hf'
    refine ⟨rfl, (hspec _ _ _ _ hbind').bind ?_⟩
    rintro _ ⟨k', a'', M, rfl, hnr, hM⟩
    have hF : Reads (Footprint.settleCall ([[], fpa, fpb].flatten)) := reads_settleCall (by simpa using reads_append hfa hfb)
    refine exec_retInternal (by simp [Passable, Val.Indet]) hnr ⟨_, _, .kid (i := 1) rfl .here⟩ ?_
    intro fp e'' hp'
    rcases plugRet_pair_eq hp' with ⟨he, -⟩ | ⟨_, hp'', -⟩ | ⟨_, hp'', rfl⟩
    · cases he
    · obtain ⟨_, he₀⟩ := plugRet_PE hp'' hl; cases he₀
    · obtain ⟨he, rfl⟩ := plugRet_hole hp''
      cases he
      exact .done ⟨_, _, rfl, hM, hF⟩


/-- **With no function at the designator's block, the call is undefined**:
at the call ready to be made, if the block `bf` the designator
evaluated to holds no function (none at all, or an object), there is no
call step (`CallStep` needs a live function block there), none of the
cases outside the domain applies (each needs a function block there
too), and the step is `Step.callUB`, to `.wrong`. -/
theorem assignCall_wrong {kl : RExpr} (hl : PE ⟨L, a⟩ m lhs kl) {fpa fpb : Footprint}
    (hB : ∀ blk, m.blocks bf = some blk → ∀ u s, blk.kind ≠ .function u s) :
    Step L E log (.expr (.op (.assign lhs (call2E rf tf lv pT lf e₁ e₂ fty gen cty ccat cl)) ty
      [kl, ready2 rf tf lv pT lf e₁ e₂ fty gen cty bf x y fpa fpb]) c k a stk m) none .wrong := by
  have key : ∀ {p : VerifiedCC.Spike.Ptr} {vs : List Val} {fps : List Footprint} {b : BlockId} {blk : Block}
      {u : Option Nat} {s : String},
      valsOf [.val (.ptr (.blk bf 0)) [], .val (.int x) fpa, .val (.int y) fpb] = some (.ptr p :: vs, fps) →
      m.norm p = .blk b 0 → m.blocks b = some blk → blk.kind = .function u s → False := by
    intro p vs fps b blk u s hv hn hb hk
    simp only [valsOf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    cases hn
    exact hB blk hb u s hk
  refine .callUB (r' := .hole []) (.kid (i := 1) rfl .here) ?_ ?_ ⟨.inr ?_, ?_⟩ ?_ ?_ ?_
  · rintro ⟨p, vs, fps, b, blk, hv, -, hn, hb, -, -, sym, h, t, knr, hk, -⟩
    exact key hv hn hb hk
  · rintro ⟨p, vs, fps, b, blk, u, sym, d, body, hv, -, hn, hb, -, -, hk, -⟩
    exact key hv hn hb hk
  · rintro ⟨p, vs, fps, b, blk, hv, -, hn, hb, -, -, ⟨sym, -, -, -, hk, -⟩ | ⟨u, sym, d, body, hk, -⟩⟩
    · exact key hv hn hb hk
    · exact key hv hn hb hk
  · rintro ⟨p, vs, fps, b, blk, u, sym, d, body, hv, -, hn, hb, -, -, hk, -⟩
    exact key hv hn hb hk
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
  · rintro ⟨l, s, h⟩
    cases h with
    | internal hp hv _ hn hb _ hk => obtain ⟨rfl, -⟩ := plug_assignReady hl hp; exact key hv hn hb hk
    | internalVol hp hv _ hn hb _ hk => obtain ⟨rfl, -⟩ := plug_assignReady hl hp; exact key hv hn hb hk
    | internalVa hp hv _ hn hb _ hk => obtain ⟨rfl, -⟩ := plug_assignReady hl hp; exact key hv hn hb hk
    | external hp hv _ hn hb _ hk => obtain ⟨rfl, -⟩ := plug_assignReady hl hp; exact key hv hn hb hk
  · simp [RExpr.rmwOpen, heldRead, rmwOpenList, hl.rmwOpen]

end

end VerifiedCC.Logic
