/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Logic.Compound

/-!
# Statement rules for compound assignment and `do`

The rules `lffi_exec` (`LffiBridge/Logic/Tactic.lean`) adds to
`c_exec`'s, in the style of `VerifiedCCLogic/Rules.lean`:

* a compound assignment statement `x op= e;` (`exec_compoundStmt`) and a
  `for` step `x op= e` (`exec_nullForCompound`), from `exec_compound`;
* `do body while (c);`: entering the body (`exec_do`), and the test at
  the end of a pass, split on the condition's value (`exec_nullDo`). With
  `c` the constant `0` the nonzero branch is decided away, so
  `do { … } while (0)` runs its body once (`exec_nullDo_zero`). A loop
  with an invariant is cut at its `do` statement (`exec_loopDo`), which
  each pass returns to (`Step.doV`).

Each has an `_auto` form whose values are computed (`valOf`, `cellOf`,
`cmpOf`), as `c_exec` applies them.
-/

namespace LffiBridge.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-! ### Compound assignment -/

/-- **A compound assignment statement** (`h ^= e;`). -/
theorem exec_compoundStmt {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr} {ct : QualType} {tc fc : ConvKind}
    {fe : Bool} {ty cat loc} {kk a stk m} {b n s al x y z kl}
    (ha : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl)
    (h : Exec L E log Q (.stmt .null kk a stk (storeMem m b n (convInt L.target kl z)))) :
    Exec L E log Q (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kk a stk m) :=
  only_exprS.exec <| (exec_compound ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A `for` step that is a compound assignment** (`i += 2`). -/
theorem exec_nullForCompound {c : Option Ast.Expr} {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr}
    {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty cat loc} {body : Stmt} {i : ForInit} {kk a stk m}
    {b n s al x y z kl} (ha : Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al x y z kl)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) body i) kk
      a stk (storeMem m b n (convInt L.target kl z)))) :
    Exec L E log Q (.stmt .null (.loopFor c (some (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) body i kk)
      a stk m) :=
  exec_nullForStep (exec_compound ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

/-- The result of a compound assignment as `lffi_exec` writes it, before
the conversion back to the left operand's type. -/
abbrev cmpOf (T : Target) (o : ArithOp) (sg : Bool) (w : Nat) (kc : IntKind) (x y : Int) : Int :=
  (intArith o sg w (convInt T kc x) y).getD 0

theorem cmp_auto {a : Act} {m : Mem} {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr} {ct : QualType}
    {tc fc : ConvKind} {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w}
    (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target t = some (.int n s, al)) (htk : t.ty = .int kl)
    (hct : ct.ty = .int kc) (hk : arithIntOf k = some (sg, w)) (htc : intConvKind tc = true)
    (hfc : intConvKind fc = true) (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome) :
    Cmp ⟨L, a⟩ m o k lhs rhs ct tc fc b n s al (cellOf m b n s al) (valOf L a m rhs)
      (cmpOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)) kl := by
  refine ⟨⟨r, t, l, hl, hb, ht, hd, hacc, htk⟩, ?_, pureVal_valOf hv, kc, sg, w, hct, hk, htc, hfc, ?_⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hc; simp [cellOf, hv]
  · obtain ⟨v, hv⟩ := isSome_iff.mp hr; simp [cmpOf, hv]

theorem exec_compoundStmt_auto {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr} {ct : QualType} {tc fc : ConvKind}
    {fe : Bool} {ty cat loc} {kk a stk m} {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w}
    (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target t = some (.int n s, al)) (htk : t.ty = .int kl)
    (hct : ct.ty = .int kc) (hk : arithIntOf k = some (sg, w)) (htc : intConvKind tc = true)
    (hfc : intConvKind fc = true) (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome)
    (h : Exec L E log Q (.stmt .null kk a stk (storeMem m b n
      (convInt L.target kl (cmpOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))))) :
    Exec L E log Q (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kk a stk m) :=
  exec_compoundStmt (cmp_auto hl hb ht hd hacc htk hct hk htc hfc hc hv hr) h

theorem exec_nullForCompound_auto {c : Option Ast.Expr} {o : ArithOp} {k : ArithKind} {lhs rhs : Ast.Expr}
    {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty cat loc} {body : Stmt} {i : ForInit} {kk a stk m}
    {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w}
    (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target t = some (.int n s, al)) (htk : t.ty = .int kl)
    (hct : ct.ty = .int kc) (hk : arithIntOf k = some (sg, w)) (htc : intConvKind tc = true)
    (hfc : intConvKind fc = true) (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) body i) kk
      a stk (storeMem m b n (convInt L.target kl (cmpOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))))) :
    Exec L E log Q (.stmt .null (.loopFor c (some (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) body i kk)
      a stk m) :=
  exec_nullForCompound (cmp_auto hl hb ht hd hacc htk hct hk htc hfc hc hv hr) h

/-! ### `do … while` -/

theorem notAsm_doCond {body c} : NotAsm (.doCond body c) := by intro _ _ _ _ _ h; cases h

theorem only_doS {body c k a stk m} :
    Only L E log (.stmt (.doWhile body c) k a stk m) (.stmt body (.loopDo body c k) a stk m) :=
  ⟨.doS, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_nullDo {body c k a stk m} :
    Only L E log (.stmt .null (.loopDo body c k) a stk m) (.expr (.src c) (.doCond body c) k a stk m) :=
  ⟨.nullDo, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_doV {x : Int} {fp body c k a stk m} :
    Only L E log (.expr (.val (.int x) fp) (.doCond body c) k a stk m)
      (if x ≠ 0 then .stmt (.doWhile body c) k a stk m else .stmt .null k a stk m) := by
  refine ⟨?_, ?_⟩
  · have := Step.doV (L := L) (E := E) (log := log) (fp := fp) (body := body) (c := c) (k := k) (a := a)
      (stk := stk) (m := m) (v := .int x) (b := x != 0) rfl
    by_cases hx : x = 0 <;> simp_all
  · intro l s hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    rename_i b hb
    simp [truth] at hb; subst hb
    by_cases hx : x = 0 <;> simp_all

/-- **Entering a `do` loop's body.** -/
theorem exec_do {body c k a stk m} (h : Exec L E log Q (.stmt body (.loopDo body c k) a stk m)) :
    Exec L E log Q (.stmt (.doWhile body c) k a stk m) :=
  only_doS.exec h

/-- **The end of a pass through a `do` loop's body**: its test, split on
the condition's value (nonzero: back to the `do`). -/
theorem exec_nullDo {c : Ast.Expr} {body k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt (.doWhile body c) k a stk m))
    (hf : x = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt .null (.loopDo body c k) a stk m) := by
  refine only_nullDo.exec <| (exec_pure notAsm_doCond (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_doV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

theorem exec_nullDo_auto {c : Ast.Expr} {body k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (ht : valOf L a m c ≠ 0 → Exec L E log Q (.stmt (.doWhile body c) k a stk m))
    (hf : valOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt .null (.loopDo body c k) a stk m) :=
  exec_nullDo (pureVal_valOf hv) ht hf

/-- **`do { … } while (0)` runs its body once**: at the end of the pass
the test is false. -/
theorem exec_nullDo_zero {c : Ast.Expr} {body k a stk m} (hv : pureVal ⟨L, a⟩ m c = some 0)
    (h : Exec L E log Q (.stmt .null k a stk m)) : Exec L E log Q (.stmt .null (.loopDo body c k) a stk m) :=
  exec_nullDo hv (fun h0 => absurd rfl h0) fun _ => h

/-- **A `do` loop cut at its `do` statement**, with an invariant of the
memory and a variant, as `exec_loop` cuts a `while` (`exec_loopStmt`):
each pass runs the body, then the test, back to the `do`. -/
theorem exec_loopDo {body : Stmt} {c : Ast.Expr} {k a stk} (inv : Mem → Prop) (μ : Mem → Nat)
    (h : ∀ m, inv m → Exec L E log (fun st => Q st ∨ LoopBack (.doWhile body c) k a stk inv μ m st)
      (.stmt (.doWhile body c) k a stk m)) :
    ∀ m, inv m → Exec L E log Q (.stmt (.doWhile body c) k a stk m) :=
  exec_loopStmt inv μ h

end LffiBridge.Logic
