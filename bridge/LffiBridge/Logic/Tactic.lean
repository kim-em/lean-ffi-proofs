/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCLogic.Tactic
import LffiBridge.Logic.Rules

/-!
# `lffi_exec`

`c_exec` (`VerifiedCCLogic/Tactic.lean`) with the rules of
`LffiBridge.Logic.Rules` added:

* a compound assignment `x op= e` to an integer variable, of a pure
  value, as a statement or a `for` step (`exec_compoundStmt_auto`,
  `exec_nullForCompound_auto`);
* `do body while (c);`: the body is entered (`exec_do`) and the test at
  its end is split like a `while`'s (`exec_nullDo_auto`). The branch
  hypotheses are named by `names`, as for `c_exec`. A test decided
  false (`while (0)`) closes the branch back to the `do`.
* `lffi_exec using loop "do" (inv := I) (variant := μ)` cuts the first
  `do` loop met at its `do` statement (`exec_loopDo`), and in a pass,
  reaching that `do` again closes the goal by the back edge.
* A `do` loop with no invariant is run through once per path, like an
  uncut `while`: met again, `lffi_exec` stops there.

Everything else is `c_exec`'s, with the same options.
-/

namespace LffiBridge.Logic

open Lean Meta Elab Tactic VerifiedCC.Logic VerifiedCC.Logic.CExec

namespace LExec

/-- The rule for a compound assignment `e`, if it is one to an integer
variable of a pure value. -/
def compoundRule (e : Expr) (rule : Name) : MetaM (Option Name) := do
  let (eh, eargs) ← headOf e
  unless eh == ``LeanCFrontend.Ast.Expr.mk do return none
  let (nh, nargs) ← headOf (argN eargs 0)
  unless nh == ``LeanCFrontend.Ast.ExprNode.compoundAssign do return none
  unless ← varShape (argN nargs 2) do return none
  ifPure (argN nargs 3) rule

/-- The rules `lffi_exec` adds, then `c_exec`'s. -/
def ruleFor' (s : Expr) : MetaM (Option Name) := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return none
  let (h, args) ← headOf (argN sargs 0)
  match h with
  | ``LeanCFrontend.Ast.Stmt.null =>
    let (kh, kargs) ← headOf (argN sargs 1)
    if kh == ``VerifiedCC.C.Cont.loopDo then return ← ifPure (argN kargs 1) ``exec_nullDo_auto
    if kh == ``VerifiedCC.C.Cont.loopFor then
      let (sh', sargs') ← headOf (argN kargs 1)
      if sh' == ``Option.some then
        if let some r ← compoundRule (argN sargs' 1) ``exec_nullForCompound_auto then return some r
    ruleFor s
  | ``LeanCFrontend.Ast.Stmt.expr =>
    if let some r ← compoundRule (argN args 0) ``exec_compoundStmt_auto then return some r
    ruleFor s
  | ``LeanCFrontend.Ast.Stmt.doWhile => return some ``exec_do
  | _ => ruleFor s

def branchRules' : List Name := ``exec_nullDo_auto :: branchRules

/-- The statement and continuation of a loop head: a `while`'s or a
`for`'s test, or a `do` statement. -/
def loopHead'? (s : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some r ← loopHead? s then return some r
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return none
  let (h, _) ← headOf (argN sargs 0)
  unless h == ``LeanCFrontend.Ast.Stmt.doWhile do return none
  return some (argN sargs 0, argN sargs 1)

def isDo (s : Expr) : MetaM Bool := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return false
  let (h, _) ← headOf (argN sargs 0)
  return h == ``LeanCFrontend.Ast.Stmt.doWhile

/-- `isBackEdge`, for the loop heads of `loopHead'?`. -/
def isBackEdge' (g : MVarId) (s : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (st, k) ← loopHead'? s | return false
  let .lam _ _ b _ := ty.getArg! 3 | return false
  unless b.isAppOfArity ``Or 2 do return false
  let r := b.getArg! 1
  unless r.isAppOfArity ``LoopBack 8 do return false
  let rs := r.getAppArgs
  unless rs[7]! == .bvar 0 do return false
  if rs[0:7].toArray.any (·.hasLooseBVars) then return false
  let (_, sargs) ← headOf s
  return (← same rs[0]! st) && (← same rs[1]! k) && (← same rs[2]! (argN sargs 2)) &&
    (← same rs[3]! (argN sargs 3))

/-- `CExec.run` with `ruleFor'`, `branchRules'` and `do` loops. -/
partial def run (cfg : Cfg) (g : MVarId) (stepped : Bool) (names : List Name) (seen : List (Expr × Expr)) :
    TacticM (List MVarId × List MVarId × List Name) := g.withContext do
  let some s ← goalState? g | return ([g], [], names)
  if stepped && (← isBackEdge' g s) then
    if let some gs ← tryTac g (← `(tactic| refine .done (.inr ⟨_, rfl, ?_, ?_⟩))) then
      return ([], gs, names)
  if let some (lbl, inv, var) := cfg.loop then
    if (← loopLabel? s) == some lbl then
      let gs ← Tactic.run g (evalTactic (← `(tactic|
        refine exec_label (exec_loop (inv := $inv) (μ := $var) ?_ _ ?_))))
      return (gs, [], names)
    if lbl == "for" && (← isFor s) then
      let gs ← Tactic.run g (evalTactic (← `(tactic|
        refine exec_loopFor (inv := $inv) (μ := $var) ?_ _ ?_)))
      return (gs, [], names)
    if lbl == "do" && (← isDo s) then
      let gs ← Tactic.run g (evalTactic (← `(tactic|
        refine exec_loopDo (inv := $inv) (μ := $var) ?_ _ ?_)))
      return (gs, [], names)
  let mut seen := seen
  if let some (st, k) ← loopHead'? s then
    for (st', k') in seen do
      if (← same st st') && (← same k k') then return ([g], [], names)
    seen := (st, k) :: seen
  let some rule ← ruleFor' s | return ([g], [], names)
  let saved ← saveState
  let r ← try some <$> applyRule g rule catch _ => pure none
  let some (main, side, data) := r | do saved.restore; return ([g], [], names)
  let mut sideLeft := []
  for sg in side do
    sideLeft := sideLeft ++ (← discharge cfg sg)
  for sg in sideLeft do
    if ← decidedFalse sg then
      saved.restore
      return ([g], [], names)
  for dg in data do
    unless ← dg.isAssigned do sideLeft := sideLeft ++ [dg]
  let mut mainLeft := []
  let mut names := names
  for mg in main do
    let ty ← instantiateMVars (← mg.getType)
    let mut mg := mg
    if ty.isForall then
      if branchRules'.contains rule then
        let (n, rest) ← match names with
          | n :: rest => pure (n, rest)
          | [] => do pure (← mkFreshUserName `hc, [])
        names := rest
        let (h, mg') ← mg.intro n
        if ← refute mg' h then continue
        mg := mg'
      else
        let n ← forallTelescopeReducing ty fun xs _ => pure xs.size
        let (_, mg') ← mg.introN n
        mg := mg'
    let (m', s', ns) ← run cfg mg true names seen
    names := ns
    mainLeft := mainLeft ++ m'
    sideLeft := sideLeft ++ s'
  return (mainLeft, sideLeft, names)

end LExec

/-- `lffi_exec`: `c_exec` with compound assignment and `do` loops; see
the module documentation. -/
syntax (name := lffiExec) "lffi_exec" (cLoop)? (cExecOpt)* : tactic

elab_rules : tactic
  | `(tactic| lffi_exec $[$lp]? $opts*) => do
    let loop ← match lp with
      | some l => match l with
        | `(cLoop| using loop $s:str (inv := $i) (variant := $v)) => pure (some (s.getString, i, v))
        | _ => throwUnsupportedSyntax
      | none => pure none
    let mut names := []
    let mut disch ← `(tactic| c_disch)
    for o in opts do
      match o with
      | `(cExecOpt| (names := [$ids,*])) => names := ids.getElems.toList.map (·.getId)
      | `(cExecOpt| (disch := $t)) => disch := t
      | _ => throwUnsupportedSyntax
    let g ← getMainGoal
    let loop ← match loop with
      | some (s, i, v) => g.withContext do
        let mem := mkConst ``VerifiedCC.C.Mem
        let iE ← Term.elabTermEnsuringType i (some (← mkArrow mem (mkSort Level.zero)))
        let vE ← Term.elabTermEnsuringType v (some (← mkArrow mem (mkConst ``Nat)))
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (some (s, ← Term.exprToSyntax (← instantiateMVars iE), ← Term.exprToSyntax (← instantiateMVars vE)))
      | none => pure none
    let cfg : CExec.Cfg := { loop, names, disch }
    let (main, side, _) ← LExec.run cfg g false names []
    replaceMainGoal (main ++ side)

end LffiBridge.Logic
