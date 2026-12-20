import LeanHUnit
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice Scratch

def p := unit.elaborated.program
def sys : String → Bool := fun f => (LeanFFI.systemFiles unit.record).contains f

#eval do
  let p := p
  IO.println s!"funs {p.functions.size} bodies {(p.functions.filter (fun (f : FunctionDecl) => f.body.isSome)).size} globals {p.globals.size} comps {p.composites.size} enums {p.enums.size} strings {p.strings.size} typedefs {p.typedefs.size} sharedF {p.sharedFunctions.size} sharedG {p.sharedGlobals.size} sysfiles {(LeanFFI.systemFiles unit.record).length}"
  let pr := (p.functions.filter (funPrunable sys))
  IO.println s!"prunable funs {pr.size}"
  for f in p.functions.filter (fun (f : FunctionDecl) => f.body.isSome && !funPrunable sys f) do
    IO.println s!"  kept-body {f.name} {f.loc.file} attrs-default={f.attrs == default} ext={f.linkage == Linkage.external} sys={sys f.loc.file}"
  let t0 ← IO.monoMsNow
  let q := prune sys p
  IO.println s!"pruned: funs {q.functions.size} bodies {(q.functions.filter (fun (f : FunctionDecl) => f.body.isSome)).size} globals {q.globals.size}"
  let t1 ← IO.monoMsNow
  let r := check q
  IO.println s!"rejections {r.size}"
  let t2 ← IO.monoMsNow
  IO.println s!"prune {t1-t0}ms check {t2-t1}ms"
  IO.println s!"usedSyms {(VerifiedCC.C.usedSyms q).length}"
