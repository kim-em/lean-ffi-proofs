/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Logic.FnBlocks
import LffiBridge.Statement
import VerifiedCC.Proof.CallSpec.EnvClosed

/-!
# Startup, for units without statics

PLAN.md, milestone 1's exit: `StartupOK` and `StartupEstablishes` proofs
for the fixture units, which have no static state, so that one lemma
for units without statics discharges both.

At lvcc 00d3b2ff both are C-level notions of the source semantics
(`VerifiedCCSpec/C/Expr.lean`, `VerifiedCCSpec/C/CallSpec.lean`):
* `C.StartupOK L m`: the units' static initialisers are defined in the
  startup memory `m` (`InitAddrsOK ∧ InitExprsOK`); `openInit` starts
  from `.wait [] m` when it holds and from `.wrong` otherwise.
* `C.StartupEstablishes L Inv`: every startup memory (`C.InitMem L m`)
  with `StartupOK L m` satisfies `Inv`.

The invariant our statements take (`LeanCImplementsFrom Inv`) is
`EnvClosed ∧ Inv` (`Statement.lean`). For the fixtures `Inv` is
`ConsBelowFn (linkOf units)` (`Logic/FnBlocks.lean`), the interim
invariant that lvcc #799 forces on bodies with locals or internal calls.
`startupEstablishes_consBelowFn` is the justification that it is
reachable: every startup memory satisfies it.
* `EnvClosed`: lvcc's `startupEstablishes_envClosed`;
* `ConsBelow`: a startup memory records no placement constraints
  (`InitMem.constraints`);
* `FnBlocks`: a startup memory has one block per symbol, of the kind
  `InitBlock` gives it (`InitBlock.fnUnit`: `.function (some u) name` for
  a function with one definition, in unit `u`). That the name a unit
  resolves is the symbol whose definition `funDefIn` finds is a fact of
  the link, not of every link (two units may both define an external
  function, which `Linked.WF` refuses), so it is checked, by evaluation,
  of the given units (`fnBlocksCheck`).

`startupOK_of_noStatics` is the `StartupOK` half: with no object
definitions there is no static initialiser to be undefined, in any
memory.

`InitMem` is satisfiable for the fixture units (`Examples/StartupFixtures.lean`),
so neither statement is vacuous.
-/

namespace LffiBridge.Startup

open VerifiedCC.C VerifiedCC.Proof.CallSpec LffiBridge.Logic

/-! ## `StartupOK` -/

/-- **No static state**: no symbol of the link is a defined object. -/
def NoStatics (L : Linked) : Prop := ∀ s ∈ L.syms, L.objDefs s = []

/-- `NoStatics`, by evaluation. -/
def noStaticsCheck (L : Linked) : Bool := L.syms.all fun s => (L.objDefs s).isEmpty

theorem noStatics_of_check {L : Linked} (h : noStaticsCheck L = true) : NoStatics L := fun s hs =>
  List.isEmpty_iff.mp (List.all_eq_true.mp h s hs)

/-- **Startup is safe for units without statics**: in every memory, the
static initialisers are defined, since there are none. -/
theorem startupOK_of_noStatics {L : Linked} (h : NoStatics L) (m : Mem) : StartupOK L m :=
  ⟨fun s hs d hd => (by rw [h s hs] at hd; cases hd), fun s hs d hd => (by rw [h s hs] at hd; cases hd)⟩

/-! ## `StartupEstablishes` -/

/-- **The function blocks the link resolves, by evaluation**: for every
unit `u` and every function `f` it has, if `funDefIn u f.symbol` finds a
definition and the unit resolves `f.symbol` to a block `b`, then `b` is a
symbol's block (`L.syms[b]?`), the symbol is named `f.symbol`, it has
exactly one definition, in unit `u`, and it is declared as no object. -/
def fnBlocksCheck (L : Linked) : Bool :=
  (List.range L.units.length).all fun u => match L.units[u]? with
    | some P => P.functions.toList.all fun f => match L.funDefIn u f.symbol with
      | some _ => match L.resolve u f.symbol with
        | some b => match L.syms[b]? with
          | some s => s.name == f.symbol && (match L.funDefs s with
              | [(u', _, _)] => u' == u
              | _ => false) && (L.objDecls s).isEmpty
          | none => false
        | none => true
      | none => true
    | none => true

theorem fnBlocksCheck_spec {L : Linked} (h : fnBlocksCheck L = true) {u : Nat} {name : String} {b : BlockId}
    {d : LeanCFrontend.Ast.FunctionDecl} {body : LeanCFrontend.Ast.FunctionBody}
    (hr : L.resolve u name = some b) (hd : L.funDefIn u name = some (d, body)) :
    ∃ s, L.syms[b]? = some s ∧ s.name = name ∧ (∃ d' body', L.funDefs s = [(u, d', body')]) ∧ L.objDecls s = [] := by
  unfold Linked.funDefIn at hd
  cases hP : L.units[u]? with
  | none => rw [hP] at hd; cases hd
  | some P =>
    rw [hP] at hd
    simp only at hd
    cases hf : P.functions.toList.find? (·.symbol == name) with
    | none => rw [hf] at hd; cases hd
    | some f =>
      rw [hf] at hd
      simp only at hd
      have hsym : f.symbol = name := by simpa using List.find?_some hf
      have hmem := List.mem_of_find?_eq_some hf
      have hu : u < L.units.length := (List.getElem?_eq_some_iff.mp hP).1
      have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
      rw [hP] at h1
      have h2 := List.all_eq_true.mp h1 f hmem
      subst hsym
      have hdi : L.funDefIn u f.symbol = some (d, body) := by
        unfold Linked.funDefIn; simp only [hP, hf]; exact hd
      rw [hdi, hr] at h2
      simp only at h2
      cases hs : L.syms[b]? with
      | none => rw [hs] at h2; cases h2
      | some s =>
        rw [hs] at h2
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
        obtain ⟨⟨hn, hdefs⟩, ho⟩ := h2
        refine ⟨s, rfl, hn, ?_, ho⟩
        revert hdefs
        match L.funDefs s with
        | [(u', d', body')] => intro e; simp only [beq_iff_eq] at e; subst e; exact ⟨d', body', rfl⟩
        | [] => intro e; cases e
        | _ :: _ :: _ => intro e; cases e

/-- **A startup memory has the units' function blocks** (`FnBlocks`), for
units that pass `fnBlocksCheck`. -/
theorem fnBlocks_of_initMem {L : Linked} (h : fnBlocksCheck L = true) {m : Mem} (hm : InitMem L m) :
    FnBlocks L m := by
  intro u name b d body hr hd
  obtain ⟨s, hs, hn, ⟨d', body', hdefs⟩, ho⟩ := fnBlocksCheck_spec h hr hd
  obtain ⟨blk, hb, hi, hal, -, -⟩ := hm.blocks b s hs
  refine ⟨blk, hb, hal, ?_⟩
  cases hi with
  | fnUnit hf hk =>
    rw [hdefs] at hf
    cases hf
    rw [hk, hn]
  | fnEnv _ hf => rw [hdefs] at hf; cases hf
  | objUnit hd' => unfold Linked.objDefs at hd'; rw [ho] at hd'; cases hd'
  | objEnv hd' => rw [ho] at hd'; cases hd'

/-- A startup memory records no placement constraint. -/
theorem consBelow_of_initMem {L : Linked} {m : Mem} (hm : InitMem L m) : ConsBelow m := by
  intro c hc
  rw [hm.constraints] at hc
  cases hc

/-- **Startup establishes the interim invariant** (`EnvClosed ∧
ConsBelowFn L`, the invariant of `LeanCImplementsFrom (ConsBelowFn L)`),
for units that pass `fnBlocksCheck`. `StartupOK` is not used. -/
theorem startupEstablishes_consBelowFn {L : Linked} (h : fnBlocksCheck L = true) :
    StartupEstablishes L (fun m => m.EnvClosed ∧ ConsBelowFn L m) := fun m hm hok =>
  ⟨startupEstablishes_envClosed L m hm hok, consBelow_of_initMem hm, fnBlocks_of_initMem h hm⟩

/-- **Startup establishes `EnvClosed ∧ ConsBelow`**, the invariant of
`LeanCImplementsFrom ConsBelow`, for any units. -/
theorem startupEstablishes_consBelow (L : Linked) :
    StartupEstablishes L (fun m => m.EnvClosed ∧ ConsBelow m) := fun m hm hok =>
  ⟨startupEstablishes_envClosed L m hm hok, consBelow_of_initMem hm⟩

/-! ## The statement for units -/

/-- **The startup obligations of a unit list, for the invariant `Inv`**
(PLAN.md: `StartupOK` and, separately, `StartupEstablishes`), at the
units' post-intake link: every memory has defined static initialisers,
and every startup memory with them satisfies `EnvClosed ∧ Inv`, the
invariant `LeanCImplementsFrom Inv` assumes and keeps. -/
def LeanStartup (Inv : Mem → Prop) (units : List LeanCFrontend.Embed.Included) : Prop :=
  (∀ m, StartupOK (LeanFFI.linkOf units) m) ∧
    StartupEstablishes (LeanFFI.linkOf units) (fun m => m.EnvClosed ∧ Inv m)

/-- **The startup lemma for units without statics**: units with no object
definitions that pass `fnBlocksCheck` meet both startup obligations for
the interim invariant `ConsBelowFn`. Both checks are by evaluation. -/
theorem leanStartup_of_checks {units : List LeanCFrontend.Embed.Included}
    (hs : noStaticsCheck (LeanFFI.linkOf units) = true) (hf : fnBlocksCheck (LeanFFI.linkOf units) = true) :
    LeanStartup (ConsBelowFn (LeanFFI.linkOf units)) units :=
  ⟨startupOK_of_noStatics (noStatics_of_check hs), startupEstablishes_consBelowFn hf⟩

end LffiBridge.Startup
