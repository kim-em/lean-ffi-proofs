/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Statement

/-!
# Transport: one admitted environment for several symbols

PLAN.md, *One admitted environment per image*: a theorem with
`others := []` admits only its own symbol, but Lean may call another
verified symbol first. `LeanCImplements.transport` moves a theorem to
any admitted list that contains it; it needs only that every other
admitted symbol has a theorem over the same units and the same `Inv`
(each theorem is stated over every waiting state satisfying `Inv`, not
just the state after startup, so no theorem depends on which admitted
symbol ran before).

`LeanImplementsAdmittedFrom Inv units admitted` is the statement for the
admitted list: every symbol of `admitted` is defined once and implements
its spec in the one environment `LeanEnv area admitted`, under the one
invariant `EnvClosed ∧ Inv`. `transport` gives one symbol's part from its
own theorem, `transport_all` the whole statement from one theorem per
admitted symbol.

**At lvcc 00d3b2ff transport is definitional.** `LeanEnv area admitted`
does not read `admitted` (`Statement.lean`, deviation 3: `EnvSpec.topLevel`
sees no memory, lvcc #237, so the top-level caller is `True`). Once the
gate restricts the top-level caller to the admitted symbols, `LeanEnv area
admitted` admits more top-level calls than `LeanEnv area [(sym, spec)]`,
and `transport` needs an lvcc fact that `CImplementsFrom` reads the
top-level contract only through its entry's `ContractOK`: during an
invocation every environment response is judged by a pending call's or
`asm` block's contract (`ContractOK`, `VerifiedCCSpec/C/Step.lean:399`),
never by `topLevel`, which judges responses only at `.wait []`, after the
invocation's `retOut`. Neither the pin nor lvcc main has it.
-/

namespace LeanFFI

open LeanCFrontend VerifiedCC.C

/-- **The statement for an admitted list**, relative to `Inv`: the units'
intake rejects nothing, their frozen programs are well typed, and every
admitted symbol is defined once and,
for every admissible area, implements its spec in the environment that
admits the whole list, under the one invariant `EnvClosed ∧ Inv`. -/
def LeanImplementsAdmittedFrom (Inv : Mem → Prop) (units : List Embed.Included)
    (admitted : List (String × LeanFnSpec)) : Prop :=
  (∀ u ∈ units, (intake u).2 = #[]) ∧
    (∀ u ∈ units, Check.WellTyped Target.x86_64_linux u.elaborated.program) ∧
    ∀ p ∈ admitted, Defined (linkOf units) p.1 ∧
    ∀ area, AreaAdmissible units area →
      CImplementsFrom (linkOf units) (LeanEnv area admitted) (fun m => m.EnvClosed ∧ Inv m) ⟨none, p.1⟩
        p.2.toCSpec

set_option linter.unusedVariables false in
/-- **Transport**: a theorem for `sym` holds in the environment of every
admitted list that contains `(sym, spec)`, for every admissible area. -/
theorem LeanCImplementsFrom.transport {Inv : Mem → Prop} {units : List Embed.Included} {sym : String}
    {spec : LeanFnSpec} (h : LeanCImplementsFrom Inv units sym spec) {admitted : List (String × LeanFnSpec)}
    (hmem : (sym, spec) ∈ admitted) :
    ∀ area, AreaAdmissible units area →
      CImplementsFrom (linkOf units) (LeanEnv area admitted) (fun m => m.EnvClosed ∧ Inv m) ⟨none, sym⟩
        spec.toCSpec :=
  h.2.2.2

set_option linter.unusedVariables false in
/-- `transport`, for `LeanCImplements` (the invariant `EnvClosed`). -/
theorem LeanCImplements.transport {units : List Embed.Included} {sym : String} {spec : LeanFnSpec}
    (h : LeanCImplements units sym spec) {admitted : List (String × LeanFnSpec)} (hmem : (sym, spec) ∈ admitted) :
    ∀ area, AreaAdmissible units area → CImplements (linkOf units) (LeanEnv area admitted) ⟨none, sym⟩ spec.toCSpec :=
  h.2.2.2

/-- **`LeanCImplements` is `LeanCImplementsFrom` with the trivial
invariant**, up to the invariant's form (`EnvClosed ∧ True`). -/
theorem LeanCImplements.toFrom {units : List Embed.Included} {sym : String} {spec : LeanFnSpec}
    (h : LeanCImplements units sym spec) : LeanCImplementsFrom (fun _ => True) units sym spec := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun area ha => ?_⟩
  have hc := h.2.2.2 area ha
  intro stk m log fa args ops hs hw hi hsym hok hpre hadm
  obtain ⟨ht, hk⟩ := hc stk m log fa args ops hs hw (fun m₁ h₁ => (hi m₁ h₁).1) hsym hok hpre hadm
  exact ⟨ht, ⟨fun t ev c stk' m' h₁ h₂ h₃ h₄ => ⟨hk.yield t ev c stk' m' h₁ h₂ h₃ h₄, trivial⟩,
    fun t r sn c stk' m' h₁ h₂ h₃ => ⟨hk.ret t r sn c stk' m' h₁ h₂ h₃, trivial⟩⟩⟩

/-- **The statement for an admitted list, from one theorem per admitted
symbol** over the same units and the same `Inv` (the units' intake and
typing conjuncts from one of them, or directly when `admitted` is empty). -/
theorem LeanImplementsAdmittedFrom.of_each {Inv : Mem → Prop} {units : List Embed.Included}
    {admitted : List (String × LeanFnSpec)} (hu : ∀ u ∈ units, (intake u).2 = #[])
    (ht : ∀ u ∈ units, Check.WellTyped Target.x86_64_linux u.elaborated.program)
    (h : ∀ p ∈ admitted, LeanCImplementsFrom Inv units p.1 p.2) : LeanImplementsAdmittedFrom Inv units admitted :=
  ⟨hu, ht, fun p hp => ⟨(h p hp).2.1, (h p hp).transport hp⟩⟩

end LeanFFI
