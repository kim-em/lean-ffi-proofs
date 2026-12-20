/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Transport
import LffiBridge.Examples.Link
import LffiBridge.Examples.StartupFixtures

/-!
# Both fixtures, in one admitted environment

`link` (`Examples/Link.lean`), `transport` (`Transport.lean`) and the
startup lemma (`Examples/StartupFixtures.lean`) together, for the unit
list of both fixtures: both symbols implement their specs in the one
environment that admits both, under the one invariant
`EnvClosed ∧ ConsBelowFn (linkOf units)`, which every defined startup of
the units establishes, and every startup is defined.
-/

namespace LffiBridge.Examples.FixturesImage

open LeanFFI LffiBridge.Logic LffiBridge.Startup LffiBridge.Examples

/-- The fixture units. -/
abbrev units : List LeanCFrontend.Embed.Included := [SipHash.unit, Fnv1a.unit]

/-- The admitted symbols, with their specs. -/
abbrev admitted : List (String × LeanFnSpec) :=
  [("lffi_siphash13", LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ SipHash.siphash13),
   ("lffi_fnv1a_word", LeanFnSpec.of ⟨[.uint64], .uint64⟩ Fnv1a.fnv1aWord)]

/-- **Both fixtures, admitted together, with their startup.** -/
theorem fixtures_image :
    LeanImplementsAdmittedFrom (ConsBelowFn (linkOf units)) units admitted ∧
      LeanStartup (ConsBelowFn (linkOf units)) units := by
  refine ⟨LeanImplementsAdmittedFrom.of_each Link.sip_fnv_sip.1 Link.sip_fnv_sip.2.2.1 fun p hp => ?_,
    StartupFixtures.both'_leanStartup⟩
  simp only [admitted, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Link.sip_fnv_sip
  · exact Link.sip_fnv_fnv

end LffiBridge.Examples.FixturesImage
