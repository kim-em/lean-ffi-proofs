/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Link
import LffiBridge.Examples.Fnv1aStatement
import LffiBridge.Examples.SipHashStatement

/-!
# `link` for the fixtures

The fixture proofs are parametric in the link (`fnv_impl_at_fn`,
`sip_impl_at`: any units and profiles, given the declarations of the
symbol and, for SipHash, of its internal callee), so adding units keeps
their statements, with the area quantifier:
* `lffi_fnv1a_word_link`: FNV-1a's unit at any position of a unit list
  whose other units declare no external `lffi_fnv1a_word`;
* `lffi_siphash13_link`: SipHash-1-3's unit first in a unit list whose
  other units declare no external `lffi_siphash13` (its body proofs fix
  the unit index 0 of its internal callee `lffi_rotl`);
* `sip_fnv_fnv`, `sip_fnv_sip`: both fixtures linked, each under the one
  invariant `ConsBelowFn (linkOf [SipHash.unit, Fnv1a.unit])`, which
  startup establishes (`Examples/StartupFixtures.lean`,
  `both'_leanStartup`).

The other units need no proof of their own (only the statement's intake
and typing conjuncts): the fixture bodies never call them. PLAN.md's condition that
the units neither call nor reach each other's symbols is not needed for
these statements either: they are about calls in from the environment,
and the fixture bodies make no external references.
-/

namespace LffiBridge.Examples.Link

open LeanCFrontend LeanFFI VerifiedCC.C LffiBridge.Logic

/-! ## FNV-1a -/

theorem fnv_decls (pre post : List Embed.Included) (hn : noExtFn (pre ++ post) "lffi_fnv1a_word" = true) :
    (linkOf (pre ++ Fnv1a.unit :: post)).funDecls Fnv1a.fSym =
      [(pre.length, (intake Fnv1a.unit).1.functions[0]!)] := by
  rw [Fnv1a.fSym, funDecls_none, linkOf_units, List.map_append, List.map_cons]
  have h := extFns_nil_of_noExtFn hn
  rw [List.map_append] at h
  rw [flatMap_zipIdx_split h 0, Nat.zero_add, List.length_map]
  rfl

/-- **`lffi_fnv1a_word` implements `fnv1aWord` in every unit list that
contains FNV-1a's unit and declares no other external `lffi_fnv1a_word`**,
relative to `ConsBelowFn` of that list's link. -/
theorem lffi_fnv1a_word_link (pre post : List Embed.Included) (hi : ∀ u ∈ pre ++ post, (intake u).2 = #[])
    (ht : ∀ u ∈ pre ++ post, Check.WellTyped Target.x86_64_linux u.elaborated.program)
    (hn : noExtFn (pre ++ post) "lffi_fnv1a_word" = true) :
    LeanCImplementsFrom (ConsBelowFn (linkOf (pre ++ Fnv1a.unit :: post))) (pre ++ Fnv1a.unit :: post)
      "lffi_fnv1a_word" (LeanFnSpec.of ⟨[.uint64], .uint64⟩ Fnv1a.fnv1aWord) := by
  have hdecls := fnv_decls pre post hn
  have hdefs := funDefs_of_funDecls (body := Fnv1a.fBody) hdecls rfl
  refine ⟨?_, defined_of_funDefs hdefs, ?_, fun area _ => ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hi u (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Fnv1aStatement.lffi_fnv1a_word_leanCImplementsFrom.1 _ (List.mem_singleton_self _)
      · exact hi u (List.mem_append_right _ h)
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact ht u (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Fnv1a.unit_wellTyped
      · exact ht u (List.mem_append_right _ h)
  · exact Fnv1a.fnv_impl_at_fn _ _ _ _ (fun ent w _ hargs mf tr => Fnv1aStatement.of_fnv_post ent w hargs mf tr)
      ((intake Fnv1a.unit).1.functions[0]!) rfl rfl rfl hdecls hdefs

/-! ## SipHash-1-3 -/

theorem sip_decls (post : List Embed.Included) (hn : noExtFn post "lffi_siphash13" = true) :
    (linkOf (SipHash.unit :: post)).funDecls SipHash.fSym = [(0, (intake SipHash.unit).1.functions[1]!)] := by
  rw [SipHash.fSym, funDecls_none, linkOf_units, List.map_cons]
  have h := extFns_nil_of_noExtFn hn
  rw [← List.nil_append (_ :: _), flatMap_zipIdx_split (pre := []) (by simpa using h) 0]
  rfl

theorem sip_units0 (post : List Embed.Included) :
    (linkOf (SipHash.unit :: post)).units[0]? = some (intake SipHash.unit).1 := by
  rw [linkOf_units]; rfl

theorem sip_rotl_mem (post : List Embed.Included) :
    (⟨some 0, "lffi_rotl"⟩ : Sym) ∈ (linkOf (SipHash.unit :: post)).syms := by
  have h := mem_syms_cons (T := Target.x86_64_linux) (Ps := post.map fun u => (intake u).1)
    (pr := (linkOf (SipHash.unit :: post)).profile) (s := ⟨some 0, "lffi_rotl"⟩) (P := (intake SipHash.unit).1)
    (by decide +kernel)
  have he : linkOf (SipHash.unit :: post) =
      ⟨Target.x86_64_linux, (intake SipHash.unit).1 :: post.map fun u => (intake u).1,
        (linkOf (SipHash.unit :: post)).profile⟩ := by
    rw [← linkOf_units]; rfl
  rw [he]; exact h

theorem sip_resolve (post : List Embed.Included) :
    (linkOf (SipHash.unit :: post)).resolve 0 "lffi_rotl" =
      some ((linkOf (SipHash.unit :: post)).syms.idxOf ⟨some 0, "lffi_rotl"⟩) := by
  unfold Linked.resolve
  rw [sip_units0]
  simp only
  rw [show declLinkage (intake SipHash.unit).1 "lffi_rotl" = some .internal from rfl]
  simp only [Linked.blockOf, symOf, reduceCtorEq, ite_false, sip_rotl_mem, ite_true]

theorem sip_defR (post : List Embed.Included) :
    (linkOf (SipHash.unit :: post)).funDefIn 0 "lffi_rotl" =
      some ((intake SipHash.unit).1.functions[0]!, SipHash.rBody) := by
  unfold Linked.funDefIn
  rw [sip_units0]
  rfl

/-- **`lffi_siphash13` implements `siphash13` in every unit list that
starts with SipHash-1-3's unit and declares no other external
`lffi_siphash13`**, relative to `ConsBelowFn` of that list's link. -/
theorem lffi_siphash13_link (post : List Embed.Included) (hi : ∀ u ∈ post, (intake u).2 = #[])
    (ht : ∀ u ∈ post, Check.WellTyped Target.x86_64_linux u.elaborated.program)
    (hn : noExtFn post "lffi_siphash13" = true) :
    LeanCImplementsFrom (ConsBelowFn (linkOf (SipHash.unit :: post))) (SipHash.unit :: post)
      "lffi_siphash13" (LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ SipHash.siphash13) := by
  have hdecls := sip_decls post hn
  have hdefs := funDefs_of_funDecls (body := SipHash.fBody) hdecls rfl
  refine ⟨?_, defined_of_funDefs hdefs, ?_, fun area _ => ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact SipHashStatement.lffi_siphash13_leanCImplementsFrom.1 _ (List.mem_singleton_self _)
    · exact hi u h
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact SipHash.unit_wellTyped
    · exact ht u h
  · exact SipHash.sip_impl_at _ _ _ _
      (fun ent w₀ w₁ w₂ _ hargs mf tr => SipHashStatement.of_sip_post ent w₀ w₁ w₂ hargs mf tr)
      ((intake SipHash.unit).1.functions[1]!) rfl rfl rfl hdecls hdefs (sip_resolve post) (sip_defR post)
      rfl rfl rfl

/-! ## Both fixtures, linked -/

/-- `lffi_fnv1a_word`, in the link of both fixtures. -/
theorem sip_fnv_fnv :
    LeanCImplementsFrom (ConsBelowFn (linkOf [SipHash.unit, Fnv1a.unit])) [SipHash.unit, Fnv1a.unit]
      "lffi_fnv1a_word" (LeanFnSpec.of ⟨[.uint64], .uint64⟩ Fnv1a.fnv1aWord) :=
  lffi_fnv1a_word_link [SipHash.unit] []
    (fun u hu => by
      rw [List.append_nil, List.mem_singleton] at hu
      subst hu
      exact SipHashStatement.lffi_siphash13_leanCImplementsFrom.1 _ (List.mem_singleton_self _))
    (List.forall_mem_singleton.mpr SipHash.unit_wellTyped)
    (by decide +kernel)

/-- `lffi_siphash13`, in the link of both fixtures. -/
theorem sip_fnv_sip :
    LeanCImplementsFrom (ConsBelowFn (linkOf [SipHash.unit, Fnv1a.unit])) [SipHash.unit, Fnv1a.unit]
      "lffi_siphash13" (LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ SipHash.siphash13) :=
  lffi_siphash13_link [Fnv1a.unit]
    (fun u hu => by
      rw [List.mem_singleton] at hu
      subst hu
      exact Fnv1aStatement.lffi_fnv1a_word_leanCImplementsFrom.1 _ (List.mem_singleton_self _))
    (List.forall_mem_singleton.mpr Fnv1a.unit_wellTyped)
    (by decide +kernel)

end LffiBridge.Examples.Link
