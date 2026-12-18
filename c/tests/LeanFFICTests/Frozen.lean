/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC

/-!
# The frozen ASTs

The units `include_c` froze (PLAN.md, milestone 1; the `lean.h` smoke
test) hold what their C files define and what `lean.h` declares: each
fixture defines exactly its symbol with external linkage (no other
function or object, tentative definitions included), with its `uint64_t`
prototype and a body; each unit has `lean.h`'s prototypes of the runtime
functions of the contract table (PLAN.md, *Runtime contracts*), with the
types stated here and no definition, and its inline read accessors, with
bodies; no unit gave a warning; all three read the same `lean.h`; and
`lean.h`'s unit has the frontend's minimal `<math.h>` (below).

Each is a theorem about the frozen literal, decided by kernel reduction
(`decide +kernel`; lean-c-frontend docs/INTERFACE.md, *Proofs by
reduction*), with no `native_decide` and so no axiom beyond the standard
ones (`checks/CheckAxiomsC.lean`). A property that fails and one that does
not reduce fail the build alike, with the kernel's "application type
mismatch" or `decide`'s "failed to reduce". The units are
`noncomputable`, so `#eval` cannot tell which: `#reduce` the Boolean (with
`set_option maxRecDepth 100000 in`), which gives `false` for a false
property, and a stuck term for one that does not reduce. Types and declarations are compared by their parts: the derived
`BEq` of expressions and statements, and so of whole functions, is
`partial` and does not reduce.
-/

namespace LeanFFICTests.Frozen

open LeanCFrontend LeanFFIC LeanFFIC.Frozen LeanFFIC.Fixtures

/-- An unqualified type, written without a typedef name. -/
def plain (t : Ast.CType) : Ast.QualType := .mk t {} none

/-- `void`. -/
def voidT : Ast.QualType := plain .void

/-- A prototype (`prototyped`, not variadic). -/
def proto (ret : Ast.QualType) (params : List Ast.QualType) : Ast.FunType :=
  .mk ret params false true

/-- The runtime functions of PLAN.md's contract table that `lean.h`
declares (`mi_free` through `mimalloc.h`), which a unit including it
declares and does not define, with their prototypes as the rc1 headers
write them, given `lean_object`, the type the typedef name denotes:
- lean.h:534, `lean_object * lean_alloc_small_object_core(unsigned sz)`;
- lean.h:621, `lean_object * lean_alloc_object(size_t sz)`;
- lean.h:522, `void lean_inc_heartbeat(void)`;
- lean.h:454, `void lean_internal_panic_out_of_memory(void)` (noreturn);
- lean.h:622, `void lean_free_object(lean_object * o)`;
- lean.h:746, `void lean_dec_ref_cold(lean_object * o)`;
- lean.h:832, `void lean_mark_persistent(lean_object * o)`;
- mimalloc.h:115, `void mi_free(void* p)`. -/
def runtimePrototypes (obj : Ast.QualType) : List (String × Ast.FunType) :=
  let objPtr := plain (.pointer obj)
  [("lean_alloc_small_object_core", proto objPtr [plain (.int .uint)]),
   ("lean_alloc_object", proto objPtr [.mk (.int .ulong) {} (some "size_t")]),
   ("lean_inc_heartbeat", proto voidT []),
   ("lean_internal_panic_out_of_memory", proto voidT []),
   ("lean_free_object", proto voidT [objPtr]),
   ("lean_dec_ref_cold", proto voidT [objPtr]),
   ("lean_mark_persistent", proto voidT [objPtr]),
   ("mi_free", proto voidT [plain (.pointer voidT)])]

/-- `lean_object` in the unit, written through its typedef name, when that
name denotes, unqualified, an untagged complete 8-byte structure
(lean.h:188-193: `m_rc`, then the 16-, 8- and 8-bit fields). -/
def leanObject? (u : Embed.Included) : Option Ast.QualType :=
  match typedef? u "lean_object" with
  | some (.mk (.composite id) q _) =>
    match u.elaborated.program.composites.toList[id]? with
    | some c =>
      if c.tag.isNone && !c.isUnion && c.complete && c.size == 8 && q == {} then
        some (.mk (.composite id) {} (some "lean_object"))
      else none
    | none => none
  | _ => none

/-- The read accessors the `lean.h` specification library starts with
(PLAN.md, *The `lean.h` specification library*). -/
def readAccessors : List String :=
  ["lean_is_scalar", "lean_unbox", "lean_sarray_size", "lean_sarray_cptr",
   "lean_string_size", "lean_array_get_core", "lean_ctor_get"]

/-- The unit's record has the primary file `primary` (`src/<file>`) and
starts with its read. -/
def readsPrimaryFirst (u : Embed.Included) (primary : String) : Bool :=
  u.record.main == primary &&
    u.record.events.toList.head?.any fun | .read p (some _) => p == primary | _ => false

/-- The unit declares each function of `runtimePrototypes`, with its
prototype over the unit's `lean_object` and no definition, and
`lean_internal_panic_out_of_memory` is `noreturn`. -/
def declaresRuntime (u : Embed.Included) : Bool :=
  match leanObject? u with
  | some obj =>
    (runtimePrototypes obj).all (fun (n, ty) => declaresOnly u n ty) &&
      (function? u "lean_internal_panic_out_of_memory").any (·.noreturn)
  | none => false

/-- The unit defines each read accessor `static inline`, with a body. -/
def definesReadAccessors (u : Embed.Included) : Bool :=
  readAccessors.all (definesStaticInline u)

/-- The logical path of `lean.h` in the records. -/
def leanHPath : String := "lean/lean/lean.h"

/-! ## `fnv1a.c` -/

theorem fnv1a_quiet : quiet Fnv1a.unit = true := by decide +kernel

theorem fnv1a_primary : readsPrimaryFirst Fnv1a.unit "src/fnv1a.c" = true := by
  decide +kernel

theorem fnv1a_runtime : declaresRuntime Fnv1a.unit = true := by decide +kernel

theorem fnv1a_accessors : definesReadAccessors Fnv1a.unit = true := by decide +kernel

theorem fnv1a_external : externalDefinitions Fnv1a.unit = [Fnv1a.symbol] := by
  decide +kernel

/-- `uint64_t lffi_fnv1a_word(uint64_t)`, with a body. -/
theorem fnv1a_defines : definesExternal Fnv1a.unit Fnv1a.symbol (uint64Fn 1) = true := by
  decide +kernel

/-! ## `siphash13.c` -/

theorem siphash_quiet : quiet SipHash.unit = true := by decide +kernel

theorem siphash_primary : readsPrimaryFirst SipHash.unit "src/siphash13.c" = true := by
  decide +kernel

theorem siphash_runtime : declaresRuntime SipHash.unit = true := by decide +kernel

theorem siphash_accessors : definesReadAccessors SipHash.unit = true := by decide +kernel

theorem siphash_external : externalDefinitions SipHash.unit = [SipHash.symbol] := by
  decide +kernel

/-- `uint64_t lffi_siphash13(uint64_t, uint64_t, uint64_t)`, with a body. -/
theorem siphash_defines :
    definesExternal SipHash.unit SipHash.symbol (uint64Fn 3) = true := by
  decide +kernel

/-- `lffi_rotl` is a `static` definition. -/
theorem siphash_rotl :
    (function? SipHash.unit "lffi_rotl").any
      (fun f => f.linkage == .internal && f.body.isSome) = true := by
  decide +kernel

/-! ## `lean_h.c` -/

theorem leanH_quiet : quiet leanH = true := by decide +kernel

theorem leanH_primary : readsPrimaryFirst leanH "src/lean_h.c" = true := by decide +kernel

theorem leanH_runtime : declaresRuntime leanH = true := by decide +kernel

theorem leanH_accessors : definesReadAccessors leanH = true := by decide +kernel

theorem leanH_external : externalDefinitions leanH = [] := by decide +kernel

/-! ## The minimal `math.h`

The manifest's `"minimalMath":true` (lean-c-frontend #299; PLAN.md,
*Header profile*): the frontend's `<math.h>` defines `isnan` and `signbit`
alone, as helpers that read the bits, with no pragma and no builtin, and
leaves glibc's definitions of the other macros. So the frontend's helpers in
`lean.h`'s unit have those six names (which the default wrapper uses too;
that their bodies are the minimal ones is the records' hash of
`frontend/math.h`), each with a body, and none of the default wrapper's
other helpers (`fpclassify`, `isinf`, `isfinite`, the comparisons), whose
bodies begin with `#pragma STDC FENV_ROUND FE_DYNAMIC` and `FENV_ACCESS
ON`; no pragma is the statement of a function body's outermost block, and
the unit's pragmas outside function bodies are the two below, neither a
`STDC` pragma. -/

/-- The frontend's `<math.h>` helpers the unit declares: its functions
named `__lean_cfront_...`. -/
def mathHelpers (u : Embed.Included) : List String :=
  (u.elaborated.program.functions.toList.filter
    (·.name.startsWith "__lean_cfront_")).map (·.name)

/-- No function of the unit has a pragma among the statements of its
body's outermost block, where `FENV_ACCESS` and `FENV_ROUND` apply to the
whole body. -/
def noOuterBodyPragma (u : Embed.Included) : Bool :=
  u.elaborated.program.functions.toList.all fun f =>
    match f.body with
    | some { body := .block _ ss, .. } => ss.toList.all fun | .pragma _ => false | _ => true
    | _ => true

theorem leanH_mathHelpers :
    mathHelpers leanH = ["__lean_cfront_isnanf", "__lean_cfront_isnan",
      "__lean_cfront_signbitf", "__lean_cfront_signbit", "__lean_cfront_isnanl",
      "__lean_cfront_signbitl"] := by
  decide +kernel

theorem leanH_mathHelpers_defined :
    (mathHelpers leanH).all (fun n => (function? leanH n).any (·.body.isSome)) = true := by
  decide +kernel

theorem leanH_noOuterBodyPragma : noOuterBodyPragma leanH = true := by decide +kernel

/-- The unit's pragmas outside function bodies: the toolchain's Clang
`<stdatomic.h>`'s deprecation of `ATOMIC_VAR_INIT` (its line 62) and
lean.h:3930's `GCC diagnostic` (the frontend does not define `__clang__`);
no `STDC` pragma. -/
theorem leanH_filePragmas :
    leanH.elaborated.program.pragmas.toList.map (·.text) =
      ["clang deprecated(ATOMIC_VAR_INIT)", "GCC diagnostic ignored \"-Wunused-parameter\""] := by
  decide +kernel

/-! ## One `lean.h` -/

/-- The three units read `lean.h`, the same file by its hash. -/
theorem same_leanH :
    (readHash? leanH leanHPath).isSome = true ∧
      readHash? Fnv1a.unit leanHPath = readHash? leanH leanHPath ∧
      readHash? SipHash.unit leanHPath = readHash? leanH leanHPath := by
  decide +kernel

end LeanFFICTests.Frozen
