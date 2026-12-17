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
bodies; no unit gave a warning; and all three read the same `lean.h`.

Each check throws, failing the build, when it does not hold.
-/

namespace LeanFFICTests.Frozen

open Lean Meta LeanCFrontend LeanFFIC LeanFFIC.Frozen LeanFFIC.Fixtures

/-- The value of the frozen literal `n`, evaluated. -/
unsafe def evalFrozen (n : Name) : MetaM Embed.Included := do
  let some c := (← getEnv).find? n | throwError "no constant {n}"
  let some v := c.value? | throwError "{n} has no value"
  evalExpr Embed.Included (mkConst ``Embed.Included) v

/-- Fail unless `b`. -/
def expect (b : Bool) (what : MessageData) : MetaM Unit :=
  unless b do throwError m!"frozen-ast check failed: {what}"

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

/-- `lean_object` in the unit: the typedef name of an untagged 8-byte
structure (lean.h:188-193: `m_rc`, then the 16-, 8- and 8-bit fields). -/
def leanObject (u : Embed.Included) (file : String) : MetaM Ast.QualType := do
  let some t := typedef? u "lean_object" | throwError m!"{file}: no typedef lean_object"
  let .mk (.composite id) q _ := t | throwError m!"{file}: lean_object is not a structure"
  let some c := u.elaborated.program.composites[id]? | throwError m!"{file}: no composite {id}"
  expect (c.tag.isNone && !c.isUnion && c.complete && c.size == 8 && q == {})
    m!"{file}: lean_object is not an untagged complete 8-byte structure"
  return .mk (.composite id) {} (some "lean_object")

/-- The read accessors the `lean.h` specification library starts with
(PLAN.md, *The `lean.h` specification library*). -/
def readAccessors : List String :=
  ["lean_is_scalar", "lean_unbox", "lean_sarray_size", "lean_sarray_cptr",
   "lean_string_size", "lean_array_get_core", "lean_ctor_get"]

/-- What every unit that includes `lean.h` holds: no diagnostic, the
primary file `src/<file>` read first, `lean.h` read, the runtime
prototypes and the read accessors. Returns `lean.h`'s hash. -/
def checkLeanH (u : Embed.Included) (file : String) : MetaM String := do
  expect (quiet u) m!"{file}: {u.elaborated.diagnostics.size} diagnostics"
  expect (u.record.main == s!"src/{file}") m!"{file}: the record's primary file is {u.record.main}"
  expect (u.record.events[0]?.any fun | .read p (some _) => p == s!"src/{file}" | _ => false)
    m!"{file}: the record does not start with the primary file's read"
  for (n, ty) in runtimePrototypes (← leanObject u file) do
    expect (declaresOnly u n ty) m!"{file}: {n} is not declared, with its prototype, without a definition"
  let some panic := function? u "lean_internal_panic_out_of_memory" | throwError "no panic"
  expect panic.noreturn m!"{file}: lean_internal_panic_out_of_memory is not noreturn"
  for n in readAccessors do
    expect (definesStaticInline u n) m!"{file}: {n} is not a static inline definition"
  let some h := readHash? u "lean/lean/lean.h" | throwError m!"{file}: lean.h not read"
  return h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
#eval show MetaM Unit from do
  let fnv ← unsafe evalFrozen ``Fnv1a.unit
  let hFnv ← checkLeanH fnv "fnv1a.c"
  expect (externalDefinitions fnv == [Fnv1a.symbol])
    m!"fnv1a.c: external definitions {externalDefinitions fnv}"
  expect (definesExternal fnv Fnv1a.symbol (uint64Fn 1))
    m!"fnv1a.c: {Fnv1a.symbol} is not `uint64_t (uint64_t)` with a body"
  let sip ← unsafe evalFrozen ``SipHash.unit
  let hSip ← checkLeanH sip "siphash13.c"
  expect (externalDefinitions sip == [SipHash.symbol])
    m!"siphash13.c: external definitions {externalDefinitions sip}"
  expect (definesExternal sip SipHash.symbol (uint64Fn 3))
    m!"siphash13.c: {SipHash.symbol} is not `uint64_t (uint64_t, uint64_t, uint64_t)` with a body"
  expect ((function? sip "lffi_rotl").any fun f => f.linkage == .internal && f.body.isSome)
    m!"siphash13.c: lffi_rotl is not a static definition"
  let lh ← unsafe evalFrozen ``LeanFFIC.leanH
  let hLh ← checkLeanH lh "lean_h.c"
  expect (externalDefinitions lh == []) m!"lean_h.c: external definitions {externalDefinitions lh}"
  expect (hFnv == hSip && hSip == hLh) m!"the units read different lean.h files"
  logInfo m!"frozen-ast: 3 units checked, lean.h {hLh}"

end LeanFFICTests.Frozen
