# lffi-bridge: the call-in bridge for lvcc

This project proves `C.CImplements` for a scalar C function from a
`VerifiedCCLogic` `Exec` proof of its body
(kim-em/lean-verified-c-compiler#729). It builds against lvcc at
`00d3b2ff` on Lean `v4.38.0-rc1`. Everything is proved from the standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`). `Axioms.lean`
prints them.

```
lake build                 # about 3 s once the dependencies are cached
lake lean Axioms.lean      # #print axioms for the results
```

## The theorems (`LffiBridge/Bridge.lean`)

```lean
theorem cImplements_of_exec {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false)
    (hf : RetFacts L (Act.start u d body) n) (hB : BodyOK L E spec u d body n) :
    CImplements L E sym spec

theorem cImplements_of_exec_ret {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {n : Nat} (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false)
    (hf : RetFacts L (Act.start u d body) n) (hB : BodyRetOK L E spec u d body n) :
    CImplements L E sym spec
```

- `RetFacts L a n` means the function is not `_Noreturn` and returns an
  integer type of `n` bytes. For a concrete link it is
  `⟨notNoreturn, _, rfl, rfl⟩`.
- `BodyOK` takes any admitted entry, for any number of parameters of any
  type: a caller stack, `MInv`/`EnvClosed` memory after the environment's
  operations, `spec.pre`, the decoding `OfAbiList`, and `BindParams`. It
  asks for an `Exec` of the body from the bound frame to `RetOK`. `RetOK`
  is a return of `.int x` whose freed memory is `MInv` and `EnvClosed`,
  and which meets `PostOf spec` at `abiInt n x`.
- `BodyRetOK` is `BodyOK` for bodies that return in the memory just after
  binding, with `k.scopes = bs`. The bridge discharges the memory
  obligations itself (`bindParams_freeAll`). This is the form a `c_exec`
  run ending in `exec_ret` gives you for a body with no locals and no
  stores.
- The environment `E` is arbitrary. The body makes no call, so no
  callback can happen.

The bridge itself handles:
- the six `CallInTotal` fields, via `Proof.CallSpec.cImplements_of_total`;
- the entry fallbacks (`callInUB`, `callInVol`, `envPlaceUB`, `envBad`,
  `asmBad`);
- the return step (`retOut`, `ToAbiRet`, `ExposeClosure`, `SnapOK`) and
  its UB alternatives;
- silent divergence and stuck states.

## Examples

- `Examples/HSeven.lean` reproves `h_seven` (SemTestsCallSpec) as
  `h_seven'` in four lines.
- `Examples/Xor.lean` covers `uint64_t lffi_xor(uint64_t x) { return x ^ 0x5555555555555555UL; }`.
  - `xor_spec_at` proves it is correct in any x86-64 link where unit 0
    holds the only declaration, with this body at any source positions.
  - `lffi_xor_spec` applies it to a hand-built link. Two `#guard`s check
    that the hand-built AST matches the in-Lean frontend parse.
- `Examples/XorIncluded.lean` takes the same function from
  `c/src/lffi_xor.c`, which includes `<stdint.h>`. The path is
  `include_c` (manifest `c/lffi.json`, record from
  `lean-cfront-embed update`), then `Slice.intake` (a `#guard` checks it
  rejects nothing), then `VerifiedCC.Main.srcOf Target.x86_64_linux`.
  `lffi_xor_included_spec` is `xor_spec_at … dXc rfl rfl rfl rfl rfl`.

## The statement layer (`LffiBridge/Statement.lean`)

A draft of milestone 1's `LeanCImplements` (PLAN.md, *The statement*;
decision 18), in namespace `LeanFFI`, written as it will go into the `c`
package once lvcc repins its frontend (lvcc #728). It needs core's
scalar `LeanRepr` and `AbiVal`, so this project now requires `../core`.

```lean
inductive LeanTy | uint8 | uint16 | uint32 | uint64 | usize | bool | float
structure LeanSig where
  args : List LeanTy
  res : LeanTy
@[reducible] def LeanSig.Fn (sig : LeanSig) : Type       -- curried: ⟨[.uint64], .uint64⟩.Fn = UInt64 → UInt64

structure LeanFnSpec where
  own : List Own × Own
  Pre : List AbiVal → LeanHeap → Prop
  Spec : List AbiVal → LeanHeap → Option AbiVal → LeanHeap → Prop
  ends : List VerifiedCC.C.Event → Prop

def LeanFnSpec.of (sig : LeanSig) (f : sig.Fn) : LeanFnSpec
def LeanFnSpec.toCSpec (s : LeanFnSpec) : VerifiedCC.C.CallSpec
def LeanEnv (area : Nat → Prop) (admitted : List (String × LeanFnSpec)) : VerifiedCC.C.EnvSpec
def LeanCImplements (units : List LeanCFrontend.Embed.Included) (sym : String) (spec : LeanFnSpec) : Prop :=
  (∀ u ∈ units, (intake u).2 = #[]) ∧ Defined (linkOf units) sym ∧
    (∀ u ∈ units, Check.WellTyped Target.x86_64_linux u.elaborated.program) ∧
    ∀ area, AreaAdmissible units area →
      VerifiedCC.C.CImplements (linkOf units) (LeanEnv area [(sym, spec)]) ⟨none, sym⟩ spec.toCSpec
```

### Argument indices, for `verified_extern`'s decoder

A binding is `LeanCImplements [u] "sym" (LeanFnSpec.of sig f)`.

| Constant | Arity | Index (`getAppArgs`, from 0) |
|---|---|---|
| `LeanFFI.LeanCImplements` | 3, all explicit, no implicits | 0 `units`, 1 `sym` (a string literal), 2 `spec` |
| `LeanFFI.LeanFnSpec.of` | 2, both explicit | 0 `sig`, 1 `f` |

So `f` is `(e.getAppArgs[2]!).getAppArgs[1]!`, the second explicit
argument of `of`, as in PLAN.md's `LeanFnSpec.of sig f`.
`Examples/XorStatement.lean` checks this shape with `run_meta` against the
proved theorem.

### What the pieces say

- `LeanTy.canon t : LeanRepr t.type` is core's built-in scalar instance.
  It is a definition, not an instance, and `of` takes no instance
  argument, so a custom `LeanRepr` cannot enter a spec built by `of`.
- `of sig f`: `own` is all `.scalar`. `Pre vs H` says the `vs` represent
  some Lean values `xs` (`LeanTy.ReprArgs`), each in its instance's domain.
  `Spec vs H r H'` says that, for every such `xs`, `r = some v` with `v`
  representing `LeanTy.Fn.apply f xs`. `ends` is `False`.
- `toCSpec s`: `pre e` holds when `e.args = vs.map AbiVal.toC` with
  `s.Pre vs .empty`. `post e r` holds when, for every such `vs`,
  `r = r'.map AbiVal.toC` with `s.Spec vs .empty r' .empty`. `ends` is
  `s.ends`, and `trap` is `False`. `AbiVal.toC` sends core's `u8`…`u64`
  to `.mk 8`…`.mk 64`, `f32`/`f64` to `.sse 32`/`.sse 64`, and `obj w` to
  `.mk 64`.
- `LeanEnv area _`: every external function gets the `noCallback`
  fallback, which forbids `callIn` responses. `imageArea` is `area` and
  `topLevel` is `True`.
- The typing conjunct is the frontend's `Check.WellTyped` of each frozen
  program, before intake, on `x86_64-linux` (PLAN.md's `FrozenUnits.typed`).
- `intake u` is `Slice.intake` of `u.elaborated.program`, with system
  headers `systemFiles u.record`. `linkOf units` is
  `Main.srcOf Target.x86_64_linux` of the post-intake programs under
  `Profile.base`.
- `of_pre` and `of_post` unfold `(of sig f).toCSpec`. `of_post` is the
  form a body proof meets: for each decoding of the arguments, give the
  representation of `f xs` that the result is.
- `of_covers` is coverage. For a signature of full domain, every entry
  whose arguments represent Lean values meets `pre`. `LeanSig.fullDom`
  proves that every milestone-1 signature has full domain.
  `abiShape_repr` is the bit-level form: every `uintN_t` and every
  `double` bit pattern, every NaN included, represents a value. That
  excludes `Bool` (a `uint8_t` 2 represents nothing) and `USize`, because
  Lean's logic leaves `System.Platform.numBits` open.

### Deviations from PLAN.md

These are interim, each tied to an lvcc issue. The module docstring has
the details.

1. **The 3-argument shape.** `cfg`, `Inv`, `reuses` and `others` are
   fixed at milestone 1's only values. `area` is quantified inside the
   definition, which folds in `LeanCImplementsAll`. The intake is a
   conjunct, which folds in `FrozenUnits.intake`, and so is `WellTyped`
   of each frozen program, which folds in `FrozenUnits.typed`. Each
   fixture unit proves it once, next to its constant (`unit_wellTyped`,
   one `decide +kernel` of the frontend's checker).
2. **Intake.** System headers are classified by a filename set read
   from the record: files found by an angle-bracket `#include`,
   `#include_next` or `#import`, other than the primary file. This
   stands in for the occurrence-keyed `systemFiles` until lvcc #731.
3. **`topLevel` is `True`**, until lvcc #237.
4. **`AreaAdmissible` is `True`.** No milestone-1 C-level proof uses
   the area.
5. **`toCSpec` reads `Pre`/`Spec` at `LeanHeap.empty`**, since
   `DecodesC` is milestone 2's.
6. **`ends` takes the invocation's trace** (`List C.Event → Prop`, as
   `C.CallSpec.ends` does), not a trace and a `ProcessEnd`.

One addition goes beyond decision 18: the conjunct `Defined (linkOf
units) sym`. Without it, a symbol the units do not define would satisfy
the statement vacuously, because lvcc's `SymAddr` premise would fail.

### The examples

- `Examples/XorStatement.lean`, `lffi_xor_leanCImplements`:
  `LeanCImplements [XorIncluded.unit] "lffi_xor" (LeanFnSpec.of ⟨[.uint64], .uint64⟩ (fun x : UInt64 => x ^^^ 0x5555555555555555))`.
  Intake and `Defined` hold by `rfl`. The rest is
  `Xor.xor_impl_at` (`xor_spec_at` generalised over the spec) with
  `of_xor_post`.
- `Examples/XorNonVacuity.lean`, `not_leanCImplements_id`: the same unit
  does not implement `fun x : UInt64 => x`. A concrete call in at 64,
  with the argument 0, in `fnMem "lffi_xor"`, meets every premise of
  `CImplements`. Its run, the call-in step then `exec_star` of
  `Xor.xor_body` then the return step, returns `0x5555…`, which `post`
  rules out.

## Recipe for another trivial scalar function

1. **Make the unit.** Add `c/src/foo.c` and run
   `lean-cfront-embed update --sysroot $(lean --print-prefix) c/lffi.json foo.c`.
   Then write `def unit := include_c "foo.c" using "../../c/lffi.json"`
   and build `srcOf Target.x86_64_linux [(opts, (intake _ unit…program).1)]`.
2. **State the spec.** Write a `CallSpec` whose `post e r _ _` relates
   `e.args` (ABI values, `.mk (8*size) bits`) to `r = some (.mk …)`, and
   set `ends`/`trap` to `False`.
3. **Apply the bridge.**
   `refine cImplements_of_exec_ret (u := 0) (body := …) (n := size) hdefs rfl ⟨hnr, _, rfl, rfl⟩ ?_`.
   `hdefs` and `funDecls` hold by `rfl`, even for the included unit.
   The lemma that something is not `_Noreturn` follows from `funDecls` (see `xor_spec_at`).
4. **Intro and decode the arguments.**
   `intro stk m log fa args ops m₁ m₂ vs a' m₃ bs _ _ _ _ _ hd hb`, then
   `change OfAbiList _ _ _ m₁ [types] args m₂ vs at hd`. Case on `hd`
   once per parameter, keep the integer case, and `cases` the size
   equation.
5. **Bind the parameters.** Run
   `change BindParams _ _ m₁ [params] _ a' m₃ bs at hb; cases hb`.
   Close `consFlt` by type. For `cons`, `cases` the size and access
   equations, then use `cellAt_alloc` with `initialise_cell_inv` and
   `subst` to get `m₃ = storeMem (alloc …) b n v`.
6. **Compute the values.** `cellVal_storeMem'` gives the cell value.
   `readVal_eq` gives the read of the parameter, and
   `simp only [pureVal, …]; rw [h]; rfl` gives the returned expression.
7. **Run the body.** Rewrite the body to its statement and run `c_exec`.
   Close the goal with `.done ⟨_, _, rfl, rfl, fun _ => ⟨…, rfl, ?_⟩⟩`
   and `valOf_eq`. Prove the bit-level identity as a separate lemma over
   `BitVec 64`, because the decoded width is
   `8 * (T.intLayout k).size`, which only reduces by defeq.

`xor_spec_at` is the template. A consumer such as `verified_extern`
generating one of these per binding can reuse steps 3 to 7 unchanged for
each parameter list. Only the value lemma (step 6) and the bit identity
depend on the body.

## Compound assignment and `do` (`LffiBridge/Logic/`)

`Compound.lean` proves `exec_compound`: a compound assignment
`x op= e` to an integer variable, with `e` pure, evaluates to the
converted result and stores it (`Red.compound` is a primitive
read-modify-write, so it is proved directly, not desugared). `Rules.lean`
gives the statement rules, each with an `_auto` form that `lffi_exec`
applies:

- `exec_compoundStmt`, `exec_nullForCompound`: `x op= e;` as a statement
  and as a `for` step;
- `exec_do` (enter the body), `exec_nullDo` (the test at the end of a
  pass, split on its value), `exec_nullDo_zero` (`do { … } while (0)`
  runs once), and `exec_loopDo inv μ` (a `do` loop cut at its `do`, as
  `exec_loopStmt` cuts a `while`).

`Tactic.lean` defines `lffi_exec`: `c_exec` with these rules, and
`lffi_exec using loop "do" (inv := I) (variant := μ)`.
`Examples/DoWhileTest.lean` tests it on `do ; while (0);`.

## Bodies with locals: the room obstruction (`BridgeInv.lean`, `Logic/Locals.lean`)

At lvcc `00d3b2ff`, `CImplements` is not provable for any body that
declares a local: it quantifies over every `MInv`, `EnvClosed` memory
(`CImplements` is `CImplementsFrom … Mem.EnvClosed`,
VerifiedCCSpec/C/CallSpec.lean:399, 435). `MInv` (MInv.lean:31) does not
bound the placement constraints, and `Consistent` (Mem.lean:409) checks
them for every recorded pair. A constraint naming a block not yet
allocated (block `next + 1` at the address of a live block) leaves room
for the parameter's block (a failed `BindParams` would be excused) but
none for the local's: `AllocLocals` (Step.lean:562) then fails, which is
`Step.blockUB` (Step.lean:1375), undefined, and `CallInTotal.safe`
(CallSpec.lean:302ff) does not excuse it. `Examples/NoRoom.lean` builds
such a memory and proves all of this (`badMem_summary`).

The fix used here is an invariant: `ConsBelow m`, every constraint is
about blocks below `m.next` (lvcc's `sample-theorems-fib` branch uses the
same `ConsBelow`/`PtrBelow`). With it, `room_alloc` gives room for any
block that fits, and `ConsBelow` is kept by allocation, stores and frees.
`cImplementsFrom_of_exec` is the bridge for
`CImplementsFrom L E (fun m => m.EnvClosed ∧ Inv m)`, from `BodyOKIn`
(`BodyOK` with `Inv` at entry, reaching `RetIn`, which allows the
activation the locals were bound into). `Statement.lean` has the
matching `LeanCImplementsFrom Inv units sym spec`.

## FNV-1a (`Examples/Fnv1a*.lean`)

```lean
theorem lffi_fnv1a_word_leanCImplementsFrom :
    LeanCImplementsFrom LffiBridge.Logic.ConsBelow [Fnv1a.unit] "lffi_fnv1a_word"
      (LeanFnSpec.of ⟨[.uint64], .uint64⟩ fnv1aWord)
```

- `Fnv1a.lean` copies `LeanFFIC.Fixtures.Fnv1a` (`fnv1aWord`) and takes the
  unit from `c/src/fnv1a_stdint.c` with `include_c`. That file is the
  fixture `c/csrc/src/fnv1a.c` (copied unchanged as `c/src/fnv1a.c`),
  with `<stdint.h>` for `<lean/lean.h>`; the function is the same text.
  `#guard`s check the hand-written AST against the frontend's.
- `Fnv1aBody.lean`, `fnv_body`: from any entry, the body returns
  `fnv1aWord w`. The `for` loop is cut with the invariant
  `∃ j ≤ 8, m = storeMem (storeMem M₀ h 8 (hashAt w j)) i 4 j` and the
  variant `8 - i`.
- `Fnv1aStatement.lean`: the statement. Intake is checked by
  `decide +kernel`.

**Why not the lean.h unit.** `c/lean.json` (with a machine-local
`c/lean.local.json` giving the `usr` root, for example
`{"format":"cfrontend/roots","version":1,"roots":{"usr":"/usr/include"}}`;
`*.local.json` is ignored) and `c/lean.records/fnv1a.c.json` include the
fixture unchanged. It has 1531 functions, 882 after intake, 59 system
files. Its intake check, `(intake unit).2 = #[]` by `decide +kernel`,
took 124 s to type check (137 s wall) at 21.5 GB peak RSS, and the
unit's definition must be `noncomputable` (otherwise `maxRecDepth`). A
proof against it would redo that in every check, so the statement is
proved for the stdint copy.

## Internal calls: the function-block obstruction (`Logic/FnBlocks.lean`, `Examples/NoFnBlock.lean`)

A body that calls a function of the units needs more than `ConsBelow`.
A call `f(…)` evaluates the designator to the block `f`'s name resolves
to (`refBlock`, `Linked.resolve`), and `CallStep.internal` needs a live
function block of `f` there. No premise of `CImplementsFrom` (`MInv`,
`EnvClosed`, the invariant, `SymAddr`, `CallAdmits`) says where the
units' other functions are. `Examples/NoFnBlock.lean` builds an entry
memory for `lffi_siphash13` that meets all of them, with `ConsBelow`,
but has no block where `lffi_rotl` resolves (`noFnMem_summary`), and
proves that the first call `v1 = lffi_rotl(v1, 13)`, in every memory
that agrees with it, steps only to `.wrong` (`first_call_wrong`, from
`assignCall_wrong`). Its module doc gives the run from the entry to that
call. So plain `CImplements`, and `CImplementsFrom` under `ConsBelow`, is
false for any function that makes an internal call (a second instance
of lvcc #799).

The interim invariant (decision 18) is `ConsBelowFn L m := ConsBelow m ∧
FnBlocks L m`, where `FnBlocks L m` says that every symbol with a
definition in unit `u` has a live `.function (some u) name` block at the
block it resolves to. `FnBlocks.agree` keeps it across a body that only
adds, stores to and frees blocks of its own (`Agree`).
`lffi_fnv1a_word_leanCImplementsFrom_fn` restates FNV-1a under
`ConsBelowFn`. A general implication from the `ConsBelow` statement does
not hold: `KeepsInv` asks the stronger invariant to be re-established,
which needs the body's `Agree`.

## Internal-call rules (`Logic/Calls/`)

Backported from lvcc branch `sample-theorems-fib`
(`TrackerTheorems/Logic/{Call,Call1,FnDecay,Nodes,Measure,Shape,Cond}.lean`),
namespace `VerifiedCC.Logic`, adapted to `00d3b2ff` (no
`EnvSpec.PreTrue`, no `Step.callPreUB`): `exec_calls` (the cut rule for
an expression with calls), `step_calls`, `callStep_internal`,
`exec_retInternal`, the function-designator forms (`FnF`), `Call1`.
Added here:

- `Call2.lean`: `f(e₁, e₂)` with pure arguments, up to the call ready to
  be made (`Call2`, `ready2`).
- `AssignCall.lean`: `x = f(e₁, e₂)` for an integer variable `x`
  (`AsgL`, `AC`). `exec_assignCall` runs it, the call taken as a premise,
  then the store, direct or deferred.
- `AssignInternal.lean`: `assignCall_internal`, that premise for a
  function of the units, from a specification of its body;
  `assignCall_wrong`, the undefined call when the designator's block
  holds no function.

## SipHash-1-3 (`Examples/SipHash*.lean`)

```lean
theorem lffi_siphash13_leanCImplementsFrom :
    LeanCImplementsFrom (LffiBridge.Logic.ConsBelowFn (linkOf [SipHash.unit])) [SipHash.unit] "lffi_siphash13"
      (LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ siphash13)
```

- `SipHash.lean` copies `LeanFFIC.Fixtures.SipHash` (`siphash13`) and
  takes the unit from `c/src/siphash13_stdint.c` (the fixture with
  `<stdint.h>` for `<lean/lean.h>`). `#guard`s check the hand-written
  ASTs of `lffi_rotl` and `lffi_siphash13`, the five rounds' positions
  included.
- `SipHashRotl.lean`, `rotl_spec`: `lffi_rotl`'s body, from parameters
  bound to `x` and `13 ≤ b ≤ 32`, returns `rotl x b` and leaves the
  caller's memory as it was (`RotlPost`). It is proved once and used at
  all 30 call sites.
- `SipHashStmts.lean`: each statement form once, over an abstract memory
  `SM` (the eight objects as cells holding words `V 0`…`V 7`):
  `st_cmpV`, `st_cmpFF`, `st_initXor`, `st_initB`, and `st_callS` (through
  `exec_assignCall`, `assignCall_internal` and `rotl_spec`).
- `SipHashRound.lean`, `st_round`: one `LFFI_SIPROUND` at any positions,
  used for all five.
- `SipHashBody.lean`, `sip_body`: parameters, locals, the sixteen
  statements, the return.
- `SipHashStatement.lean`: `sip_impl_at` (any x86-64 link where the two
  functions are as in the unit), then the statement, by `rfl` and
  `decide +kernel` for the intake.

## Coverage, startup, link and transport

- `Coverage.lean`: the gate's check `LeanTy.argsCheck`, with
  `of_pre_iff` (`(of sig f).toCSpec.pre e ↔ argsCheck sig.args e.args`,
  so `pre` is decidable); `of_pre_of_shapes` (every C-typed argument
  tuple of a full-domain signature meets `pre`; `LeanTy.Full`: not
  `Bool`, and `USize` only when `System.Platform.numBits = 64`);
  `of_pre_bool_two` (a `Bool` argument 2 is refused); `of_post_exists`
  (on every admitted entry some result meets `post`).
- `Startup.lean`: `startupOK_of_noStatics` (`C.StartupOK` in every
  memory, for units with no object definitions) and
  `startupEstablishes_consBelowFn` (`C.StartupEstablishes L (EnvClosed ∧
  ConsBelowFn L)` for units that pass the evaluated `fnBlocksCheck`);
  `leanStartup_of_checks` packages both. `Examples/StartupFixtures.lean`
  applies it to FNV-1a, SipHash-1-3 and both linked, and exhibits a
  startup memory of each fixture unit (`fnv_start`, `sip_start`), so
  neither obligation is vacuous.
- `Link.lean`, `Examples/Link.lean`: lvcc has no link-monotonicity
  theorem for `CImplementsFrom`, so the generic `link` is not stated.
  The fixtures' proofs are parametric in the link, so they hold in larger
  unit lists: `lffi_fnv1a_word_link` (FNV-1a at any position),
  `lffi_siphash13_link` (SipHash-1-3 first), and both linked
  (`sip_fnv_fnv`, `sip_fnv_sip`).
- `Transport.lean`: `LeanImplementsAdmittedFrom Inv units admitted` and
  `transport`. This is definitional at the pin, since `LeanEnv` does not
  read `admitted` (deviation 3). `Examples/FixturesImage.lean` has
  `fixtures_image`: both fixtures admitted together under one invariant,
  together with their startup.

## What is not covered

- Results that are not integers: float, pointer, `void`, or aggregate
  results. `RetFacts` asks for `.int rk`, and the return step is proved
  only for `.int` values.
- `CImplements` itself for bodies with locals (see the room obstruction
  above): `LeanCImplementsFrom ConsBelow` is proved instead.
- `CImplements`, or `CImplementsFrom` under `ConsBelow`, for bodies
  that call a function of the units (see the function-block obstruction
  above): `ConsBelowFn` is proved instead. Internal calls are covered
  for `x = f(e₁, e₂)` with pure arguments and an integer variable `x`.
- Bodies that call external functions, or that run callbacks. The
  bridge assumes no events between `callIn` and `retOut`.
- Volatile parameters (`hasVolParam body = false`) and functions with
  several definitions of the symbol.
- The in-Lean parse (`Syntax.parseTextFull`) does not preprocess
  `#include`, so `Xor.lean` checks its hand-built AST against a source
  with the typedef inlined. The `include_c` route has no such limit.
