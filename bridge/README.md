# lffi-bridge: the call-in bridge for lvcc

This project proves `C.CImplements` for a scalar C function from a
`VerifiedCCLogic` `Exec` proof of its body
(kim-em/lean-verified-c-compiler#729). It builds against lvcc at
`00d3b2ff` on Lean `v4.38.0-rc1`. Everything is proved from the standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`). `Axioms.lean`
prints them.

```
lake build                 # about 3 s once the dependencies are cached
lake lean Axioms.lean      # #print axioms for the six results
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

## What is not covered

- Results that are not integers: float, pointer, `void`, or aggregate
  results. `RetFacts` asks for `.int rk`, and the return step is proved
  only for `.int` values.
- Bodies that change memory, through locals or stores, need
  `cImplements_of_exec`. You then prove `MInv` and `EnvClosed` of the
  freed memory yourself. Neither example does this.
- Bodies that call functions, external or internal, or that run
  callbacks. `Exec` is silent-only, and the bridge assumes no events
  between `callIn` and `retOut`.
- Volatile parameters (`hasVolParam body = false`) and functions with
  several definitions of the symbol.
- `CImplementsFrom` with an environment invariant other than
  `Mem.EnvClosed`.
- The in-Lean parse (`Syntax.parseTextFull`) does not preprocess
  `#include`, so `Xor.lean` checks its hand-built AST against a source
  with the typedef inlined. The `include_c` route has no such limit.
