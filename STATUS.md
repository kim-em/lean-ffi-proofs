# Status of lean-ffi-proofs

## Toolchain

`leanprover/lean4:v4.37.0`, shared with `asm_extern`, `lean-c-frontend`
and `lean-verified-c-compiler`.

## Milestones complete

None yet.

## In progress

- **Milestone 1, `core`:** `Own`, `AbiVal`, the layout constants, the
  heap model's types, `LeanRepr` with the scalar instances, their heap
  independence and non-vacuity (for the floats through
  `FloatBits.float_ofBits_toBits`); the axiom check, the audit and their
  self-tests (`scripts/check.sh`).
- **Milestone 1, `c`:** not started; see *Waiting on*.
- **Milestone 2, `core`:** `Encodes` over an abstract byte reader;
  `LeanRepr` for `ByteArray`, `FloatArray`, `String`, `Array α`, small
  `Nat` and `Int`, `Option`, `Prod`, `Sum`, `Except` and `List`, with
  decision procedures; the footprint lemmas for `ByteArray`, `FloatArray`,
  `String` and `Array α`; the runtime fixtures (`scripts/fixtures.sh`:
  81 values, built by the runtime's constructors, by Lean's compiled code
  including static closed terms, and read back from compacted regions;
  closures and thunks among them).
- **Milestone 3, `core`:** the count primitives (`incRefN`, `decRef`),
  agreeing with Lean's own RC model and with the runtime (contract
  fixtures); `RCSound`, `RCBalanced` and `FrameOK`; the runtime contracts
  over an `AllocView` (allocation, panics, heartbeat, `lean_alloc_ctor`,
  `lean_inc`, count updates), with frame lemmas, preservation of the
  view's consistency, constructor results (`AllocView.WF.ctorResult`) and
  non-vacuity (`some_nat_result`); `deriving LeanRepr` (separate branch
  `m3-derive`); the relaxed-atomic RC proposal draft
  (`docs/upstream/relaxed-rc.md`). Not yet: the RC discipline's lemmas for
  results (`RCBalanced` with `produced`), and heap monotonicity of the
  object representations.

## Available

- `core` (`leanffi_core`) builds alone, with no dependencies.
- `scripts/check.sh` runs locally everything CI runs.
- `scripts/fixtures.sh`: runtime objects checked against `Encodes` and
  `LeanRepr` (needs a host C compiler).

## Open items

None.

## Waiting on

- **`c` package, every milestone:** the C-level part of
  `lean-verified-c-compiler` milestone 14 (`CImplements`, `CallInTotal`,
  minimal `c_exec`), proposed in kim-em/lean-verified-c-compiler#236 and
  asked to be published before `toImage` in
  kim-em/lean-verified-c-compiler#261. Both are open.
- **`c` package, every milestone:** `lean-c-frontend` milestone 16
  (`include_c`, the pinned environment), from kim-em/lean-c-frontend#188
  and kim-em/lean-c-frontend#200.
- **`c` package, every milestone:** a compiler revision that pins the
  published frontend interface: the lvcc CFrontend repin PR (to be
  opened; the compiler's move to v4.38.0-rc1,
  kim-em/lean-verified-c-compiler#253, merged but kept the `CFrontend`
  pin at `82abe900`), with the `LeanCFrontend` rename migration, then a
  later repin to the frontend commit that completes milestone 16.
- **PLAN.md:** kim-em/lean-ffi-proofs#9 (the follow-up to the merged
  #1's Codex review of the plan) waits for the human.

## Coordination

- kim-em/asm_extern#124: what asm_extern is expected to do with `core`,
  and when.
