# Status of lean-ffi-proofs

## Toolchain

`leanprover/lean4:v4.37.0`, shared with `asm_extern`, `lean-c-frontend`
and `lean-verified-c-compiler`.

## Milestones complete

None yet.

## In progress

- **Milestone 1, `core`:** `Own`, `AbiVal`, the layout constants, the
  heap model's types, `LeanRepr` with the scalar instances, their heap
  independence and non-vacuity; the axiom check, the audit and their
  self-tests (`scripts/check.sh`).
- **Milestone 1, `c`:** not started; see *Waiting on*.

## Available

- `core` (`leanffi_core`) builds alone, with no dependencies.
- `scripts/check.sh` runs locally everything CI runs.

## Open items

- `Float` and `Float32` non-vacuity is proved only for values of the
  form `Float.ofBits b`. That every `Float` is one needs a round-trip
  lemma for Lean's float model (`Float.Model.ofBits`), which core does not
  provide at v4.37.0.

## Waiting on

- **`c` package, every milestone:** the C-level part of
  `lean-verified-c-compiler` milestone 14 (`CImplements`, `CallInTotal`,
  minimal `c_exec`), proposed in kim-em/lean-verified-c-compiler#236 and
  asked to be published before `toImage` in
  kim-em/lean-verified-c-compiler#261. Both are open.
- **`c` package, every milestone:** `lean-c-frontend` milestone 16
  (`include_c`, the pinned environment), from kim-em/lean-c-frontend#188
  and kim-em/lean-c-frontend#200.
- **PLAN.md:** kim-em/lean-ffi-proofs#1 (Codex review of the plan) and
  kim-em/lean-ffi-proofs#3 (clang and lvcc guarantee levels, issue #2)
  wait for the human.

## Coordination

- kim-em/asm_extern#124: what asm_extern is expected to do with `core`,
  and when.
