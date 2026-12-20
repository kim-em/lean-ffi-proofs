/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`LeanCImplements` for `uint64_t lffi_xor(uint64_t)`, the unit `include_c`
freezes from `c/src/lffi_xor.c`, against the Lean function
`fun x : UInt64 => x ^^^ 0x5555555555555555`, end to end: the statement
layer (`LffiBridge.Statement`) over the bridge's `xor_impl_at`.
-/
import LffiBridge.Statement
import LffiBridge.Examples.XorIncluded

namespace LffiBridge.Examples.XorStatement

open LeanFFI LffiBridge.Examples.Xor

/-- `xor_impl_at`'s postcondition, for `LeanFnSpec.of` of the xor: an
argument `w` decodes only as the `UInt64` of its bits, and the result
`w ^^^ xorConst` is that of `x ^^^ 0x5555…`. -/
theorem of_xor_post (ent : VerifiedCC.C.CallEntry) (w : BitVec 64) (hargs : ent.args = [.mk 64 w])
    (mf : VerifiedCC.C.Mem) (tr : List VerifiedCC.C.Event) :
    (LeanFnSpec.of ⟨[.uint64], .uint64⟩ (fun x : UInt64 => x ^^^ 0x5555555555555555)).toCSpec.post ent
      (some (.mk 64 (w ^^^ xorConst))) mf tr := by
  apply LeanFnSpec.of_post
  intro vs xs hvs hr _
  rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp only [LeanTy.ReprArgs, and_false, and_true] at hr
  change v = .u64 xs.1 at hr
  subst hr
  rw [hargs] at hvs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, AbiVal.toC] at hvs
  obtain ⟨-, hw⟩ := VerifiedCC.C.AbiVal.mk.inj hvs
  cases hw
  refine ⟨.u64 (xs.1 ^^^ 0x5555555555555555), rfl, ?_⟩
  simp only [AbiVal.toC, UInt64.toBitVec_xor]
  rfl

/-- **`lffi_xor` implements `fun x : UInt64 => x ^^^ 0x5555555555555555`
for a Lean caller**: the included unit's intake rejects nothing, it
defines `lffi_xor` once, it is well typed, and for every admissible area the post-intake
link implements `LeanFnSpec.of`'s `CallSpec` in `LeanEnv`. -/
theorem lffi_xor_leanCImplements :
    LeanCImplements [XorIncluded.unit] "lffi_xor"
      (LeanFnSpec.of ⟨[.uint64], .uint64⟩ (fun x : UInt64 => x ^^^ 0x5555555555555555)) := by
  refine ⟨?_, ⟨0, (intake XorIncluded.unit).1.functions[0]!, _, rfl⟩,
    List.forall_mem_singleton.mpr XorIncluded.unit_wellTyped, fun area _ => ?_⟩
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    rfl
  · exact xor_impl_at "src/lffi_xor.c" 2195 _ _ _ _ (fun ent w _ hargs mf tr => of_xor_post ent w hargs mf tr)
      ((intake XorIncluded.unit).1.functions[0]!) rfl rfl rfl rfl rfl

/-! ### The shape `verified_extern`'s decoder reads

The statement is `LeanCImplements` applied to exactly three arguments:
the unit list, the symbol as a string literal, and `LeanFnSpec.of`
applied to exactly two, the signature and the Lean function. -/

open Lean Meta in
run_meta do
  let some ci := (← getEnv).find? ``lffi_xor_leanCImplements | throwError "missing"
  let t := ci.type
  unless t.isAppOfArity ``LeanFFI.LeanCImplements 3 do throwError "not LeanCImplements of 3 arguments: {t}"
  let args := t.getAppArgs
  unless args[1]! == mkStrLit "lffi_xor" do throwError "sym is not the literal: {args[1]!}"
  let spec := args[2]!
  unless spec.isAppOfArity ``LeanFFI.LeanFnSpec.of 2 do throwError "spec is not LeanFnSpec.of of 2 arguments: {spec}"
  let f := spec.getAppArgs[1]!
  unless f.isLambda do throwError "f is not the Lean function: {f}"

end LffiBridge.Examples.XorStatement
