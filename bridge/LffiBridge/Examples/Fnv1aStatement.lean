/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`lffi_fnv1a_word` (the unit `include_c` freezes from the lean.h-free
copy `c/src/fnv1a_stdint.c` of the fixture `c/csrc/src/fnv1a.c`)
implements `fnv1aWord` for a Lean caller, relative to the invariant
`ConsBelow` (`LffiBridge/BridgeInv.lean`: without it the statement is
false at lvcc 00d3b2ff, since an entry memory may leave the locals no
room).
-/
import LffiBridge.Examples.Fnv1aBody
import LffiBridge.BridgeInv
import LffiBridge.Statement
import LffiBridge.Logic.FnBlocks

namespace LffiBridge.Examples.Fnv1a

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

theorem fnv_not_noreturn {u : Nat} (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (d : FunctionDecl)
    (hsym : d.symbol = "lffi_fnv1a_word") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨T, us, pr⟩ fSym = [(u, d)]) :
    ¬ Linked.NoreturnFn ⟨T, us, pr⟩ d := by
  rintro (h | ⟨_, _, h, h'⟩)
  · rw [hnoret] at h; cases h
  · rw [hsym, show (⟨none, "lffi_fnv1a_word"⟩ : Sym) = fSym from rfl, hdecls, List.mem_singleton] at h
    subst h; rw [hnoret] at h'; cases h'

theorem abiInt_u64 (U : UInt64) : abiInt 8 (U.toNat : Int) = .mk 64 U.toBitVec := by
  show AbiVal.mk 64 _ = _
  congr 1
  rw [BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- **`lffi_fnv1a_word` implements every specification its result
meets**, relative to `ConsBelow`, in any x86-64 link whose only
declaration of `lffi_fnv1a_word` is a definition `d` (unit 0) of type
`fType`, not `_Noreturn`, with body `fBody`: a `spec` whose `post` holds
of the result `fnv1aWord w` for an entry with the one argument `w` that
meets `spec.pre`. -/
theorem fnv_impl_at {u : Nat} (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec) (spec : CallSpec)
    (hpost : ∀ ent (w : BitVec 64), spec.pre ent → ent.args = [.mk 64 w] → ∀ mf tr,
      spec.post ent (some (.mk 64 (fnv1aWord (.ofBitVec w)).toBitVec)) mf tr)
    (d : FunctionDecl) (hty : d.type = fType) (hsym : d.symbol = "lffi_fnv1a_word") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨T, us, pr⟩ fSym = [(u, d)])
    (hdefs : Linked.funDefs ⟨T, us, pr⟩ fSym = [(u, d, fBody)]) :
    CImplementsFrom ⟨T, us, pr⟩ E (fun m => m.EnvClosed ∧ ConsBelow m) fSym spec := by
  refine LffiBridge.cImplementsFrom_of_exec (u := u) (body := fBody) (n := 8) hdefs rfl
    ⟨fnv_not_noreturn us pr d hsym hnoret hdecls, .ulong, by simp only [Act.start, hty]; rfl, rfl⟩ ?_
  intro stk m log fa args ops m₁ m₂ vs a' m₃ bs _ hw hc hcb _ hpre hd hb
  obtain ⟨w, rfl, hE⟩ := fnv_body us pr E d stk log fa args ops m₁ m₂ vs a' m₃ bs hw hcb hd hb
  refine hE.mono ?_
  rintro _ ⟨k, a₁, M, rfl, hfn, hun, hwF, hcF, hcbF, -⟩
  exact ⟨_, k, a₁, M, rfl, hfn, hun, hwF, hcF hc, hcbF, fun _ => by
    rw [abiInt_u64]; exact hpost _ w hpre rfl _ _⟩

/-- `fnv_impl_at`, relative to `ConsBelowFn` (`LffiBridge/Logic/FnBlocks.lean`):
the body adds and frees blocks of its own only (`Agree`), so it keeps the
units' function blocks. -/
theorem fnv_impl_at_fn {u : Nat} (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec) (spec : CallSpec)
    (hpost : ∀ ent (w : BitVec 64), spec.pre ent → ent.args = [.mk 64 w] → ∀ mf tr,
      spec.post ent (some (.mk 64 (fnv1aWord (.ofBitVec w)).toBitVec)) mf tr)
    (d : FunctionDecl) (hty : d.type = fType) (hsym : d.symbol = "lffi_fnv1a_word") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨T, us, pr⟩ fSym = [(u, d)])
    (hdefs : Linked.funDefs ⟨T, us, pr⟩ fSym = [(u, d, fBody)]) :
    CImplementsFrom ⟨T, us, pr⟩ E (fun m => m.EnvClosed ∧ ConsBelowFn ⟨T, us, pr⟩ m) fSym spec := by
  refine LffiBridge.cImplementsFrom_of_exec (u := u) (body := fBody) (n := 8) hdefs rfl
    ⟨fnv_not_noreturn us pr d hsym hnoret hdecls, .ulong, by simp only [Act.start, hty]; rfl, rfl⟩ ?_
  intro stk m log fa args ops m₁ m₂ vs a' m₃ bs _ hw hc hcb _ hpre hd hb
  obtain ⟨w, rfl, hE⟩ := fnv_body us pr E d stk log fa args ops m₁ m₂ vs a' m₃ bs hw hcb.1 hd hb
  refine hE.mono ?_
  rintro _ ⟨k, a₁, M, rfl, hfn, hun, hwF, hcF, hcbF, hag⟩
  exact ⟨_, k, a₁, M, rfl, hfn, hun, hwF, hcF hc, ⟨hcbF, hcb.2.agree hw hag⟩, fun _ => by
    rw [abiInt_u64]; exact hpost _ w hpre rfl _ _⟩

end LffiBridge.Examples.Fnv1a

namespace LffiBridge.Examples.Fnv1aStatement

open LeanFFI LffiBridge.Examples.Fnv1a

theorem of_fnv_post (ent : VerifiedCC.C.CallEntry) (w : BitVec 64) (hargs : ent.args = [.mk 64 w])
    (mf : VerifiedCC.C.Mem) (tr : List VerifiedCC.C.Event) :
    (LeanFnSpec.of ⟨[.uint64], .uint64⟩ fnv1aWord).toCSpec.post ent
      (some (.mk 64 (fnv1aWord (.ofBitVec w)).toBitVec)) mf tr := by
  apply LeanFnSpec.of_post
  intro vs xs hvs hr _
  rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp only [LeanTy.ReprArgs, and_false, and_true] at hr
  change v = .u64 xs.1 at hr
  subst hr
  rw [hargs] at hvs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, AbiVal.toC] at hvs
  obtain ⟨-, hw⟩ := VerifiedCC.C.AbiVal.mk.inj hvs
  cases hw
  exact ⟨.u64 (fnv1aWord xs.1), rfl, rfl⟩

/-- **`lffi_fnv1a_word` implements `fnv1aWord` for a Lean caller,
relative to `ConsBelow`**: the included unit's intake rejects nothing,
it defines `lffi_fnv1a_word` once, it is well typed, and for every admissible area the
post-intake link implements `LeanFnSpec.of`'s `CallSpec` in `LeanEnv`
from every admitted entry whose memory records placement constraints
about allocated blocks only, and keeps that so. -/
theorem lffi_fnv1a_word_leanCImplementsFrom :
    LeanCImplementsFrom LffiBridge.Logic.ConsBelow [Fnv1a.unit] "lffi_fnv1a_word"
      (LeanFnSpec.of ⟨[.uint64], .uint64⟩ fnv1aWord) := by
  refine ⟨?_, ⟨0, (intake Fnv1a.unit).1.functions[0]!, _, rfl⟩,
    List.forall_mem_singleton.mpr Fnv1a.unit_wellTyped, fun area _ => ?_⟩
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    decide +kernel
  · exact fnv_impl_at _ _ _ _ (fun ent w _ hargs mf tr => of_fnv_post ent w hargs mf tr)
      ((intake Fnv1a.unit).1.functions[0]!) rfl rfl rfl rfl rfl

/-- **`lffi_fnv1a_word` implements `fnv1aWord` for a Lean caller,
relative to `ConsBelowFn`**: `lffi_fnv1a_word_leanCImplementsFrom` with
the invariant the SipHash statement takes (the units' function blocks
too, `LffiBridge/Logic/FnBlocks.lean`). -/
theorem lffi_fnv1a_word_leanCImplementsFrom_fn :
    LeanCImplementsFrom (LffiBridge.Logic.ConsBelowFn (linkOf [Fnv1a.unit])) [Fnv1a.unit] "lffi_fnv1a_word"
      (LeanFnSpec.of ⟨[.uint64], .uint64⟩ fnv1aWord) := by
  refine ⟨lffi_fnv1a_word_leanCImplementsFrom.1, lffi_fnv1a_word_leanCImplementsFrom.2.1,
    lffi_fnv1a_word_leanCImplementsFrom.2.2.1, fun area _ => ?_⟩
  exact fnv_impl_at_fn _ _ _ _ (fun ent w _ hargs mf tr => of_fnv_post ent w hargs mf tr)
    ((intake Fnv1a.unit).1.functions[0]!) rfl rfl rfl rfl rfl

end LffiBridge.Examples.Fnv1aStatement
