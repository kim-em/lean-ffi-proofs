/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`lffi_siphash13` (the unit `include_c` freezes from the lean.h-free copy
`c/src/siphash13_stdint.c` of the fixture `c/csrc/src/siphash13.c`)
implements `siphash13` for a Lean caller, relative to the invariant
`ConsBelowFn` (`LffiBridge/Logic/FnBlocks.lean`): `ConsBelow`, which
gives its locals room, and the units' function blocks, which its 30
calls of the internal `lffi_rotl` need (without them the statement is
false at lvcc 00d3b2ff: `LffiBridge/Examples/NoFnBlock.lean`).
-/
import LffiBridge.Examples.SipHashBody
import LffiBridge.BridgeInv
import LffiBridge.Statement

namespace LffiBridge.Examples.SipHash

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic

theorem sip_not_noreturn (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (d : FunctionDecl)
    (hsym : d.symbol = "lffi_siphash13") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨T, us, pr⟩ fSym = [(0, d)]) :
    ¬ Linked.NoreturnFn ⟨T, us, pr⟩ d := by
  rintro (h | ⟨_, _, h, h'⟩)
  · rw [hnoret] at h; cases h
  · rw [hsym, show (⟨none, "lffi_siphash13"⟩ : Sym) = fSym from rfl, hdecls, List.mem_singleton] at h
    subst h; rw [hnoret] at h'; cases h'

theorem abiInt_u64 (U : UInt64) : abiInt 8 (U.toNat : Int) = .mk 64 U.toBitVec := by
  show AbiVal.mk 64 _ = _
  congr 1
  rw [BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- **`lffi_siphash13` implements every specification its result meets**,
relative to `ConsBelowFn`, in any x86-64 link whose only declaration of
`lffi_siphash13` is a definition `d` (unit 0) of type `fType`, not
`_Noreturn`, with body `fBody`, and whose unit 0 defines `lffi_rotl`
(`dR'`, internal, not `_Noreturn`, of type `rotlFT`, with body `rBody`)
at the block its name resolves to: a `spec` whose `post` holds of the
result `siphash13 k0 k1 m` for an entry with the arguments `k0`, `k1`,
`m` that meets `spec.pre`. -/
theorem sip_impl_at (us : List Ast.Program) (pr : Nat → VerifiedCC.C.Profile) (E : EnvSpec) (spec : CallSpec)
    (hpost : ∀ ent (w₀ w₁ w₂ : BitVec 64), spec.pre ent → ent.args = [.mk 64 w₀, .mk 64 w₁, .mk 64 w₂] → ∀ mf tr,
      spec.post ent (some (.mk 64 (siphash13 (.ofBitVec w₀) (.ofBitVec w₁) (.ofBitVec w₂)).toBitVec)) mf tr)
    (d : FunctionDecl) (hty : d.type = fType) (hsym : d.symbol = "lffi_siphash13") (hnoret : d.noreturn = false)
    (hdecls : Linked.funDecls ⟨T, us, pr⟩ fSym = [(0, d)])
    (hdefs : Linked.funDefs ⟨T, us, pr⟩ fSym = [(0, d, fBody)])
    {dR' : FunctionDecl} {bf : BlockId} (hres : Linked.resolve ⟨T, us, pr⟩ 0 "lffi_rotl" = some bf)
    (hdefR : Linked.funDefIn ⟨T, us, pr⟩ 0 "lffi_rotl" = some (dR', rBody)) (hRty : dR'.type = rotlFT)
    (hRnr : dR'.noreturn = false) (hRlk : dR'.linkage = .internal) :
    CImplementsFrom ⟨T, us, pr⟩ E (fun m => m.EnvClosed ∧ ConsBelowFn ⟨T, us, pr⟩ m) fSym spec := by
  refine LffiBridge.cImplementsFrom_of_exec (u := 0) (body := fBody) (n := 8) hdefs rfl
    ⟨sip_not_noreturn us pr d hsym hnoret hdecls, .ulong, by simp only [Act.start, hty]; rfl, rfl⟩ ?_
  intro stk m log fa args ops m₁ m₂ vs a' m₃ bs _ hw hc hcb _ hpre hd hb
  obtain ⟨blk, hblk, hal, hkind⟩ := hcb.2 0 "lffi_rotl" bf dR' rBody hres hdefR
  have hR : RotlAt ⟨T, us, pr⟩ m₁ dR' bf :=
    ⟨hres, lt_next_of_blocks hw hblk, ⟨blk, hblk, hal, hkind⟩, hdefR, hRty, hRnr, hRlk⟩
  obtain ⟨w₀, w₁, w₂, rfl, hE⟩ := sip_body us pr E d stk log fa args ops m₁ m₂ vs a' m₃ bs hR hw hcb.1 hd hb
  refine hE.mono ?_
  rintro _ ⟨k, a₁, M, rfl, hfn, hun, hwF, hcF, hcbF, hag⟩
  exact ⟨_, k, a₁, M, rfl, hfn, hun, hwF, hcF hc, ⟨hcbF, hcb.2.agree hw hag⟩, fun _ => by
    rw [abiInt_u64]; exact hpost _ w₀ w₁ w₂ hpre rfl _ _⟩

end LffiBridge.Examples.SipHash

namespace LffiBridge.Examples.SipHashStatement

open LeanFFI LffiBridge.Examples.SipHash

theorem of_sip_post (ent : VerifiedCC.C.CallEntry) (w₀ w₁ w₂ : BitVec 64)
    (hargs : ent.args = [.mk 64 w₀, .mk 64 w₁, .mk 64 w₂]) (mf : VerifiedCC.C.Mem) (tr : List VerifiedCC.C.Event) :
    (LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ siphash13).toCSpec.post ent
      (some (.mk 64 (siphash13 (.ofBitVec w₀) (.ofBitVec w₁) (.ofBitVec w₂)).toBitVec)) mf tr := by
  apply LeanFnSpec.of_post
  intro vs xs hvs hr _
  rcases vs with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [LeanTy.ReprArgs, and_false, and_true] at hr
  obtain ⟨h₀, h₁, h₂⟩ := hr
  change v₀ = .u64 xs.1 at h₀
  change v₁ = .u64 xs.2.1 at h₁
  change v₂ = .u64 xs.2.2.1 at h₂
  subst h₀ h₁ h₂
  rw [hargs] at hvs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, AbiVal.toC] at hvs
  obtain ⟨hv₀, hv₁, hv₂⟩ := hvs
  obtain ⟨-, hw₀⟩ := VerifiedCC.C.AbiVal.mk.inj hv₀
  obtain ⟨-, hw₁⟩ := VerifiedCC.C.AbiVal.mk.inj hv₁
  obtain ⟨-, hw₂⟩ := VerifiedCC.C.AbiVal.mk.inj hv₂
  cases hw₀
  cases hw₁
  cases hw₂
  exact ⟨.u64 (siphash13 xs.1 xs.2.1 xs.2.2.1), rfl, rfl⟩

/-- **`lffi_siphash13` implements `siphash13` for a Lean caller, relative
to `ConsBelowFn`**: the included unit's intake rejects nothing, it
defines `lffi_siphash13` once, it is well typed, and for every admissible area the
post-intake link implements `LeanFnSpec.of`'s `CallSpec` in `LeanEnv`
from every admitted entry whose memory records placement constraints
about allocated blocks only and holds the units' function blocks where
the link puts them, and keeps that so. -/
theorem lffi_siphash13_leanCImplementsFrom :
    LeanCImplementsFrom (LffiBridge.Logic.ConsBelowFn (linkOf [SipHash.unit])) [SipHash.unit] "lffi_siphash13"
      (LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ siphash13) := by
  refine ⟨?_, ⟨0, (intake SipHash.unit).1.functions[1]!, _, rfl⟩,
    List.forall_mem_singleton.mpr SipHash.unit_wellTyped, fun area _ => ?_⟩
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    decide +kernel
  · exact sip_impl_at _ _ _ _ (fun ent w₀ w₁ w₂ _ hargs mf tr => of_sip_post ent w₀ w₁ w₂ hargs mf tr)
      ((intake SipHash.unit).1.functions[1]!) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end LffiBridge.Examples.SipHashStatement
