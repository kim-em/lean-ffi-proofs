/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import ChainCheck

/-!
Self-test of the compiled-chain check (`tools/ChainCheck.lean`): each
command here must report exactly the error `scripts/check.sh` names. Run
only by `scripts/check.sh`, never imported.
-/

-- the inline allowlist's run reports every real primitive
set_option maxErrors 1000

namespace ChainProbe

def plantedImpl (n : Nat) : Nat := n

/-- A chain constant whose compiled code is another definition. -/
@[implemented_by plantedImpl] def planted (n : Nat) : Nat := n

/-- A chain constant whose compiled code is C. -/
@[extern "chain_probe_unlisted"] def unlisted (n : Nat) : Nat := n

/-- Reached only through `replaced`'s `@[csimp]` target. -/
@[extern "chain_probe_via_csimp"] def viaCsimpExtern (n : Nat) : Nat := n

def csimpTarget (n : Nat) : Nat := viaCsimpExtern n

/-- A chain constant a `@[csimp]` theorem replaces. -/
def replaced (n : Nat) : Nat := n

@[csimp] theorem replaced_eq : @replaced = @csimpTarget := rfl

axiom probeAxiom : Nat

/-- Reached only through `swapped`'s `@[implemented_by]` replacement. -/
@[extern "chain_probe_via_impl"] def viaImplExtern (n : Nat) : Nat := n

def swappedImpl (n : Nat) : Nat := viaImplExtern n

/-- A chain constant whose replacement reaches an unlisted extern. -/
@[implemented_by swappedImpl] def swapped (n : Nat) : Nat := n

/-- The real chain with each planted constant reached, one per root, so
each error names its plant. -/
def viaPlanted (a b : Lean.Runtime.Big.BigNat) (n : Nat) :=
  (Lean.Runtime.Big.divModNewton a b, planted n)
def viaUnlisted (a b : Lean.Runtime.Big.BigNat) (n : Nat) :=
  (Lean.Runtime.Big.divModNewton a b, unlisted n)
def viaReplaced (a b : Lean.Runtime.Big.BigNat) (n : Nat) :=
  (Lean.Runtime.Big.divModNewton a b, replaced n)
/-- Reached only through a `partial` definition's body. -/
@[extern "chain_probe_via_partial"] def viaPartialExtern (n : Nat) : Nat := n

partial def loopy (n : Nat) : Nat :=
  if n = 0 then viaPartialExtern n else loopy (n - 1)

def viaPartial (a b : Lean.Runtime.Big.BigNat) (n : Nat) :=
  (Lean.Runtime.Big.divModNewton a b, loopy n)

def viaSwapped (a b : Lean.Runtime.Big.BigNat) (n : Nat) :=
  (Lean.Runtime.Big.divModNewton a b, swapped n)
noncomputable def viaAxiom (a b : Lean.Runtime.Big.BigNat) :=
  (Lean.Runtime.Big.divModNewton a b, probeAxiom)

/-- A root flagging `Nat.add` alone, for the duplicate-entry run. -/
def onlyAdd (n : Nat) := n + 1

/-- A type former mentioning the plant, an argument in the body, is erased:
not reached. -/
def viaType (a b : Lean.Runtime.Big.BigNat) :=
  (Lean.Runtime.Big.divModNewton a b, @id (Nat → Type) (fun n => Fin (planted n)))

/-- A match on `Int`, which the code generator lowers to calls of
`Int.decLt` and `Int.natAbs` that the kernel term does not contain. -/
def viaLowering (a b : Lean.Runtime.Big.BigNat) (i : Int) :=
  (Lean.Runtime.Big.divModNewton a b, match i with | .ofNat n => n | .negSucc n => n)

/-- Reached only through `both`'s own body. -/
@[extern "chain_probe_via_body"] def viaBodyExtern (n : Nat) : Nat := n

def bothTarget (n : Nat) : Nat := n

/-- A `@[csimp]` source whose own body (run by callers compiled before the
theorem) reaches an unlisted extern. -/
def both (n : Nat) : Nat := viaBodyExtern n

@[csimp] theorem both_eq : @both = @bothTarget := funext fun n => rfl

def viaBoth (a b : Lean.Runtime.Big.BigNat) (n : Nat) :=
  (Lean.Runtime.Big.divModNewton a b, both n)

/-- A proof mentioning the plant is erased: not reached. -/
def viaProof (a b : Lean.Runtime.Big.BigNat) :=
  have _h : planted 0 = 0 := rfl
  Lean.Runtime.Big.divModNewton a b

end ChainProbe

#check_compiled_chain ChainProbe.viaPlanted allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaUnlisted allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaReplaced allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaAxiom allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaSwapped allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaPartial allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaProof allow_from "docs/TRUST.md"
-- an allowlist naming a constant the chain does not flag
#check_compiled_chain Lean.Runtime.Big.divModNewton Lean.Runtime.Big.recip
  Lean.Runtime.Big.newtonFinish allow ChainProbe.csimpTarget
#check_compiled_chain ChainProbe.viaType allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaLowering allow_from "docs/TRUST.md"
#check_compiled_chain ChainProbe.viaBoth allow_from "docs/TRUST.md"
-- malformed allowlists
#check_compiled_chain Lean.Runtime.Big.recip allow_from "probe/ChainProbe.lean"
#check_compiled_chain Lean.Runtime.Big.recip allow_from "probe/chain-allow/two-markers.txt"
#check_compiled_chain Lean.Runtime.Big.recip allow_from "probe/chain-allow/no-brace.txt"
#check_compiled_chain Lean.Runtime.Big.recip allow_from "probe/chain-allow/no-label.txt"
#check_compiled_chain Lean.Runtime.Big.recip allow_from "probe/chain-allow/bad-entry.txt"
#check_compiled_chain ChainProbe.onlyAdd allow_from "probe/chain-allow/twice.txt"

/-- A `@[csimp]` declared after the toolchain's modules, which their
compilation did not see; last, since it changes what every later walk
reaches. -/
def pow2Again (k : USize) := Lean.Runtime.Big.shiftLeft (Lean.Runtime.Big.ofUInt64 1) k

@[csimp] theorem pow2_eq : @Lean.Runtime.Big.pow2 = @pow2Again := rfl

#check_compiled_chain Lean.Runtime.Big.recip allow_from "docs/TRUST.md"
