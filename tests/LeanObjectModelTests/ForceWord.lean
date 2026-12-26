/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# FORCE-WORD-BOUND: `ForceDomW` is strictly weaker than `ForceDom`

`ForceDom`'s last clause (a scalar result of the closure's application
below `addrSpace`) is derived where the forcing runs (`ThunkForce.ownRunW`
and its family: `ApplyAux.nestRunWord` and the thunk's layout), so the
canonical domain `ForceDomW` drops it. Dropping it changes what the
domain says of an arbitrary state, which is why `ForceDom` is kept
byte-identical beside it and the canonical domain is a new name: a
thunk whose closure slot holds the tagged scalar `addrSpace + 1`, at
bytes whose closure slot (at `t + 16`) already reads 0, so that the
exchange's write leaves the bytes as they are (no layout asked), meets
`ForceDomW` (the application's domain at a scalar closure asks nothing
of the argument `lean_box(0)`, its continuation trivial) and not
`ForceDom` (`lean_apply_1` of a scalar returns it,
`forceDom_not_of_W`). The forcing theorems exclude that slot: their
discipline and their premise that the call or its frame holds the
thunk, or reaches it, put it off the deletion list and visible, where
the layout (`RunState.Laid`, which leaves other objects' slots
unchecked) bounds its fields (`Discipline.thunk_closure_lt_held`,
`Discipline.thunk_closure_lt_reach`). The merged forcing
tests (`OwnForce.lean`, `OwnForceField.lean`, `OwnForceLent.lean`)
run through the canonical forms: each merged name is a
wrapper of its `…W` form.
-/

namespace LeanObjectModelTests.ForceWord

open LeanObjectModel

/-- A tagged scalar above the machine word. -/
def cBig : Nat := addrSpace + 1

theorem cBig_scalar : IsScalar cBig := by
  unfold cBig IsScalar addrSpace; decide

/-- **`ForceDomW` without `ForceDom`**: at a state whose unforced thunk
`t`, at an unshared count, has the closure word `addrSpace + 1`, its
closure slot's bytes (at `t + 16`) reading 0, `ForceDomW` holds and
`ForceDom` does not. -/
theorem forceDom_not_of_W {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}
    {S : CodeSpecs} {E : RuntimeEnv A} (σ : RunState) (t : Nat) (hdr : ObjHdr) (size : Nat)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, cBig])) (hu : isUnshared hdr.rc = true)
    (hz : WordAt σ.g.rd (t + 16) 0) :
    ForceDomW A Ψ Q hf S E σ t ∧ ¬ ForceDom A Ψ Q hf S E σ t := by
  refine ⟨fun hdr' size' c ht' => ?_, fun h => ?_⟩
  · rw [ht] at ht'
    cases ht'
    refine ⟨hu, fun rd₁ _ _ => ?_⟩
    simp only [ApplyDom, ApplyDomP, cBig_scalar, ↓reduceIte]
    exact ⟨by simp [DecEachDom, box_isScalar], fun _ _ _ _ _ => trivial⟩
  · obtain ⟨-, h2⟩ := h hdr size cBig ht
    have happ : Apply1 S E cBig (box 0) (σ.g.V.setThunk t hdr size 0 0) σ.g.rd
        (.ok (cBig, σ.g.V.setThunk t hdr size 0 0, σ.g.rd)) := by
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      simp [ApplyAux, cBig_scalar, DecEach, box_isScalar]
    have hlt := (h2 σ.g.rd (fun _ _ => rfl) hz).2 cBig _ _ happ cBig_scalar
    unfold cBig at hlt
    omega

private abbrev A : AddrProfile := .aarch64_va48

/-- The thunk of the witness state: count 1, the closure word `cBig`. -/
def tHdr : ObjHdr := ⟨1, 24, 0, Layout.tagThunk⟩

/-- The witness state: the thunk at `0x40`, every byte 0. -/
def σ₀ : RunState where
  g := { V := AllocView.ofHeap fun a => if a = 0x40 then some (tHdr, .sealed .thunk 24 [0, cBig]) else none
         rd := fun _ => some 0
         held := fun _ => 0
         L := []
         D := [] }
  mine := fun _ => 0
  callWin := none

/-- **The witness, concretely**: at `σ₀`, `ForceDomW` holds and
`ForceDom` does not, for every protected set, frame, code specs and
environment. -/
theorem forceDom_not_of_W_σ₀ {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} : ForceDomW A Ψ Q hf S E σ₀ 0x40 ∧ ¬ ForceDom A Ψ Q hf S E σ₀ 0x40 :=
  forceDom_not_of_W σ₀ 0x40 tHdr 24 rfl (by decide) (by decide)

end LeanObjectModelTests.ForceWord
