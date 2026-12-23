/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefSTApply

/-!
# A code exchanging a ref it allocated (`FreshSwap`)

A one-entry table whose code, called on `lean_box(0)`, allocates a
single-threaded ref holding the scalar `1` (`lean_alloc_object`, the
bytes written into its block, its publication at a fresh `p`; the
states of `RefSTApply.lean`'s `CutFrom.allocRefObs`), then exchanges
`lean_box(1)` for `3` in it (`lean_st_ref_swap` on the single-threaded
path), and returns `p`. Every ref its executions exchange is absent at
its entry, so the table meets the frame devices through their
sufficient conditions (`CodeSpecs.swapsUnprotectedLaid_of_absent`,
`CodeSpecs.swapsUnprotected_of_absent`; the device tests are
`RefSTApply2.lean`'s). Its execution is a run of the contract with
exchanges from the entry (`post`), so the table's `Exec` is not vacuous
and its exchange is a real one; as in `CutFrom`, the block's freshness
in the environment (`AllocView.FreshBlock`) is a hypothesis on `E`.

The pieces are stated over any entry view and bytes, for reuse by
REFST-APPLY-2b's tests. `ExecI` is a hand-written transcript.
-/

namespace LeanObjectModelTests.FreshSwap

open LeanObjectModel LeanObjectModelTests
open LeanObjectModelTests.RefSTApply.CutFrom (Va gS3 gS_extent gS_refs refs3 argRefs_box)
open LeanObjectModelTests.MarkEvent.SwapLiftST (gS)

private abbrev A : AddrProfile := .aarch64_va48

abbrev G₀ : Nat → Prop := fun _ => False

/-- After the allocation of the block at `p`. -/
def a₁ (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨Va V p, rd, argRefs [box 0], [(p, 16)], []⟩

/-- After the write of the ref's bytes. -/
def a₂ (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨Va V p, writeBytes rd p gS.encode, argRefs [box 0], [(p, 16)], []⟩

/-- After the publication: the call holds the ref. -/
def a₃ (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨(Va V p).publish p gS, writeBytes rd p gS.encode,
    fun q => argRefs [box 0] q - gS.2.refs.count q + if q = p then 1 else 0,
    [(p, 16)].erase (p, gS.extent), []⟩

/-- After the exchange of `lean_box(1)` for `3` in the ref. -/
def swapEnd (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨{ (a₃ V rd p).view with heap := (a₃ V rd p).view.heap.set p gS3 },
    writeBytes (writeBytes rd p gS.encode) p gS3.encode,
    fun q => (a₃ V rd p).held q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    (a₃ V rd p).raw, (a₃ V rd p).resv⟩

def events (V : AllocView) (rd : ByteReader) (p : Nat) : List CallEvent :=
  [.own (a₁ V rd p), .own (a₂ V rd p), .own (a₃ V rd p), .refSwap .swap p (swapEnd V rd p)]

def obs (V : AllocView) (rd : ByteReader) (p : Nat) : ICallObs := ⟨events V rd p, none⟩

/-- **Allocate a ref, then exchange its word**: from any entry on
`lean_box(0)` with `p` absent, the execution `obs`, returning `p`. -/
def spec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := ∃ p, xs = [box 0] ∧ V.heap p = none ∧ io = obs V rd p ∧
    out = .ok (p, (swapEnd V rd p).view, (swapEnd V rd p).bytes)

/-- The table: the code at `0x7000`. -/
def specs : CodeSpecs := fun fn => if fn = 0x7000 then some spec else none

theorem refs_events (V : AllocView) (rd : ByteReader) (p : Nat) :
    CallEvent.refs (events V rd p) = [p] := rfl

/-- **Every ref the table's executions exchange is absent at the
entry**: the hypothesis of the frame devices' sufficient conditions. -/
theorem absent : ∀ fn sp, specs fn = some sp → ∀ args V rd io out, sp.Exec args V rd io out →
    ∀ x ∈ CallEvent.refs io.events, V.heap x = none := by
  intro fn sp h args V rd io out hx x hm
  simp only [specs] at h
  split at h
  · cases h
    obtain ⟨p, -, hn, rfl, -⟩ := hx
    rw [show (obs V rd p).events = events V rd p from rfl, refs_events] at hm
    rw [List.mem_singleton.mp hm]; exact hn
  · cases h

theorem not_scalar {p : Nat} (hok : ObjAddrOK A p 16) : ¬ IsScalar p := fun h => by
  simp only [IsScalar] at h; have := hok.2.1; omega

/-- `lean_st_ref_swap(p, 3)` on the single-threaded path, from the
publication. -/
theorem effect {V : AllocView} {rd : ByteReader} {p : Nat} (hok : ObjAddrOK A p 16) :
    RefSwapEffect A G₀ .swap (a₃ V rd p) p (swapEnd V rd p) :=
  ⟨gS, 16, 1, 3, writeBytes (writeBytes rd p gS.encode) p gS3.encode,
    .root (.inl (by simp [a₃, argRefs_box, gS_refs])), by simp [a₃, AllocView.publish], rfl,
    ⟨by decide, by decide⟩, .inr (by decide), fun q => by rw [refs3]; exact Nat.zero_le _,
    by have := writeBytes_writesOnly (writeBytes rd p gS.encode) p gS3.encode
       rwa [show gS3.encode.length = gS.extent by decide] at this,
    ObjAt.of_encode (o := gS3) (by rw [show gS3.extent = 16 by decide]; exact hok) (by decide)
      (by decide) (writeBytes_bytesAt _ _ _),
    rfl⟩

/-- **The execution is a run of the contract from the entry**: the
allocation, the write, the publication, the exchange. -/
theorem run (E : RuntimeEnv A) {V : AllocView} {rd : ByteReader} {p : Nat}
    (hfresh : V.FreshBlock E 16 p) (hpk : Packable p) (hu : p + 16 ≤ A.top) :
    IRun E G₀ (CallState.entry [box 0] V rd) (events V rd p) (swapEnd V rd p) := by
  obtain ⟨hn, hE, hok, hap⟩ := hfresh
  exact .own (.alloc hpk hu (by decide) ⟨hn, hE, hok, hap, rfl, fun _ _ => rfl⟩) <|
    .own (.init (p := p) (n := 16) (q := p) (m := gS.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by rw [show gS.encode.length = 16 by decide]; exact Nat.le_refl _)
      (writeBytes_writesOnly rd p _)) <|
    .own (.publish (p := p) (o := gS) (by rw [gS_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [gS_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl ⟨rfl, rfl, by decide⟩ (fun _ _ h => by cases h)
        (by simp [gS]) (by rw [gS_refs]; simp)) <|
    .refSwap (effect hok) (.nil _)

/-- **The execution meets the contract** (`ICallPost`), returning `p`
with the call's reference to it, and is the code's (`spec.Exec`): the
table's `Exec` admits a real exchange of a ref absent at the entry. -/
theorem post (E : RuntimeEnv A) (P : CallPolicy) {V : AllocView} {rd : ByteReader} {p : Nat}
    (hfresh : V.FreshBlock E 16 p) (hn : V.heap p = none) (hpk : Packable p)
    (hu : p + 16 ≤ A.top) :
    spec.Exec [box 0] V rd (obs V rd p) (.ok (p, (swapEnd V rd p).view, (swapEnd V rd p).bytes)) ∧
      ICallPost E G₀ P [box 0] V rd (obs V rd p)
        (.ok (p, (swapEnd V rd p).view, (swapEnd V rd p).bytes)) ∧
      CallEvent.refs (obs V rd p).events = [p] := by
  have hpns := not_scalar hfresh.2.2.1
  refine ⟨⟨p, rfl, hn, rfl, rfl⟩,
    ⟨by unfold Packable at hpk; unfold addrSpace; omega, rfl, swapEnd V rd p, run E hfresh hpk hu,
      rfl, rfl, ?_, ?_, rfl⟩, rfl⟩
  · funext q
    show argRefs [box 0] q - gS.2.refs.count q + (if q = p then 1 else 0) + gS.2.refs.count q -
      (ObjBody.sealed .ref 16 [3]).refs.count q = resultRefs p q
    simp only [argRefs_box, gS_refs, refs3, List.count_nil, Nat.sub_zero, Nat.zero_add,
      Nat.add_zero, resultRefs]
    by_cases hq : q = p
    · subst hq; simp [hpns]
    · simp [hq]
  · show [(p, 16)].erase (p, gS.extent) = []
    simp [gS_extent]

end LeanObjectModelTests.FreshSwap
