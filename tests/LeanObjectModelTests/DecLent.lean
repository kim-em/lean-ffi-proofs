/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc

/-!
# Tests for the decimal trace's lent reading (OP3-5-WRITERS-DEC)

`LeanObjectModel/DecGrammar.lean`, `Q₀`: a positive single-threaded entry
read as lent, at the retain edge (the fixture's argument is a count-1
object reached as `a`, not a split-size `Nat`: the edge, not `DecEntry`,
is what is tested).
- **The export's retain at a lent count-1 entry is a trace edge**
  (`lent_edge`): the argument `a` at `0x40` at count 1, held by the
  caller (`hf`) and protected from the other threads (`Q a`), the call
  holding none of it; the call's whole retain (`incImm`, `lean_inc_ref`,
  1 to 2) is a `DecOwnE` edge at `Q₀ = fun b => Q b ∧ b ≠ a`.
- **The same edge at the shared reading is none** (`shared_rejects`): at
  `Q₀ = Q` the call's own step leaves a protected count it finds
  single-threaded (`OwnStepS.notW_stQ`), and this one moves it.
-/

namespace LeanObjectModelTests.DecLent

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw setRc_Vw gx0 gx0_extent lw)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.StaleInc (pInc held_inc)

private abbrev A : AddrProfile := .aarch64_va48

/-- The argument at `0x40` protected from the other threads. -/
abbrev Q : Nat → Prop := (· = 0x40)
/-- The lent reading: the call's own edges read `0x40` as unprotected. -/
abbrev Qlent : Nat → Prop := fun b => Q b ∧ b ≠ 0x40
/-- The caller's reference to the argument. -/
abbrev hf : Nat → Nat := heldOf [(0x40, 1)]

/-- The entry: the argument at count 1, its one reference the caller's. -/
def g₀ : GState := ⟨Vw 1 gx0, rdR 1, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

/-- After the export's retain: the count 2. -/
def g₁ : GState :=
  ⟨Vw 2 gx0, setRcBytes (rdR 1) 2, heldOf [(0x40, 2)], List.replicate (incSkipped 1 1) (.skippedInc 0x40),
    [], [], [], [], [], []⟩

/-- The call holding none of it at entry, and the retained reference after. -/
def s₀ : RunState := ⟨g₀, fun _ => 0, fun _ => False, fun _ => False, none⟩
def s₁ : RunState := ⟨g₁, pInc, fun _ => False, fun _ => False, none⟩

theorem inc : IncRefN 0x40 1 g₀.V g₀.rd (.ok (g₁.V, g₁.rd)) :=
  ⟨RelySteps.box 1, rfl, by
      show Vw 2 gx0 = { Vw 1 gx0 with heap := (Vw 1 gx0).heap.setRc 0x40 (incRefN (RelySteps.box 1).1.rc 1) }
      rw [show incRefN (RelySteps.box 1).1.rc 1 = 2 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ 0x40 (rcBytes (incRefN (RelySteps.box 1).1.rc 1))
      rw [show incRefN (RelySteps.box 1).1.rc 1 = 2 by decide]; exact setRcBytes_at _ _⟩

theorem inv₁ : g₁.Inv :=
  ⟨globalCount_of_check (l := lw 2 gx0) (hl := [(0x40, 2)])
    (L := List.replicate (incSkipped 1 1) (.skippedInc 0x40)) (by decide), fun _ h => by cases h⟩

theorem prim : EnvPrimX A (fun _ => 0) pInc g₀ g₁ :=
  ⟨.incRefN (o := RelySteps.box 1) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ gx0_extent) (by decide) (.inr (by decide)) inc,
    funext held_inc, rfl, inv₁, rfl, rfl, rfl, rfl, rfl⟩

theorem heap_other {x : Nat} (e : x ≠ 0x40) : g₁.V.heap x = g₀.V.heap x := by
  have hb : (x == 0x40) = false := beq_false_of_ne e
  simp [g₀, g₁, Vw, lw, LeanHeap.ofList, List.lookup, hb]

theorem own : OwnStepS A [] Qlent Q 0 (fun d => d ∈ [] ∨ d ∈ s₀.g.callW [] s₁.g) hf (fun _ => 0) pInc s₀ s₁ :=
  .prim prim (fun _ _ hx _ _ => (hx.2 hx.1).elim) (fun _ => Nat.zero_le _)
    (funext fun q => by simp [s₀, s₁])
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (.root (.inl (by simp [s₀, hf, heldOf])))
      · rcases hx with hx | hx
        · exact (hx (heap_other e)).elim
        · simp [pInc, e] at hx)
    rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- **The export's retain at a lent count-1 entry is a trace edge**:
`DecOwnE` at `Q₀ = fun b => Q b ∧ b ≠ a`, an `incImm` action. -/
theorem lent_edge (rest : List DecAct) :
    DecOwnE A [] Qlent Q 0 0x40 hf [] (.idle, DecCursor.start (.incImm :: rest)) (fun _ => 0) pInc s₀ s₁
      (.idle, DecCursor.start rest) :=
  ⟨.inl ⟨rfl, rfl, own⟩,
    ⟨by simp [DecRoles, DecCursor.addrs, DecCursor.liveAddrs, DecCursor.start, IsScalar],
      .inl ⟨.incImm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun q => by simp [pInc, single],
        prim, ⟨RelySteps.box 1, rfl, by decide⟩, inc⟩⟩⟩

theorem not_writer : ¬ WriterEdge 0 [] s₀ s₁ := by
  simp [WriterEdge, s₀, s₁, g₀, g₁, liveWriters, GState.callW, GState.writers]

/-- **The same edge at the shared reading is none**: at `Q₀ = Q` the
call's own step leaves the protected count it finds at 1, which the
retain moves to 2. -/
theorem shared_rejects (rest : List DecAct) :
    ¬ DecOwnE A [] Q Q 0 0x40 hf [] (.idle, DecCursor.start (.incImm :: rest)) (fun _ => 0) pInc s₀ s₁
      (.idle, DecCursor.start rest) := by
  rintro ⟨hO, -⟩
  rcases hO with ⟨-, -, hs⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩
  · have := OwnStepS.notW_stQ hs not_writer (fun _ _ g => g.pend_ne rfl) 0x40 (RelySteps.box 1) rfl
      rfl (by decide)
    revert this; decide
  · cases h
  · cases h

end LeanObjectModelTests.DecLent
