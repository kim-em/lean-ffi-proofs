/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Logic.Locals

/-!
# The function blocks of the units

A call `f(…)` to a function of the units finds its callee in the memory:
the designator `f` evaluates to the block the link resolves the name to
(`Red.globalVar`, `Linked.resolve`), and `CallStep.internal`
(VerifiedCCSpec/C/Step.lean) asks that block to be a live function block
of kind `.function (some u) sym` with a definition `L.funDefIn u sym`.
`CImplementsFrom`'s premises (`MInv`, `SymAddr`, the invariant) say
nothing of that block for any function but the one called in, so a body
that makes an internal call has, from some admitted entry, an undefined
call (`Examples/NoFnBlock.lean`: plain `CImplements`, and
`CImplementsFrom` relative to `ConsBelow` alone, are false for
`lffi_siphash13` at lvcc 00d3b2ff, a second instance of lvcc #799).

`FnBlocks L m` is the narrowest generic fact that excludes those
memories: every name a unit resolves (`Linked.resolve u name = some b`)
that the unit defines as a function (`Linked.funDefIn u name`) has at `b`
a live block of kind `.function (some u) name`. Startup memories have it
(`InitMem.fnUnit`: each symbol with a unit definition gets its block of
that kind). `ConsBelowFn L` is `ConsBelow ∧ FnBlocks L`, the invariant
the SipHash statement takes. A body that only allocates, stores to and
frees blocks of its own keeps it (`FnBlocks.agree`).
-/

namespace LffiBridge.Logic

open VerifiedCC.C VerifiedCC.Logic

/-- **The units' functions are where the link says** (module
documentation). -/
def FnBlocks (L : Linked) (m : Mem) : Prop :=
  ∀ u name b d body, L.resolve u name = some b → L.funDefIn u name = some (d, body) →
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) name

/-- **The interim invariant for bodies that call**: placement constraints
about allocated blocks only (`ConsBelow`), and the units' function blocks
(`FnBlocks`). -/
def ConsBelowFn (L : Linked) (m : Mem) : Prop := ConsBelow m ∧ FnBlocks L m

theorem Agree.trans {m M M' : Mem} (h : Agree m M) (h' : Agree M M') : Agree m M' :=
  ⟨h'.choice.trans h.choice, h'.rep.trans h.rep, h'.cons.trans h.cons, Nat.le_trans h.next h'.next,
    fun b hb => (h'.low b (Nat.lt_of_lt_of_le hb h.next)).trans (h.low b hb)⟩

/-- A block of a well-formed memory is below its `next`. -/
theorem lt_next_of_blocks {m : Mem} (hw : MInv m) {b : BlockId} {blk : Block} (h : m.blocks b = some blk) :
    b < m.next := by
  refine Nat.lt_of_not_le fun hn => ?_
  rw [hw.bounded b hn] at h
  cases h

/-- **`FnBlocks` survives private blocks**: a memory that agrees with
`m` (`Agree`: `m`'s blocks unchanged, others added above it) keeps `m`'s
function blocks. -/
theorem FnBlocks.agree {L : Linked} {m M : Mem} (hf : FnBlocks L m) (hw : MInv m) (h : Agree m M) : FnBlocks L M := by
  intro u name b d body hr hd
  obtain ⟨blk, hb, hal, hk⟩ := hf u name b d body hr hd
  exact ⟨blk, by rw [h.low b (lt_next_of_blocks hw hb)]; exact hb, hal, hk⟩

theorem ConsBelowFn.agree {L : Linked} {m M : Mem} (hc : ConsBelowFn L m) (hw : MInv m) (h : Agree m M) :
    ConsBelowFn L M :=
  ⟨hc.1.agree h, hc.2.agree hw h⟩

end LffiBridge.Logic
