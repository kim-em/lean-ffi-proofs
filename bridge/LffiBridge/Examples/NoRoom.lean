/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
**A well-formed, closed memory with room for a parameter but none for
a local after it.** `CImplements` (lvcc 00d3b2ff) covers calls from
every memory with `MInv` and `Mem.EnvClosed` (VerifiedCCSpec/C/CallSpec.lean,
`CImplementsFrom`, `CImplements`). `MInv` (VerifiedCCSpec/C/MInv.lean)
asks for a consistent placement, but does not bound the recorded
placement constraints (`Mem.constraints`): one may name a block not yet
allocated. Here block 0 is live, and a constraint records block 2 at
block 0's address. Block 1 (a parameter: `BindParams`, whose failure
`CallAdmits` excuses) can be allocated; block 2 (a local, which
`AllocLocals` needs and whose failure is `Step.blockUB`, undefined) cannot:
two live blocks cannot share an address. So a body that declares a
local after one parameter, as `lffi_fnv1a_word` does, has a call whose
execution is undefined, which `CallInTotal.safe` does not excuse.
`ConsBelow` rules the memory out.
-/
import LffiBridge.Logic.Locals

namespace LffiBridge.Examples.NoRoom

open VerifiedCC.C LffiBridge.Logic

/-- Block 0: live, 8 bytes, born at time 0. -/
def blk0 : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, volatile := [] }

/-- Block 0 live, and the constraint "block 2 is at block 0's address". -/
def badMem : Mem where
  blocks b := if b = 0 then some blk0 else none
  next := 1
  clock := 1
  ambRep := id
  vaSlots _ _ := none
  vaLive _ _ := false
  constraints := [⟨.blk 2 0, .blk 0 0, true⟩]

theorem badMem_block {b : BlockId} {blk : Block} (h : badMem.blocks b = some blk) : b = 0 ∧ blk = blk0 := by
  by_cases h0 : b = 0
  · subst h0; simp [badMem] at h; exact ⟨rfl, h.symm⟩
  · simp [badMem, h0] at h

theorem blk0_placed : 8 % blk0.align = 0 ∧ 0 < 8 ∧ blk0.Fits ∧ ∀ a, blk0.addr = some a → 8 = a :=
  ⟨rfl, by decide, by decide, fun _ h => nomatch h⟩

theorem badMem_minv : MInv badMem := by
  refine ⟨fun b hb => ?_, fun b blk hb _ => ?_, fun _ => 8, ?_, ?_, ?_⟩
  · have : b ≠ 0 := fun h => by subst h; exact absurd hb (by decide)
    simp [badMem, this]
  · obtain ⟨-, rfl⟩ := badMem_block hb; rfl
  · intro b blk hb
    obtain ⟨-, rfl⟩ := badMem_block hb
    exact blk0_placed
  · intro b b' blk blk' hne hb hb'
    obtain ⟨rfl, -⟩ := badMem_block hb
    obtain ⟨rfl, -⟩ := badMem_block hb'
    exact absurd rfl hne
  · intro c hc
    simp only [badMem, List.mem_singleton] at hc
    subst hc
    rfl

/-- Nothing is reachable in `badMem` (no block is exposed or shared, and
there are no roots), so it is closed. -/
theorem badMem_envClosed : badMem.EnvClosed := by
  rintro b blk ⟨-, ⟨blk', hb, he⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hs, -⟩⟩ -
  · obtain ⟨-, rfl⟩ := badMem_block hb; exact absurd he (by decide)
  · cases hv
  · obtain ⟨-, rfl⟩ := badMem_block hb'; exact absurd hs (by decide)

/-- The memory after allocating block 1 (a parameter). -/
abbrev m1 : Mem := (badMem.alloc 8 8 []).1

theorem m1_block {b : BlockId} {blk : Block} (h : m1.blocks b = some blk) :
    (b = 0 ∧ blk = blk0) ∨ (b = 1 ∧ blk.size = 8 ∧ blk.align = 8 ∧ blk.addr = none) := by
  by_cases h1 : b = 1
  · subst h1; simp [m1, Mem.alloc, Mem.update, badMem] at h; subst h; exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · have : badMem.blocks b = some blk := by simpa [m1, Mem.alloc, Mem.update, badMem, h1] using h
    exact .inl (badMem_block this)

/-- **Room for block 1**: a consistent placement after allocating it. -/
theorem badMem_room_one : ∃ pl, Mem.Consistent m1 pl := by
  refine ⟨fun b => if b = 1 then 16 else 8, ?_, ?_, ?_⟩
  · intro b blk hb
    rcases m1_block hb with ⟨rfl, rfl⟩ | ⟨rfl, hs, ha, hd⟩
    · exact blk0_placed
    · simp only [ite_true]
      refine ⟨by rw [ha], by decide, ?_, fun a h => by rw [hd] at h; cases h⟩
      refine ⟨by rw [ha]; decide, by rw [ha, hs]; decide, fun a h => by rw [hd] at h; cases h⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases m1_block hb with ⟨rfl, rfl⟩ | ⟨rfl, hs, -⟩ <;>
      rcases m1_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, hs', -⟩
    · exact absurd rfl hne
    · exact .inl (by simp [blk0])
    · exact .inr (by simp [blk0])
    · exact absurd rfl hne
  · intro c hc
    simp only [m1, Mem.alloc, Mem.update, badMem, List.mem_singleton] at hc
    subst hc
    rfl

/-- **No room for block 2** (a local), whatever its positive size, its
alignment, kind or owner: the constraint puts it at block 0's address,
and two live blocks of positive size are disjoint in every consistent
placement. -/
theorem badMem_no_room_two {size align : Nat} (hs : 0 < size) {vol : List (Nat × Nat)} {kind : BlockKind}
    {owner : Owner} {rl : Bool} :
    ¬ ∃ pl, Mem.Consistent (m1.alloc size align vol kind owner rl).1 pl := by
  rintro ⟨pl, -, hdis, hcon⟩
  have hc := hcon ⟨.blk 2 0, .blk 0 0, true⟩ (.head _)
  have hc := of_decide_eq_true hc; simp only [Mem.locOf, Nat.add_zero] at hc
  have := hdis 2 0 _ blk0 (by decide) rfl rfl trivial trivial
  dsimp only at this
  simp only [blk0] at this
  omega

/-- **The memory the obstruction needs**: well formed, closed, with room
for one block and none for a second; `ConsBelow` excludes it. -/
theorem badMem_summary :
    MInv badMem ∧ badMem.EnvClosed ∧ (∃ pl, Mem.Consistent m1 pl) ∧
      (∀ size align vol kind owner rl, 0 < size →
        ¬ ∃ pl, Mem.Consistent (m1.alloc size align vol kind owner rl).1 pl) ∧
      ¬ ConsBelow badMem :=
  ⟨badMem_minv, badMem_envClosed, badMem_room_one, fun _ _ _ _ _ _ hs => badMem_no_room_two hs, fun h => by
    have h2 : PtrBelow badMem.next (.blk 2 0) := (h ⟨.blk 2 0, .blk 0 0, true⟩ (.head _)).1
    have : (2 : Nat) < 1 := h2
    omega⟩

end LffiBridge.Examples.NoRoom
