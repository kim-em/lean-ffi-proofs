/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
**An entry memory in which `lffi_siphash13`'s first call is undefined.**
`CImplementsFrom` (lvcc 00d3b2ff, VerifiedCCSpec/C/CallSpec.lean) covers
calls in from every memory with `MInv`, `Mem.EnvClosed`, the invariant,
`SymAddr` (a live, shared function block of the callee at the address
called) and `CallAdmits`. None of these says where the units' *other*
functions are: a call `lffi_rotl(v1, 13)` evaluates the designator to
the block its name resolves to (`refBlock`, `Linked.resolve`: block 0 in
`linkOf [SipHash.unit]`), and `CallStep.internal` needs a live function
block of `lffi_rotl` there.

`noFnMem` holds one block, block 1: `lffi_siphash13`'s, live, shared, at
address 4096. Block 0 is absent. It is well formed (`noFnMem_minv`),
closed (`noFnMem_envClosed`), records no placement constraint (so
`ConsBelow`, `noFnMem_consBelow`), and is a call-in target for
`lffi_siphash13` at 4096 (`noFnMem_callInTarget`: with no operations,
`ops = []`, this is `SymAddr`'s premise); `CallAdmits` asks for room for
the parameters, which `room_alloc` gives from `MInv` and `ConsBelow`;
`FnBlocks` fails (`noFnMem_not_fnBlocks`).

From an entry in `noFnMem` with `ops = []` (so the memory after the
operations is `noFnMem`) and any three `uint64_t` arguments, every
execution binds the parameters and allocates the locals (blocks 2–9,
above `noFnMem.next`), runs the five declarations and `v3 ^= m`, enters
the first round and runs `v0 += v1` (`st_initXor`, `st_initB`, `st_cmpV`,
`st_round`'s first steps: none of them needs `RotlAt`), and evaluates
`v1 = lffi_rotl(v1, 13)` up to the call ready to be made (`exec_calls`'s
evaluation of `AC`, as in `exec_assignCall`). Every memory on the way
agrees with `noFnMem` (`Agree`: blocks are only added above its `next`
and stored to), so block 0 is still absent (`agree_no_fn`), and the only
step is `Step.callUB`, to `.wrong` (`first_call_wrong`, from
`assignCall_wrong`). `CallInTotal.safe` excludes `.wrong`; so
`CImplementsFrom (linkOf [SipHash.unit]) _ (fun m => m.EnvClosed ∧
ConsBelow m) ⟨none, "lffi_siphash13"⟩ _` is false, and with it
`LeanCImplementsFrom ConsBelow [SipHash.unit] "lffi_siphash13" _`, as is
plain `CImplements` (`Mem.EnvClosed` only): `noFnMem` meets every
hypothesis of both. This is a second instance of lvcc #799, for any
function that makes an internal call. `ConsBelowFn` (`FnBlocks`) rules
the memory out.

Formalized here: the memory's properties and the undefined step at the
first call, in every memory that agrees with it. The run from the entry
to that call, which repeats `sip_body`'s first steps with
`Exec`-to-`.wrong` in place of the statement lemmas' continuations, is
the argument above.
-/
import LffiBridge.Examples.SipHashStatement

namespace LffiBridge.Examples.NoFnBlock

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic LffiBridge.Logic LeanFFI LffiBridge.Examples
  LffiBridge.Examples.SipHash

/-- `lffi_siphash13`'s function block: live, shared, at address 4096. -/
def fnBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 4096, exposed := false,
    born := 0, died := none, shared := true, kind := .function (some 0) "lffi_siphash13", volatile := [] }

/-- Block 1 is `fnBlk`; block 0, where `lffi_rotl` resolves, is absent. -/
def noFnMem : Mem where
  blocks b := if b = 1 then some fnBlk else none
  next := 2
  clock := 1
  ambRep := id
  vaSlots _ _ := none
  vaLive _ _ := false

theorem noFnMem_block {b : BlockId} {blk : Block} (h : noFnMem.blocks b = some blk) : b = 1 ∧ blk = fnBlk := by
  by_cases h1 : b = 1
  · subst h1; simp [noFnMem] at h; exact ⟨rfl, h.symm⟩
  · simp [noFnMem, h1] at h

theorem noFnMem_minv : MInv noFnMem := by
  refine ⟨fun b hb => ?_, fun b blk hb _ => ?_, fun _ => 4096, ?_, ?_, ?_⟩
  · have : b ≠ 1 := fun h => by subst h; exact absurd hb (by decide)
    simp [noFnMem, this]
  · obtain ⟨-, rfl⟩ := noFnMem_block hb; rfl
  · intro b blk hb
    obtain ⟨-, rfl⟩ := noFnMem_block hb
    exact ⟨Nat.mod_one _, by show 0 < 4096; decide, by decide, fun a h => by cases h; rfl⟩
  · intro b b' blk blk' hne hb hb'
    obtain ⟨rfl, -⟩ := noFnMem_block hb
    obtain ⟨rfl, -⟩ := noFnMem_block hb'
    exact absurd rfl hne
  · intro c hc
    cases hc

/-- Its one block is shared, so it is closed. -/
theorem noFnMem_envClosed : noFnMem.EnvClosed := by
  intro b blk _ hb
  obtain ⟨-, rfl⟩ := noFnMem_block hb
  rfl

theorem noFnMem_consBelow : ConsBelow noFnMem := fun _ hc => nomatch hc

/-- `lffi_siphash13` can be called in at 4096. -/
theorem noFnMem_callInTarget :
    ∃ d, CallInTarget (L := linkOf [SipHash.unit]) noFnMem 4096 0 d fBody :=
  ⟨_, 1, fnBlk, "lffi_siphash13", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`FnBlocks` fails**: `lffi_rotl`, defined in unit 0, resolves to
block 0, which `noFnMem` lacks. -/
theorem noFnMem_not_fnBlocks : ¬ FnBlocks (linkOf [SipHash.unit]) noFnMem := by
  intro h
  obtain ⟨blk, hb, -⟩ := h 0 "lffi_rotl" 0 _ rBody rfl rfl
  simp [noFnMem] at hb

/-- Every memory that agrees with `noFnMem` lacks block 0. -/
theorem agree_no_fn {M : Mem} (h : Agree noFnMem M) : M.blocks 0 = none := by
  rw [h.low 0 (by decide)]; rfl

/-- **The first call is undefined**: in any activation of unit 0 and any
memory that agrees with `noFnMem`, the assignment `x = lffi_rotl(x, n)`
with its call ready to be made (the designator evaluated to block 0, the
one `lffi_rotl` resolves to) steps only to `.wrong`. -/
theorem first_call_wrong {E : EnvSpec} {log : List Event} {a : Act} {c : ExprCont} {k : Cont} {stk : List Frame}
    {M : Mem} (hM : Agree noFnMem M) (hu : a.unit = 0) {lhs : Ast.Expr} {kl : RExpr}
    (hl : PE ⟨linkOf [SipHash.unit], a⟩ M lhs kl) {ty : QualType} {lv lf p₃ p₄ p₅ p₆ : SrcPos} {x : String}
    {n v w : Int} {fpa fpb : Footprint} :
    refBlock ⟨linkOf [SipHash.unit], a⟩ (.global "lffi_rotl" none) = some 0 ∧
    Step (linkOf [SipHash.unit]) E log
      (.expr (.op (.assign lhs (call2E (.global "lffi_rotl" none) fnQT lv fnPtrQT lf (rdP x p₃ p₄)
        (.mk (.intConst n) tInt .rvalue p₅) rotlFT false ulong .rvalue p₆)) ty
        [kl, ready2 (.global "lffi_rotl" none) fnQT lv fnPtrQT lf (rdP x p₃ p₄) (.mk (.intConst n) tInt .rvalue p₅)
          rotlFT false ulong 0 v w fpa fpb]) c k a stk M) none .wrong := by
  refine ⟨by simp only [refBlock, hu]; rfl, assignCall_wrong hl fun blk hb => ?_⟩
  rw [agree_no_fn hM] at hb
  cases hb

/-- **The memory the obstruction needs**: well formed, closed, with no
placement constraint, a call-in target for `lffi_siphash13`, and without
`lffi_rotl`'s block; `ConsBelowFn` excludes it. -/
theorem noFnMem_summary :
    MInv noFnMem ∧ noFnMem.EnvClosed ∧ ConsBelow noFnMem ∧
      (∃ d, CallInTarget (L := linkOf [SipHash.unit]) noFnMem 4096 0 d fBody) ∧
      (linkOf [SipHash.unit]).resolve 0 "lffi_rotl" = some 0 ∧ noFnMem.blocks 0 = none ∧
      ¬ ConsBelowFn (linkOf [SipHash.unit]) noFnMem :=
  ⟨noFnMem_minv, noFnMem_envClosed, noFnMem_consBelow, noFnMem_callInTarget, rfl, rfl,
    fun h => noFnMem_not_fnBlocks h.2⟩

end LffiBridge.Examples.NoFnBlock
