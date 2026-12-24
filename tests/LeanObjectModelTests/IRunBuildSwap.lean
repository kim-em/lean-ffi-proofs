/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyRefSet
import LeanObjectModelTests.ApplyRefSetST

/-!
# Ref exchanges through the headline builders (IRUN-BUILD-2a)

Non-vacuity of `IRun.iLiftsRLe_fast` at runs with a ref exchange, each
exchange's domain derived by REFSWAPDOM-DERIVE's core
(`RefSwapEffect.refSwapDom`) from what it leaves the call
(`RefSwapResid`, through `SwapReady.dom`) rather than given as
`RefSwapDom`, at the backed rely step (`OtherStepB`):
- **a shared `Ref.set`** (`Shared`): `ApplyRefSet.lean`'s code run
  `rRun`, a fast-path mark of the shared `v`, the exchange of `w` for `v`
  on the multi-threaded `g` (count `-2`, the atomic path), and two drops.
  At the nonpositive count, `hself` and `hupd` are off their guards, the
  exchange is a swap, so `hput`'s guard `k = .put` is false and nothing
  about pending windows is proved, and `hkeep` is asked of the
  checked levels, none of which protects anything;
- **a store into a ref at a positive count the caller's frame borrows**
  (`Own`): `ApplyRefSetST.lean`'s code run, the single-threaded `g` at
  count 2 (the call's reference and its caller frame's, `hfS`), the
  exchange its in-place store, no mark. `hself` is off its guard (the new
  body has no reference to `g`), `hkeep` off the count, and `hupd` asked
  of the checked levels at any frame authority.

Each lift runs to its end (`ILiftsR.run`): `g` holding `v`, idle. The
premises at the callee state are `ApplyRefSet.rLifts`' and
`ApplyRefSetST.rLifts`', met at the state the application's release
leaves (their `rDom`). Neither
fixture asks that no operation is in flight (`ApplyRefSet.rLifts`'s
`hpend`): the core asks the put window only of a put (`hput`, no ref-get
window open on a shared ref at a nonpositive count, unless the ref is in
`Q` and outside `Pw`), which the caller supplies;
these exchanges are swaps, so `hput` is discharged by its operation guard
and the window check is not exercised here.
-/

namespace LeanObjectModelTests.IRunBuildSwap

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.ApplyS

private abbrev A : AddrProfile := .aarch64_va48

/-- The backed rely step is the discipline's other threads' step, and
keeps allocator backing. -/
theorem hRB {Q : Nat → Prop} {hf : Nat → Nat} : ∀ c p σ σ', OtherStepB A [] Q hf c p σ σ' →
    OtherStep A [] Q hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ') :=
  fun _ _ _ _ h => ⟨OtherStepPB.toOtherStepP h, OtherStepPB.heapBacked h⟩

/-! ## A shared `Ref.set` -/

namespace Shared

open LeanObjectModelTests.ApplyRefSet

/-- The lift's end: `g` holding `v` at `-1`, the run idle. -/
abbrev rFin : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x100 = some (gO (-1) 0x80) ∧ τ.g.CallIdle

/-- What a restart carries at the entry: no global, nothing protected,
every count in range, every object in a block. -/
theorem restartOK {hf : Nat → Nat} {σ : RunState} :
    RestartOK tQ hf (fun _ => False) σ (CallState.entry rxs V₁ rd₁) where
  roots _ h := h.elim
  protect _ _ hq := (hq : False).elim
  ranges c o ho := by
    rw [show (CallState.entry rxs V₁ rd₁).view.heap = V₁.heap from rfl, V₁_heap] at ho
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)
  backed c o ho _ := by
    rw [show (CallState.entry rxs V₁ rd₁).view.heap = V₁.heap from rfl, V₁_heap] at ho
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨8, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨16, by decide⟩
    · exact show (0x180, (fO (-1)).extent) ∈ V₁.blocks by decide

/-- **What the exchange leaves the call** (`SwapReady`), at any frame
authority: `g` is at `-2`, so `hself` and `hupd` are off their guards;
the exchange is a swap, so `hput`'s guard `k = .put` is false; no checked level protects anything
(`hkeep`). -/
theorem swapReady {hf : Nat → Nat} :
    SwapReady A [] tQ tQ (fun _ => False) hf (fun _ => False)
      ((CallState.entry rxs V₁ rd₁).withView V₁ rd₁) .swap 0x100 t₁ := by
  refine ⟨fun _ h => h, fun σ hA _ _ _ _ _ => ?_⟩
  have hx : σ.g.V.heap 0x100 = some (gO (-2) 0x40) := by rw [hA.view]; rfl
  refine ⟨fun o _ ho _ h => ?_, (fun _ _ _ _ _ hk => by cases hk),
    fun _ _ _ _ _ _ P R hm a _ hP => ?_, fun o _ ho _ h => ?_⟩
  · rw [hx] at ho; cases ho; exact absurd h (by decide)
  · rcases List.mem_cons.mp hm with e | hm
    · cases e; exact hP.elim
    · cases hm
  · rw [hx] at ho; cases ho; exact absurd h (by decide)

/-- **The shared `Ref.set` lifts** (`IRun.iLiftsRLe_fast`), from every
callee state of the discipline, laid out, with well-formed tokens, at
the entry's view and bytes, holding exactly the arguments and no token,
with no marking record: the mark of the shared `v` on the fast path,
the exchange's domain from `swapReady`, and the lifted run's finish
condition `rFin` (the drops' view giving `g`'s lookup, idleness kept
from the entry's empty marking list). -/
theorem rLiftsFast {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ILiftsR A [] tQ tQ (fun _ => False) hf (OtherStepB A [] tQ hf) (fun _ => False) rFin κ
      (CallState.entry rxs V₁ rd₁) rEvents := by
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  exact IRun.iLiftsRLe_fast hRB (fun _ h => h) (by decide) (rRun (E := E))
    ⟨.inr ⟨wO (-1), rfl, by decide⟩, trivial⟩ ⟨swapReady, trivial⟩
    (fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view, show t₃.view = V₄ from rfl, V₄_heap]; rfl,
      hi (GState.callIdle_nil hmk)⟩)
    hA hd hl ht restartOK (fun _ => GState.callIdle_nil hmk)

/-- **The shared `Ref.set` runs to its end** (`ILiftsR.run`) under
`rLiftsFast`' premises: a run (`GRun`, at the backed rely step) to a
state at the run's last call state, `g` holding `v`, idle. The proof's
execution has the mark's segment empty and no other threads' step
(`hE`); the conclusion does not record that. -/
theorem rRunFast {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A [] tQ tQ hf) (OtherStepB A [] tQ hf) c p κ τ ∧ τ.At t₃ ∧ rFin τ t₃ := by
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hE : IEnvStepsR A [] tQ tQ (fun _ => False) hf (OtherStepB A [] tQ hf) κ
      (CallState.entry rxs V₁ rd₁) rEvents :=
    ⟨κ, ⟨GState.callIdle_nil hmk, GState.callIdle_nil hmk,
        .inl ⟨.inr ⟨wO (-1), by rw [hV]; rfl, by decide⟩, by decide, rfl, rfl⟩⟩, hV, hrd,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  exact ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h)
    (fun _ h => (h : False).elim) (rRun (E := E))
    (rLiftsFast (E := E) hV hrd hm hmt hmk hd hl ht) hE hA hd hl ht

end Shared

/-! ## A store into a ref at a positive count the caller's frame borrows -/

namespace Own

open LeanObjectModelTests.ApplyRefSet (wO gO fO rH_some rxs)
open LeanObjectModelTests.ApplyRefSetST

/-- The lift's end: `g` holding `v` at count 1, the run idle. -/
abbrev rFin : RunState → CallState → Prop := fun τ _ =>
  τ.g.V.heap 0x100 = some (gO 1 0x80) ∧ τ.g.CallIdle

/-- What a restart carries at the entry: no global, nothing protected,
every count in range, every object in a block. -/
theorem restartOK {hf : Nat → Nat} {σ : RunState} :
    RestartOK tQ hf (fun _ => False) σ (CallState.entry rxs V₁ rd₁) where
  roots _ h := h.elim
  protect _ _ hq := (hq : False).elim
  ranges c o ho := by
    rw [show (CallState.entry rxs V₁ rd₁).view.heap = V₁.heap from rfl, V₁_heap] at ho
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)
  backed c o ho _ := by
    rw [show (CallState.entry rxs V₁ rd₁).view.heap = V₁.heap from rfl, V₁_heap] at ho
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨8, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨16, by decide⟩
    · exact show (0x180, (fO (-1)).extent) ∈ V₁.blocks by decide

/-- **What the store leaves the call** (`SwapReady`), at any frame
authority: the new body has no reference to `g`, so `hself` is off its
guard; `g` is at count 2, so `hkeep` is off its count; the exchange is a
swap, so `hput`'s guard `k = .put` is false; no checked level protects anything (`hupd`, whether or not
`g` is exclusive). -/
theorem swapReady {hf : Nat → Nat} :
    SwapReady A [] tQ tQ (fun _ => False) hf (fun _ => False)
      (CallState.entry rxs V₁ rd₁) .swap 0x100 t₁ := by
  refine ⟨fun _ h => h, fun σ hA _ _ _ _ _ => ?_⟩
  have hx : σ.g.V.heap 0x100 = some (gO 2 0x40) := by rw [hA.view]; rfl
  refine ⟨fun o b ho hb _ hc => ?_, (fun _ _ _ _ _ hk => by cases hk),
    fun o _ ho _ h => ?_, fun _ _ _ _ _ _ P R hm _ a _ hP => ?_⟩
  · rw [hx] at ho; cases ho
    rw [show t₁.view.heap 0x100 = some (gO 2 0x80) from rfl] at hb
    cases hb
    exact absurd hc (by decide)
  · rw [hx] at ho; cases ho; exact absurd h (by decide)
  · rcases List.mem_cons.mp hm with e | hm
    · cases e; exact hP.elim
    · cases hm

/-- **The store lifts** (`IRun.iLiftsRLe_fast`, no mark), from every
callee state of the discipline, laid out, with well-formed tokens, at
the entry's view and bytes, holding exactly the arguments and no token,
with no marking record: the store's domain from `swapReady`, and the
lifted run's finish condition `rFin` (the drops' view giving `g`'s
lookup, idleness kept from the entry's empty marking list). -/
theorem rLiftsFast {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ILiftsR A [] tQ tQ (fun _ => False) hf (OtherStepB A [] tQ hf) (fun _ => False) rFin κ
      (CallState.entry rxs V₁ rd₁) rEvents := by
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  exact IRun.iLiftsRLe_fast hRB (fun _ h => h) (by decide) (rRun (E := E)) trivial
    ⟨swapReady, trivial⟩
    (fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view, show t₃.view = V₄ from rfl, V₄_heap]; rfl,
      hi (GState.callIdle_nil hmk)⟩)
    hA hd hl ht restartOK (fun _ => GState.callIdle_nil hmk)

/-- **The store runs to its end** (`ILiftsR.run`) under `rLiftsFast`'
premises: a run (`GRun`, at the backed rely step) to a state at the
run's last call state, `g` holding `v` at count 1, idle. The proof's
execution has no other threads' step (`hE`); the conclusion does not
record that. -/
theorem rRunFast {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A [] tQ tQ hf) (OtherStepB A [] tQ hf) c p κ τ ∧ τ.At t₃ ∧ rFin τ t₃ := by
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hE : IEnvStepsR A [] tQ tQ (fun _ => False) hf (OtherStepB A [] tQ hf) κ
      (CallState.entry rxs V₁ rd₁) rEvents :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exact ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h)
    (fun _ h => (h : False).elim) (rRun (E := E))
    (rLiftsFast (E := E) hV hrd hm hmt hmk hd hl ht) hE hA hd hl ht

end Own

end LeanObjectModelTests.IRunBuildSwap
