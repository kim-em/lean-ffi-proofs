/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyRefSetWalk

/-!
# A slow mark into a continuation through the headline builder (IRUN-BUILD-2b)

Non-vacuity of `IRun.iLiftsRLe_marks` at a run whose slow-path mark is
followed by more events, so that the lift restarts after the mark:
`ApplyRefSetWalk.lean`'s `Ref.set g v` with `v` unshared (count `1`),
its run `rRun`:
- the mark of `v` on the slow path (`IRun.mark` with no fast path,
  `notFast`): the call's walk, one iteration marking `v` to `-1`;
- the exchange of `w` for `v` on the multi-threaded `g` (count `-2`), its
  domain derived by REFSWAPDOM-DERIVE's core (`SwapReady`, through
  `SwapReady.dom`), asked at every end of the mark's segment at the
  event's view and bytes;
- the drops of `w` and `g`, ordinary operations at the lifted states.

The mark is ready (`CallState.MarkReady`'s second case: `MarkDom` at
`Q₀ = ∅`, the frame clause `hM` vacuous at `Q = ∅`). The lift
(`rLiftsMixed`) restarts after the mark into the exchange and the drops;
it runs to its end (`rRunMixed`, `ILiftsR.run`) through the segment of
the call's walk alone at the backed rely step (`segR`), `g` holding `v`
at `-1`, idle. The residuals are discharged by their guards or because no
level protects anything (`tQ` empty, `Ψ = []`): the fixture exercises the
builder's restart into a continuation after a slow mark, not the
retention clauses. The premises at the callee state are
`ApplyRefSetWalk.Shared.rTrace`'s.
-/

namespace LeanObjectModelTests.IRunBuildMixed

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.ApplyS
open LeanObjectModelTests.ApplyRefSet (wO gO fO rH_some rxs)
open LeanObjectModelTests.ApplyRefSetWalk
open LeanObjectModelTests.ApplyRefSetWalk.Shared

private abbrev A : AddrProfile := .aarch64_va48

/-- The backed rely step is the discipline's other threads' step, and
keeps allocator backing. -/
theorem hRB {Q : Nat → Prop} {hf : Nat → Nat} : ∀ c p σ σ', OtherStepB A [] Q hf c p σ σ' →
    OtherStep A [] Q hf c p σ σ' ∧ (HeapBacked σ → HeapBacked σ') :=
  fun _ _ _ _ h => ⟨OtherStepPB.toOtherStepP h, OtherStepPB.heapBacked h⟩

/-- The lift's finish condition: `g` holding `v` at `-1`, the run idle. -/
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

/-- **The slow mark of `v` is ready** at `Q₀ = Q = ∅`: in the mark domain
(nothing of its `MarkSet` in `Q₀`), the frame clause vacuous. It is not
on the fast path (`notFast`). -/
theorem markReady {hf : Nat → Nat} : CallState.MarkReady tQ tQ hf (CallState.entry rxs V₁ rd₁) 0x80 :=
  .inr ⟨.inr fun _ _ _ _ h => h, fun _ h => (h : False).elim⟩

/-- **What the exchange after the mark leaves the call** (`SwapReady`),
at the state the mark leaves (`Vm`, `rdm`), at any frame authority: `g`
is at `-2`, so `hself` and `hupd` are off their guards; the exchange is a
swap, so `hput`'s guard `k = .put` is false; no checked level protects
anything (`hkeep`). -/
theorem swapReady {hf : Nat → Nat} :
    SwapReady A [] tQ tQ (fun _ => False) hf (fun _ => False)
      ((CallState.entry rxs V₁ rd₁).withView Vm rdm) .swap 0x100 t₁ := by
  refine ⟨fun _ h => h, fun σ hA _ _ _ _ _ => ?_⟩
  have hx : σ.g.V.heap 0x100 = some (gO (-2) 0x40) := by
    rw [hA.view]; show Vm.heap 0x100 = _; rw [Vm_heap]; rfl
  refine ⟨fun o _ ho _ h => ?_, (fun _ _ _ _ _ hk => by cases hk),
    fun _ _ _ _ _ _ P R hm a _ hP => ?_, fun o _ ho _ h => ?_⟩
  · rw [hx] at ho; cases ho; exact absurd h (by decide)
  · rcases List.mem_cons.mp hm with e | hm
    · cases e; exact hP.elim
    · cases hm
  · rw [hx] at ho; cases ho; exact absurd h (by decide)

/-- **The slow mark into the exchange and the drops lifts**
(`IRun.iLiftsRLe_marks`), from every callee state of the discipline,
laid out, with well-formed tokens, at the entry's view and bytes, holding
exactly the arguments and no token, with no marking record: the mark
ready (`markReady`), the lift restarting after it at every end of its
segment, the exchange's domain from `swapReady`, and the finish condition
`rFin` (the drops' view giving `g`'s lookup, idleness kept from the
entry's empty marking list). -/
theorem rLiftsMixed {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ILiftsR A [] tQ tQ (fun _ => False) hf (OtherStepB A [] tQ hf) (fun _ => False) rFin κ
      (CallState.entry rxs V₁ rd₁) rEvents := by
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  exact IRun.iLiftsRLe_marks hRB (fun _ h => h) (by decide) (rRun (E := E))
    ⟨markReady, trivial⟩ ⟨swapReady, trivial⟩
    (fun _ _ _ _ hA' _ hi => ⟨by rw [hA'.view, show t₃.view = V₄ from rfl, V₄_heap]; rfl,
      hi (GState.callIdle_nil hmk)⟩)
    hA hd hl ht restartOK (fun _ => GState.callIdle_nil hmk)

/-- **The call's walk of `v` alone, a mark segment at the backed rely
step**, ending at the event's view and bytes: the call's start
(`OwnStepM.markStart_of_private`, `v` private), the walk's iteration and
finish (`GRun.markSoloRun`), with no other threads' step, so at any
rely. -/
theorem segR {hf : Nat → Nat} {κ : RunState} (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁)
    (hm : κ.mine = argRefs rxs) (hmk : κ.g.marks = []) (hpend : κ.g.pend = []) (hD : κ.g.D = [])
    (hheld : κ.g.held 0x80 = 1) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) :
    ∃ τ, MarkSegmentR A [] tQ tQ hf (OtherStepB A [] tQ hf) 0x80 [] κ τ ∧ τ.g.V = Vm ∧
      τ.g.rd = rdm := by
  have ho : κ.g.V.heap 0x80 = some (wO 1) := by rw [hV]; rfl
  have hm1 : κ.mine 0x80 = 1 := by rw [hm]; decide
  obtain ⟨hOA, hDA, hPR⟩ := vPrivate (hf := hf) (by rw [hV, V₁_heap]) hm1 hheld hpend hD
  have hidle := GState.callIdle_nil hmk
  obtain ⟨c₄, p₄, s₁, V, rd, K, hrun, hfin, hrq, hW, -⟩ :=
    GRun.markSoloRun (A := A) (Ψ := []) (Q₀ := tQ) hd hl hidle ho (by omega) (vMarkSet ho)
      (fun _ _ h => h) (vWalk_run ho) rfl
  have hst := OwnStepM.markStart_of_private (A := A) (Ψ := []) (Q₀ := tQ) hd hl hidle ho
    (by decide) (by omega) (vMarkSet ho) (vMarkPre (by rw [hV, V₁_heap]))
    fun x hx => ⟨fun h => h, hOA x hx, hDA x hx, GState.not_reserved_nil hmk x, hPR x hx⟩
  refine ⟨{ κ with g := { κ.g with V := V, rd := rd, L := κ.g.L ++ K } },
    ⟨hidle, hidle, .inr ⟨_, _, _, _, _, _, κ.markStart hf 0x80 [0x80], s₁, hst, fun hi => ?_,
      ⟨κ.markRecord hf 0x80 [0x80], by simp [RunState.markStart], rfl, rfl⟩,
      hrun.mono (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.elim), hfin, hrq⟩⟩, ?_, ?_⟩
  · have := hi (κ.markRecord hf 0x80 [0x80]) (by simp [RunState.markStart])
    simp [RunState.markRecord] at this
  · show V = Vm
    rw [hW.1, hV]; rfl
  · show rd = rdm
    rw [eq_writeBytes (LeanObjectModel.rcBytes_length _) (fun x hx => hW.2.1 x (by simpa using hx))
      (hW.2.2 0x80 (List.mem_singleton_self _) (wO 1) ho), hrd]
    rfl

/-- **The slow mark into the exchange and the drops runs to its end**
(`ILiftsR.run`) under `rLiftsMixed`' premises and `segR`'s (no operation
in flight, nothing being deleted, the threads holding of `v` only the
call's reference): a run (`GRun`, at the backed rely step) to a state at
the run's last call state, `g` holding `v` at `-1`, idle. -/
theorem rRunMixed {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hpend : κ.g.pend = []) (hD : κ.g.D = []) (hheld : κ.g.held 0x80 = 1)
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ c p τ, GRun (OwnStepM A [] tQ tQ hf) (OtherStepB A [] tQ hf) c p κ τ ∧ τ.At t₃ ∧ rFin τ t₃ := by
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  obtain ⟨τ, hS, hVτ, hrdτ⟩ := segR hV hrd hm hmk hpend hD hheld hd hl
  have hE : IEnvStepsR A [] tQ tQ (fun _ => False) hf (OtherStepB A [] tQ hf) κ
      (CallState.entry rxs V₁ rd₁) rEvents :=
    ⟨τ, hS, hVτ, hrdτ, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  exact ILiftsR.run (fun _ _ _ _ h => OtherStepPB.toOtherStepP h) (fun _ h => h)
    (fun _ h => (h : False).elim) (rRun (E := E))
    (rLiftsMixed (E := E) hV hrd hm hmt hmk hd hl ht) hE hA hd hl ht

end LeanObjectModelTests.IRunBuildMixed
