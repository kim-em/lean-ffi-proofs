/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkEvent
import LeanObjectModelTests.RCChecks

/-!
# Sequential ref exchanges (REFST)

The call's own exchanges of a reference as events of a sequential
execution (`CallEvent.SeqX`), on either path, and what the sequential
results over them ask (`IRun.callGlobalX`, `IRun.callGlobal_readsX`,
`IRun.globalFrameX`, `IRun.seqSummaryX`):
- **the single-threaded `Ref.set` as a code** (`SwapSeqST`, REFST-SETTEST's
  code-level single-threaded twin; the apply-level one is
  `ApplyRefSetST.lean`). Its sequential execution is the in-place store
  into the unshared ref. It is legal among other threads
  (`CodeSpec.LegalI`), and its contract among other threads (`ILiftsAt`)
  goes through the exchange domain's single-threaded branch
  (`RefSwapDom`). Its run is the one `ILiftsAt.codeRunSeq` builds, the
  store lifted as the call's own in-place update (`ILifts.traceSeq`,
  `RefSwapEffect.ownRefUpd`);
- **a single-threaded take, then a put** (`TakePutST`, `Ref.modify`'s
  protocol): a run of the contract, sequential with its exchanges,
  lifted through two in-place updates. It is also the full-slot put's
  projection for a scalar old word, with nothing to drop. A swap or take
  of the null slot is not an exchange: it is `lean_internal_panic`, an
  abort the contract permits (`ICallPost`, `CallEnd.internal`);
- **the full-slot put, projected as a take, a drop and a put**
  (`PutFullST`, REFST-PUTFULL), with an object old word whose drop frees
  it: a run of the contract, sequential, lifted, ending as
  `lean_st_ref_put` does; and through a cycle (`PutCycleST`): the old
  word's field back to the ref, whose count the cascade only decrements,
  the ref surviving with its new word, and the execution's deletion (its
  slot still holding the old word) the projected one
  (`Deletion.reslot_held`), also for a receiver borrowed through a
  parent's field, with no counted reference of its own
  (`PutCycleST.derived`, `Deletion.keeps_reach` through an edge), and
  for a receiver kept by a parent's own edge, with no counted root, where
  `keeps_reach`'s premise fails and `Deletion.reslot` still applies
  (`PutCycleST.selfEdge`: the domain's `r ∉ F` is the weaker clause);
- **what the sequential results ask of an exchange**, each premise shown
  needed by a run meeting every other premise:
  - `IRun.seqSummaryX`'s exclusion of the caller's refs (`NeedFrame`: the
    exchanged ref a global, its frame broken);
  - `IRun.callGlobal_readsX`'s `RefSwapKeepsKept` (`NeedGlobal`: an
    exchange of a persistent global's word losing the keeping of the
    object it held, so `CallReads` fails after it), with a run where the
    premise holds and the theorem applies (`NeedGlobal.readsX_run`);
  - `IRun.globalFrameX`'s exclusion of the caller's refs (`NeedGlobal`:
    the exchanged persistent global, its body changed).
-/

namespace LeanObjectModelTests.RefST

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The single-threaded `Ref.set` as a code (REFST-SETTEST)

`MarkEvent.lean`'s `SwapSeq` on `SwapLiftST`'s single-threaded ref: called
with `v`, the code stores `v` in the global ref `g` (count 1, held by the
caller's frame), `lean_st_ref_swap` when `ref_maybe_mt` fails, and returns
the scalar `1`. -/

namespace SwapSeqST

open LeanObjectModelTests.MarkEvent.SwapLiftST
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)
open LeanObjectModelTests.RelySteps.RefSwapRetained (hf hf_eq)
open LeanObjectModelTests.RelySteps.RefSet (g₁)

/-- The code: from `[v]` at `V₀`, store `v` in `g` in place and return `1`. -/
def swapSpecST : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd io
    | .ok (r, V', rd') => args = [0x80] ∧ V = V₀ ∧ rd = readerOf lS ∧
        io = ⟨[.refSwap .swap 0x100 t], none⟩ ∧ r = 1 ∧ V' = t.view ∧ rd' = t.bytes
    | .abort => False
  globals := G

theorem entry_eq : CallState.entry [0x80] V₀ (readerOf lS) = cs := by
  have : argRefs [0x80] = mine₀ := funext fun q => by
    unfold argRefs mine₀
    by_cases h : q = 0x80
    · subst h; decide
    · have : ([0x80] : List Nat).count q = 0 := List.count_eq_zero.mpr (by simpa using h)
      simp [h, this]
  simp [CallState.entry, cs, this]

theorem t_held : t.held = resultRefs 1 := funext fun q => by
  show mine₀ q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q = resultRefs 1 q
  rw [show gS.2.refs = [] by decide, show ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] by decide]
  unfold mine₀ resultRefs
  by_cases h : q = 0x80
  · subst h; decide
  · have : ([0x80] : List Nat).count q = 0 := List.count_eq_zero.mpr (by simpa using h)
    simp [h, this, show IsScalar 1 by decide]

/-- The observation is sequential with its exchange admitted. -/
theorem obs_seqX : ICallObs.SeqX ⟨[.refSwap .swap 0x100 t], none⟩ cs :=
  ⟨trivial, fun _ h => nomatch h⟩

/-- **Legal among other threads** (`CodeSpec.LegalI`): its execution
sequential with its exchange (`obs_seqX`), its run the in-place store
(`IRun.refSwap` on the single-threaded path), ending holding nothing. -/
theorem legalI (E : RuntimeEnv A) : swapSpecST.LegalI E [0x80] V₀ (readerOf lS) := by
  refine ⟨fun io out hx => ?_, fun io out hx => ?_⟩
  · cases out with
    | abort => exact hx.elim
    | ok r =>
      obtain ⟨r, V', rd'⟩ := r
      have hio : io = ⟨[.refSwap .swap 0x100 t], none⟩ := hx.2.2.2.1
      subst hio
      exact ⟨hx, entry_eq ▸ obs_seqX⟩
  · cases out with
    | abort => exact hx.elim
    | ok r =>
      obtain ⟨r, V', rd'⟩ := r
      obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hx
      have hrun : IRun E G (CallState.entry [0x80] V₀ (readerOf lS)) [.refSwap .swap 0x100 t] t := by
        rw [entry_eq]; exact .refSwap effect (.nil _)
      refine ⟨⟨by decide, rfl, t, hrun, rfl, rfl, t_held, rfl, rfl⟩, ?_⟩
      simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request]

/-- At the end the ref holds `v`. -/
def P : Nat → RunState → Prop := fun _ τ => τ.g.V.heap 0x100 = some (gS.1, g₁.2)

/-- **The code's contract among other threads at `σ`** (`ILiftsAt`): its
one execution's run lifts (`IRun.iLifts`) through `RefSwapDom`'s
single-threaded branch: the caller's frame holds `g` (`0 < hf g`), and
the store keeps what the caller retains (`UpdateKeeps`). -/
theorem iLiftsAt (E : RuntimeEnv A) : ILiftsAt A [] QS QS hf E σ swapSpecST [0x80] V₀ (readerOf lS) P := by
  intro _ _ _ _ _ _ _ _ _
  refine ⟨legalI E, fun io r V₂ rd₂ hex => ?_⟩
  obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hex
  rw [entry_eq]
  have hA : σ.At cs :=
    ⟨rfl, rfl, rfl, fun _ => by simp [σ, cs], (fun _ h => nomatch h), (fun _ h => nomatch h),
      List.nodup_nil⟩
  have ht : σ.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ, V₀] at hb
  have hrun : IRun E G cs [.refSwap .swap 0x100 t] t := .refSwap effect (.nil _)
  refine hrun.iLifts (Ψ := []) (fun _ h => h) hA discipline (RunState.Laid.of_laid wf.laid) ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    ⟨(by decide), fun g hg => .inl (by subst hg; decide), fun o b ho hb => ?_,
      fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), GState.callIdle_nil rfl, by
        show (t.view.heap 0x100) = _; simp [t, LeanHeap.set]⟩⟩
  have : o = gS := by
    have : σ.g.V.heap 0x100 = some gS := rfl
    rw [this] at ho; cases ho; rfl
  subst this
  refine ⟨fun h => absurd h (by decide), fun _ => ⟨.inr (.inl (by decide)), ?_⟩⟩
  intro P R hm _ a oa hP _ _ _
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  subst hP
  exact .root (by decide)

/-- **The code's run from its sequential observation**
(`ILiftsAt.codeRunSeq`, through `ILifts.traceSeq`'s single-threaded
branch, `RefSwapEffect.ownRefUpd`): the call's own steps alone from `σ`,
ending at the store's view and bytes, holding nothing, `g` holding `v`. -/
theorem codeRunSeq (E : RuntimeEnv A) :
    ∃ c p τ, GRun (OwnStepM A [] QS QS hf) (fun _ _ _ _ => False) c p σ τ ∧
      τ.g.V = t.view ∧ τ.g.rd = t.bytes ∧ τ.mine = resultRefs 1 ∧ (∀ b, ¬ τ.mineTok b) ∧
      τ.g.CallIdle ∧ τ.g.V.heap 0x100 = some (gS.1, g₁.2) := by
  have hm : σ.mine = argRefs [0x80] := by
    have := congrArg CallState.held entry_eq; exact this.symm
  have ht : σ.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ, V₀] at hb
  exact ILiftsAt.codeRunSeq (fun _ h => h) (fun _ h h' => absurd h h') (iLiftsAt E) discipline
    (RunState.Laid.of_laid wf.laid) ht (GState.callIdle_nil rfl) rfl rfl hm (fun _ h => h) trivial
    ⟨[.refSwap .swap 0x100 t], none⟩ 1 t.view t.bytes ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (entry_eq ▸ obs_seqX)

end SwapSeqST

/-! ## A single-threaded take, then a put (`Ref.modify`'s protocol)

`SwapLiftST`'s ref `g`, holding the scalar `1`: `Ref.take g` leaves the
slot null and gives the call the scalar (no reference), and `Ref.put g v`
fills the null slot with `v`, the call's reference to `v` given up to
the ref. Both run on the single-threaded path (`0 < rc`), each its own
exchange (`IRun.refSwap`), and the run is sequential with them
(`CallEvent.SeqX`). This is the full-slot put's projection for a scalar
old word (REFST-PUTFULL): a take, then the put, with nothing to drop. A
swap or a take of the null slot between them is not an exchange
(`RefOp.Words`): it is the single-threaded `lean_internal_panic`, an
abort the contract permits (`ICallPost`, `CallEnd.internal`). -/

namespace TakePutST

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.MarkEvent.SwapLiftST
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)

private abbrev l₁ : List (Nat × Obj) := LeanObjectModelTests.MarkEvent.SwapLiftST.l₁

/-- `g` with its slot null. -/
def gN : Obj := (gS.1, .sealed .ref 16 [0])

def lK : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, gN)]

/-- After `Ref.take g`: the slot null, the call holding what it held
(the scalar it took carries no reference). -/
def tK : CallState :=
  ⟨{ V₀ with heap := V₀.heap.set 0x100 gN }, readerOf lK,
    fun q => mine₀ q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q, [], []⟩

/-- After `Ref.put g v`: the slot holding `v`, the call's reference to it
given up. -/
def tP : CallState :=
  ⟨{ tK.view with heap := tK.view.heap.set 0x100 (gN.1, .sealed .ref 16 [0x80]) }, readerOf l₁,
    fun q => tK.held q + gN.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

theorem writesK : WritesOnly (readerOf lS) (readerOf lK) 0x100 gS.extent := fun x hx => by
  have e1 : gS.encode.length = 16 := by decide
  have e2 : gN.encode.length = 16 := by decide
  have e3 : gS.extent = 16 := rfl
  show readerOf lK x = readerOf lS x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lS, lK, List.find?, h]
  · have h1 : ¬ x < 256 + gS.encode.length := by omega
    have h2 : ¬ x < 256 + gN.encode.length := by omega
    simp [readerOf, lS, lK, List.find?, h1, h2]

theorem writesP : WritesOnly (readerOf lK) (readerOf l₁) 0x100 gN.extent := fun x hx => by
  have e1 : gN.encode.length = 16 := by decide
  have e2 : (Obj.encode (gS.1, LeanObjectModelTests.RelySteps.RefSet.g₁.2)).length = 16 := by decide
  have e3 : gN.extent = 16 := rfl
  show readerOf l₁ x = readerOf lK x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lK, l₁, LeanObjectModelTests.MarkEvent.SwapLiftST.l₁, List.find?, h]
  · have h1 : ¬ x < 256 + gN.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (gS.1, LeanObjectModelTests.RelySteps.RefSet.g₁.2)).length := by omega
    simp [readerOf, lK, l₁, LeanObjectModelTests.MarkEvent.SwapLiftST.l₁, List.find?, h1, h2]

/-- `Ref.take g` on the single-threaded path: the scalar out, null in. -/
theorem effK : RefSwapEffect A G .take cs 0x100 tK :=
  ⟨gS, 16, 1, 0, readerOf lK, .root (.inr rfl), rfl, rfl, ⟨by decide, rfl⟩, .inr (by decide),
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide],
    writesK, by decide, rfl⟩

/-- `Ref.put g v` into the null slot, on the single-threaded path. -/
theorem effP : RefSwapEffect A G .put tK 0x100 tP :=
  ⟨gN, 16, 0, 0x80, readerOf l₁, .root (.inr rfl), by simp [tK, LeanHeap.set], rfl, ⟨rfl, by decide⟩,
    .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x80]).refs.count q ≤ mine₀ q + gS.2.refs.count q -
        (ObjBody.sealed .ref 16 [0]).refs.count q
      rw [show ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] by decide,
        show gS.2.refs = [] by decide, show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide]
      by_cases h : q = 0x80
      · subst h; decide
      · simp [mine₀, h, Ne.symm h],
    writesP, by decide, rfl⟩

/-- **The take and the put are a run of the contract** (`IRun`, two
single-threaded exchanges). -/
theorem run {E : RuntimeEnv A} : IRun E G cs [.refSwap .take 0x100 tK, .refSwap .put 0x100 tP] tP :=
  .refSwap effK (.refSwap effP (.nil _))

/-- **It is a sequential execution with its exchanges** (`CallEvent.SeqX`),
and not an exchange-free one (`CallEvent.Seq`). -/
theorem seqX : CallEvent.SeqX cs [.refSwap .take 0x100 tK, .refSwap .put 0x100 tP] := trivial

theorem not_seq : ¬ CallEvent.Seq cs [.refSwap .take 0x100 tK, .refSwap .put 0x100 tP] := id

/-- At its end `g` holds `v` and the call holds nothing: `Ref.set g v`'s
end (`SwapLiftST.t`'s view, bytes and references), by two exchanges. -/
theorem end_eq : tP.view.heap 0x100 = t.view.heap 0x100 ∧ tP.bytes = t.bytes ∧
    tP.held = t.held := by
  refine ⟨by simp [tP, t, LeanHeap.set]; exact ⟨rfl, rfl⟩, rfl, funext fun q => ?_⟩
  show mine₀ q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q +
      gN.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q =
    mine₀ q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q
  rw [show gS.2.refs = [] by decide, show gN.2.refs = [] by decide,
    show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide]
  simp

/-- At the end `g` holds `v`. -/
def Fin (τ : RunState) (_ : CallState) : Prop := τ.g.V.heap 0x100 = some (gS.1, .sealed .ref 16 [0x80])

open LeanObjectModelTests.RelySteps.RefSwapRetained (hf hf_eq) in
/-- **The take and the put lifted** (`IRun.iLifts`), each through
`RefSwapDom`'s single-threaded branch: the caller's frame holds `g`
(`0 < hf g`), and each store keeps what the caller retains
(`UpdateKeeps`: its protected box a root of its frame). -/
theorem lifts {E : RuntimeEnv A} :
    ILifts A [] QS QS hf G Fin σ cs [.refSwap .take 0x100 tK, .refSwap .put 0x100 tP] := by
  have hA : σ.At cs :=
    ⟨rfl, rfl, rfl, fun _ => by simp [σ, cs], (fun _ h => nomatch h), (fun _ h => nomatch h),
      List.nodup_nil⟩
  have ht : σ.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ, V₀] at hb
  have keep : ∀ g g' : GState, UpdateKeeps 0x100 hf ((QS, hf) :: []) g g' := by
    intro _ _ P R hm _ a _ hP _ _ _
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    subst hP
    exact .root (by decide)
  refine (run (E := E)).iLifts (Ψ := []) (fun _ h => h) hA discipline (RunState.Laid.of_laid wf.laid) ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    ⟨by decide, fun g hg => .inl (by subst hg; decide), fun o _ ho _ => ?_,
      fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), ⟨by decide, fun g hg => .inl (by subst hg; decide),
        fun o _ ho _ => ?_, fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), rfl⟩⟩⟩⟩
  · have : o = gS := by
      have : σ.g.V.heap 0x100 = some gS := rfl
      rw [this] at ho; cases ho; rfl
    subst this
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨.inr (.inl (by decide)), keep _ _⟩⟩
  · have : o = gN := by
      have : (σ.liftIn [] tK σ.g.raw σ.g.resv).g.V.heap 0x100 = some gN := rfl
      rw [this] at ho; cases ho; rfl
    subst this
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨.inr (.inl (by decide)), keep _ _⟩⟩

open LeanObjectModelTests.RelySteps.RefSwapRetained (hf) in
/-- **The lifted run** (`ILifts.trace`): the call's own two in-place
updates of `g` (`OwnRefUpd`), no other threads' step. -/
theorem trace {E : RuntimeEnv A} :
    ∃ τ, ILiftTrace A [] QS QS hf σ cs [.refSwap .take 0x100 tK, .refSwap .put 0x100 tP] τ := by
  have hA : σ.At cs :=
    ⟨rfl, rfl, rfl, fun _ => by simp [σ, cs], (fun _ h => nomatch h), (fun _ h => nomatch h),
      List.nodup_nil⟩
  have ht : σ.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ, V₀] at hb
  exact ILifts.trace (fun _ h => h) (fun _ h h' => absurd h h') (run (E := E)) (lifts (E := E))
    (fun _ _ _ _ _ _ => trivial) hA discipline (RunState.Laid.of_laid wf.laid) ht

/-- **A swap of the null slot is not an exchange** (`RefOp.Words`):
single-threaded, it is `lean_internal_panic`. -/
theorem not_swap_null (u : CallState) : ¬ RefSwapEffect A G .swap tK 0x100 u := by
  rintro ⟨o, size, v, v', rd', -, ho, hb, hw, -⟩
  simp [tK, LeanHeap.set] at ho
  subst ho
  simp [gN] at hb
  obtain ⟨-, rfl⟩ := hb
  exact hw.1 rfl

/-- Nor is a take of it. -/
theorem not_take_null (u : CallState) : ¬ RefSwapEffect A G .take tK 0x100 u := by
  rintro ⟨o, size, v, v', rd', -, ho, hb, hw, -⟩
  simp [tK, LeanHeap.set] at ho
  subst ho
  simp [gN] at hb
  obtain ⟨-, rfl⟩ := hb
  exact hw.1 rfl

/-- **The panic on a null slot is a permitted abort** (`ICallPost`): the
take's run, then the swap's `lean_internal_panic`, an internal failure
(`CallEnd.internal`). -/
theorem panic_post {E : RuntimeEnv A} (P : CallPolicy) :
    ICallPost E G P [0x80] V₀ (readerOf lS)
      ⟨[.refSwap .take 0x100 tK], some (.ordinary .internal)⟩ .abort :=
  ⟨tK, SwapSeqST.entry_eq ▸ .refSwap effK (.nil _), _, rfl, trivial⟩

/-- **A put into the full slot is not this effect** (`RefOp.Words`): the
full-slot put is projected as a take, then the put (`run`). -/
theorem not_put_full (u : CallState) : ¬ RefSwapEffect A G .put cs 0x100 u := by
  rintro ⟨o, size, v, v', rd', -, ho, hb, hw, -⟩
  have : o = gS := by
    have : cs.view.heap 0x100 = some gS := rfl
    rw [this] at ho; cases ho; rfl
  subst this
  simp [gS] at hb
  obtain ⟨-, rfl⟩ := hb
  exact absurd hw.1 (by decide)

end TakePutST

/-! ## The full-slot put, projected: take, drop, put (REFST-PUTFULL)

The single-threaded `lean_st_ref_put` into a full slot decrements the old
word, then stores the new one (io.cpp:1587-1591). That order is outside
`RefOp.Words` (a put fills a null slot, `not_put_full`); the adapter
projects it as a take of the old word, the call's drop of it, and the put
into the now null slot. The projection is exact when the receiver is
single-threaded and reachable from a reference counted outside the heap
besides the dropped one (so the drop's deletion neither frees it nor
reads its slot, `Deletion.reslot_held`; a
cascade back to it is `PutCycleST`), the drop non-reentrant (no finalizer
reaches the ref), and the old word reaching no task at a tracked count
(`TaskFree`, which `CallStep.drop` asks). Here the
old word is an object `w` at count 1, reached only through the slot, so
the drop frees it. The call ends with the effect of `lean_st_ref_put`: `w`
freed, the slot holding `v`, the call's reference to `v` given up. -/

namespace PutFullST

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)
open TakePutST (gN)

/-- `w`, single-threaded at count 1, with no field. -/
def wB : Obj := box 1

/-- `g`, single-threaded, holding `w`. -/
def gW : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

/-- `w` at `0x40` (count 1, held only by `g`'s slot), `v` at `0x80`, `g`
at `0x100`. -/
def lW : List (Nat × Obj) := [(0x40, wB), (0x80, box (-1)), (0x100, gW)]

def lK : List (Nat × Obj) := [(0x40, wB), (0x80, box (-1)), (0x100, gN)]

/-- After the put: `w`'s bytes stale (its block freed), `g` holding `v`. -/
def lP : List (Nat × Obj) := [(0x40, wB), (0x80, box (-1)), (0x100, (gN.1, .sealed .ref 16 [0x80]))]

def VW : AllocView := ⟨.ofList lW, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

/-- The call holds `v`; `g` is a global. -/
def sW : CallState := ⟨VW, readerOf lW, mine₀, [], []⟩

/-- After `Ref.take g`: the slot null, the call holding `w`. -/
def t₁ : CallState :=
  ⟨{ VW with heap := VW.heap.set 0x100 gN }, readerOf lK,
    fun q => mine₀ q + gW.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q, [], []⟩

/-- `w` freed. -/
def V₂ : AllocView :=
  { t₁.view with heap := t₁.view.heap.erase 0x40, blocks := t₁.view.blocks.filter fun b => b.1 ∉ [0x40] }

/-- After the call's drop of `w`. -/
def t₂ : CallState := ⟨V₂, t₁.bytes, fun q => t₁.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After `Ref.put g v` into the null slot. -/
def t₃ : CallState :=
  ⟨{ V₂ with heap := V₂.heap.set 0x100 (gN.1, .sealed .ref 16 [0x80]) }, readerOf lP,
    fun q => t₂.held q + gN.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

theorem H₁_some {c : Nat} {o : Obj} (h : t₁.view.heap c = some o) :
    (c = 0x40 ∧ o = wB) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gN) := by
  simp only [t₁, LeanHeap.set] at h
  split at h
  · next he => cases h; exact .inr (.inr ⟨he, rfl⟩)
  · next hne =>
    simp only [VW, lW, LeanHeap.ofList, List.lookup] at h
    split at h
    · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
    · split at h
      · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
      · split at h
        · next he => exact absurd (by simpa using he) hne
        · cases h

theorem writesK : WritesOnly (readerOf lW) (readerOf lK) 0x100 gW.extent := fun x hx => by
  have e1 : gW.encode.length = 16 := by decide
  have e2 : gN.encode.length = 16 := by decide
  have e3 : gW.extent = 16 := rfl
  show readerOf lK x = readerOf lW x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lW, lK, List.find?, h]
  · have h1 : ¬ x < 256 + gW.encode.length := by omega
    have h2 : ¬ x < 256 + gN.encode.length := by omega
    simp [readerOf, lW, lK, List.find?, h1, h2]

theorem writesP : WritesOnly (readerOf lK) (readerOf lP) 0x100 gN.extent := fun x hx => by
  have e1 : gN.encode.length = 16 := by decide
  have e2 : (Obj.encode (gN.1, .sealed .ref 16 [0x80])).length = 16 := by decide
  have e3 : gN.extent = 16 := rfl
  show readerOf lP x = readerOf lK x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lK, lP, List.find?, h]
  · have h1 : ¬ x < 256 + gN.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (gN.1, .sealed .ref 16 [0x80])).length := by omega
    simp [readerOf, lK, lP, List.find?, h1, h2]

/-- The take of `w`, on the single-threaded path: the call gains `g`'s
reference to `w`. -/
theorem effK : RefSwapEffect A G .take sW 0x100 t₁ :=
  ⟨gW, 16, 0x40, 0, readerOf lK, .root (.inr rfl), rfl, rfl, ⟨by decide, rfl⟩, .inr (by decide),
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide],
    writesK, by decide, rfl⟩

/-- `w`'s deletion at count 1: nothing else changes (`w` has no field,
and nothing else refers to it). -/
theorem delw : Deletion t₁.view.heap 0x40 [0x40] (t₁.view.heap.erase 0x40) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨wB, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases H₁_some hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨-1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  absent c hc := by
    show (if c = 0x40 then none else t₁.view.heap c) = none
    split
    · rfl
    · exact hc

/-- The call's drop of `w` frees it (`lean_dec_ref` at count 1). -/
theorem decw : DecRef 0x40 t₁.view t₁.bytes (.ok (V₂, t₁.bytes)) :=
  ⟨wB, rfl, by
    rw [show decRef (wB).1.rc = none by decide]
    refine ⟨[0x40], _, delw, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    have hc'' : t₁.view.heap c = some o' := by
      have : c ≠ 0x40 := by rintro rfl; cases hc'
      simpa [LeanHeap.erase, this] using hc'
    rw [hc] at hc''; cases hc''; exact absurd rfl hne⟩

theorem taskFree : TaskFree t₁.view.heap 0x40 := fun _ _ o ho _ => by
  rcases H₁_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem refs_v : ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] := by decide

/-- The put of `v` into the null slot, on the single-threaded path. -/
theorem effP : RefSwapEffect A G .put t₂ 0x100 t₃ :=
  ⟨gN, 16, 0, 0x80, readerOf lP, .root (.inr rfl), rfl, rfl, ⟨rfl, by decide⟩, .inr (by decide),
    fun q => by
      rw [refs_v]
      by_cases h : q = 0x80
      · subst h; decide
      · rw [List.count_eq_zero.mpr (by simpa using h)]; exact Nat.zero_le _,
    writesP, by decide, rfl⟩

/-- **The projection is a run of the contract** (`IRun`): the take, the
call's freeing drop (`CallStep.drop`), the put. -/
theorem run {E : RuntimeEnv A} :
    IRun E G sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] t₃ :=
  .refSwap effK (.own (.drop (by decide) taskFree decw) (.refSwap effP (.nil _)))

/-- **It is a sequential execution with its exchanges** (`CallEvent.SeqX`). -/
theorem seqX : CallEvent.SeqX sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] := trivial

/-- **Its end is the full-slot put's**: `w` freed (its object and its
block), `g` holding `v`, and the call holding nothing. -/
theorem end_eq : t₃.view.heap 0x40 = none ∧ (0x40, 16) ∉ t₃.view.blocks ∧
    t₃.view.heap 0x100 = some (gW.1, .sealed .ref 16 [0x80]) ∧ ∀ q, t₃.held q = 0 := by
  refine ⟨rfl, by decide, rfl, fun q => ?_⟩
  show mine₀ q + gW.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q -
      (if q = 0x40 then 1 else 0) + gN.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q = 0
  rw [refs_v, show gW.2.refs = [0x40] by decide, show gN.2.refs = [] by decide,
    show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide]
  unfold mine₀
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x80
    · subst h2; decide
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-! ### The projection lifted

The caller's frame holds `g` (`hfW`), the call `v`; no thread holds `w`
but `g`'s slot. The take and the put are each lifted through
`RefSwapDom`'s single-threaded branch (the caller's frame holding `g`),
and the drop between them as the call's own drop, which frees `w`. -/

/-- No level protects anything. -/
abbrev QW : Nat → Prop := fun _ => False

/-- The caller's frame holds `g`. -/
def hfW : Nat → Nat := heldOf [(0x100, 1)]

/-- Every thread's references: the call's to `v`, the caller's frame's to
`g`. -/
def hlW : List (Nat × Nat) := [(0x80, 1), (0x100, 1)]

def σW : RunState :=
  ⟨⟨VW, readerOf lW, heldOf hlW, [], [], [], [], [], [], []⟩, mine₀,
      fun _ => False, fun _ => False, none⟩

theorem VW_heap {c : Nat} {o : Obj} (h : VW.heap c = some o) :
    (c = 0x40 ∧ o = wB) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gW) := by
  simp only [VW, lW, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wfW : VW.WF A (readerOf lW) := by
  have hok : HeapListOK A lW := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [VW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases VW_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem leW (q : Nat) : σW.mine q + hfW q ≤ σW.g.held q := by
  show mine₀ q + heldOf [(0x100, 1)] q ≤ heldOf hlW q
  unfold mine₀
  by_cases h1 : q = 0x80
  · subst h1; decide
  · by_cases h2 : q = 0x100
    · subst h2; decide
    · simp [heldOf, hlW, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1]

theorem disciplineW : Discipline QW hfW σW where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv VW (heldOf hlW) [] [] from
    ⟨globalCount_of_check (l := lW) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_ofList lW
  markHeld_le := RunState.markHeld_le_of_nil rfl leW
  committed := RunState.committed_of_nil rfl leW
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lW
  present _ ha := ha.elim
  notDeleting _ _ h := by cases h
  retained _ _ ha _ _ := ha.elim
  owned _ _ ha _ _ := ha.elim
  staleSource _ _ h := absurd h (by simp [σW])
  pendingEdge := .of_nil (by simp [σW]) fun _ _ => by simp [σW]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- At the end `w` is freed and `g` holds `v`. -/
def FinW (τ : RunState) (_ : CallState) : Prop :=
  τ.g.V.heap 0x40 = none ∧ τ.g.V.heap 0x100 = some (gN.1, .sealed .ref 16 [0x80])

theorem keepW (g g' : GState) : UpdateKeeps 0x100 hfW ((QW, hfW) :: []) g g' := by
  intro P R hm _ a _ hP _ _ _
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact hP.elim

theorem hAW : σW.At sW :=
  ⟨rfl, rfl, rfl, fun _ => by simp [σW, sW], (fun _ h => nomatch h), (fun _ h => nomatch h),
    List.nodup_nil⟩

theorem htW : σW.g.TokensOK := by
  refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
  simp [σW, VW] at hb

/-- **The projection lifted** (`IRun.iLifts`): the take and the put through
`RefSwapDom`'s single-threaded branch (`0 < hfW g`), the drop between them
from the lift's conditions after the take (`LiftAt`): the call reads `w`,
allocator-backed, its count in range. -/
theorem lifts {E : RuntimeEnv A} :
    ILifts A [] QW QW hfW G FinW σW sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] := by
  refine (run (E := E)).iLifts (Ψ := []) (fun _ h => h) hAW disciplineW (RunState.Laid.of_laid wfW.laid) htW
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    ⟨fun h => h, fun g hg => .inl (by subst hg; decide), fun o _ ho _ => ?_,
      fun hd₁ _ _ hA₁ => ⟨fun _ _ _ => ?_, fun _ _ _ _ _ =>
        ⟨fun h => h, fun g hg => .inl (by subst hg; decide), fun o _ ho _ => ?_,
          fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), rfl, rfl⟩⟩⟩⟩
  · change sW.view.heap 0x100 = some o at ho
    rw [show sW.view.heap 0x100 = some gW from rfl] at ho
    cases ho
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨.inr (.inl (by decide)), keepW _ _⟩⟩
  · refine ⟨hd₁.callReads_of_at hA₁ (fun g hg => .inl (by subst hg; decide)), fun c _ o ho _ => ?_,
      fun g hg => .inl (by subst hg; decide), fun _ _ h => h.elim, fun c o ho => ?_⟩
    · rcases H₁_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
    · rcases H₁_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)
  · change t₂.view.heap 0x100 = some o at ho
    rw [show t₂.view.heap 0x100 = some gN from rfl] at ho
    cases ho
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨.inr (.inl (by decide)), keepW _ _⟩⟩

/-- **The lifted run** (`ILifts.trace`): the call's own in-place update
of `g` (the take), its own freeing drop of `w`, its own in-place update
(the put), no other threads' step. -/
theorem trace {E : RuntimeEnv A} :
    ∃ τ, ILiftTrace A [] QW QW hfW σW sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] τ :=
  ILifts.trace (fun _ h => h) (fun _ h h' => absurd h h') (run (E := E)) (lifts (E := E))
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) hAW disciplineW (RunState.Laid.of_laid wfW.laid) htW

/-- **The full-slot put is not an exchange** (`RefOp.Words`): from `sW`,
the slot holds `w`. -/
theorem not_put_full (u : CallState) : ¬ RefSwapEffect A G .put sW 0x100 u := by
  rintro ⟨o, size, v, v', rd', -, ho, hb, hw, -⟩
  have : o = gW := by
    have : sW.view.heap 0x100 = some gW := rfl
    rw [this] at ho; cases ho; rfl
  subst this
  simp [gW] at hb
  obtain ⟨-, rfl⟩ := hb
  exact absurd hw.1 (by decide)

end PutFullST

/-! ## The full-slot put through a cycle (REFST-PUTFULL)

The old word `w` owns an edge back to the ref `r`: `r` at count 2 (the
caller's frame's reference and `w`'s field) holds `w` at count 1. The
projected drop of `w` frees `w`, and its cascade walks back to `r`, which
it only decrements, `2` to `1`: `r` is held besides the dropped reference
(by the caller's frame), so the cascade stops at it (`Deletion.keeps_reach`).
`r` survives holding its new word `v` (`end_eq`). The execution's
deletion, on the heap whose `r` still holds `w` (`lean_st_ref_put` stores
`v` only after the decrement), frees the same objects, not `r`, and ends
as the projected one but for `r`'s slot (`execution`,
`Deletion.reslot_held`): the cascade never reads `r`'s slot. -/

namespace PutCycleST

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)

/-- `w`, single-threaded at count 1, its one field `r`. -/
def wC : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

/-- `r`, single-threaded at count 2, holding `w`. -/
def rW : Obj := (⟨2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

/-- `r` after the take: its slot null. -/
def rN : Obj := (rW.1, .sealed .ref 16 [0])

/-- `r` after the drop of `w`: count 1, its slot null. -/
def rN1 : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0])

/-- `w` at `0x40` (held only by `r`'s slot), `v` at `0x80`, `r` at `0x100`
(held by the caller's frame and by `w`'s field). -/
def lW : List (Nat × Obj) := [(0x40, wC), (0x80, box (-1)), (0x100, rW)]

def lK : List (Nat × Obj) := [(0x40, wC), (0x80, box (-1)), (0x100, rN)]

/-- After the put: `w`'s bytes stale (its block freed), `r` at count 1
holding `v`. -/
def lP : List (Nat × Obj) :=
  [(0x40, wC), (0x80, box (-1)), (0x100, (rN1.1, .sealed .ref 16 [0x80]))]

def VW : AllocView := ⟨.ofList lW, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

/-- The call holds `v`; `r` is a global. -/
def sW : CallState := ⟨VW, readerOf lW, mine₀, [], []⟩

/-- After `Ref.take r`: the slot null, the call holding `w`. -/
def t₁ : CallState :=
  ⟨{ VW with heap := VW.heap.set 0x100 rN }, readerOf lK,
    fun q => mine₀ q + rW.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q, [], []⟩

/-- `w` freed, `r` decremented by its field. -/
def H₂ : LeanHeap := (t₁.view.heap.erase 0x40).set 0x100 rN1

def rd₂ : ByteReader := writeBytes (readerOf lK) 0x100 (rcBytes 1)

def V₂ : AllocView :=
  { t₁.view with heap := H₂, blocks := t₁.view.blocks.filter fun b => b.1 ∉ [0x40] }

/-- After the call's drop of `w`. -/
def t₂ : CallState := ⟨V₂, rd₂, fun q => t₁.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After `Ref.put r v` into the null slot. -/
def t₃ : CallState :=
  ⟨{ V₂ with heap := V₂.heap.set 0x100 (rN1.1, .sealed .ref 16 [0x80]) }, readerOf lP,
    fun q => t₂.held q + rN1.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

theorem t₁_heap : t₁.view.heap = LeanHeap.ofList lK := funext fun c => by
  show (if c = 0x100 then some rN else LeanHeap.ofList lW c) = LeanHeap.ofList lK c
  by_cases h : c = 0x100
  · subst h; rfl
  · simp [LeanHeap.ofList, lW, lK, List.lookup, beq_false_of_ne h, h]

theorem H₁_some {c : Nat} {o : Obj} (h : t₁.view.heap c = some o) :
    (c = 0x40 ∧ o = wC) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = rN) := by
  rw [t₁_heap] at h
  simp only [LeanHeap.ofList, lK, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem writesK : WritesOnly (readerOf lW) (readerOf lK) 0x100 rW.extent := fun x hx => by
  have e1 : rW.encode.length = 16 := by decide
  have e2 : rN.encode.length = 16 := by decide
  have e3 : rW.extent = 16 := rfl
  show readerOf lK x = readerOf lW x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lW, lK, List.find?, h]
  · have h1 : ¬ x < 256 + rW.encode.length := by omega
    have h2 : ¬ x < 256 + rN.encode.length := by omega
    simp [readerOf, lW, lK, List.find?, h1, h2]

/-- The take of `w`, on the single-threaded path: the call gains `r`'s
reference to `w`. -/
theorem effK : RefSwapEffect A G .take sW 0x100 t₁ :=
  ⟨rW, 16, 0x40, 0, readerOf lK, .root (.inr rfl), rfl, rfl, ⟨by decide, rfl⟩, .inr (by decide),
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide],
    writesK, by decide, rfl⟩

/-- `w`'s deletion at count 1, its field's drop leaving `r` at 1. -/
theorem delC : Deletion t₁.view.heap 0x40 [0x40] H₂ where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨wC, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases H₁_some hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨-1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  absent c hc := by
    have hc' : c ≠ 0x100 := by rintro rfl; rw [t₁_heap] at hc; cases hc
    show (if c = 0x100 then some rN1 else if c = 0x40 then none else t₁.view.heap c) = none
    simp only [hc', ite_false]
    split
    · rfl
    · exact hc

theorem rcB1 : (rcBytes 1).length = 4 := by decide

/-- The call's drop of `w` frees it (`lean_dec_ref` at count 1), and its
cascade decrements `r`. -/
theorem decw : DecRef 0x40 t₁.view t₁.bytes (.ok (V₂, rd₂)) :=
  ⟨wC, rfl, by
    rw [show decRef (wC).1.rc = none by decide]
    refine ⟨[0x40], H₂, delC, rfl, fun x _ _ h3 => ?_, fun c o o' hc hc' hne => ?_⟩
    · have hx := h3 0x100 rN rN1 (by rw [t₁_heap]; rfl) rfl (by decide)
      exact writeBytes_writesOnly (readerOf lK) 0x100 (rcBytes 1) x (by rw [rcB1]; exact hx)
    · rcases H₁_some hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hc'
      · cases hc'; exact absurd rfl hne
      · cases hc'
        show BytesAt (writeBytes (readerOf lK) 0x100 (rcBytes 1)) 0x100 (rcBytes 1)
        exact writeBytes_bytesAt _ _ _⟩

theorem taskFree : TaskFree t₁.view.heap 0x40 := fun _ _ o ho _ => by
  rcases H₁_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem refs_v : ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] := by decide

theorem writesP : WritesOnly rd₂ (readerOf lP) 0x100 rN1.extent := fun x hx => by
  have e1 : rN.encode.length = 16 := by decide
  have e2 : (Obj.encode (rN1.1, .sealed .ref 16 [0x80])).length = 16 := by decide
  have e3 : rN1.extent = 16 := rfl
  have hw : rd₂ x = readerOf lK x :=
    writeBytes_writesOnly (readerOf lK) 0x100 (rcBytes 1) x (by rw [rcB1]; omega)
  rw [hw]
  show readerOf lP x = readerOf lK x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lK, lP, List.find?, h]
  · have h1 : ¬ x < 256 + rN.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (rN1.1, .sealed .ref 16 [0x80])).length := by omega
    simp [readerOf, lK, lP, List.find?, h1, h2]

/-- The put of `v` into the null slot, on the single-threaded path (`r`
at count 1). -/
theorem effP : RefSwapEffect A G .put t₂ 0x100 t₃ :=
  ⟨rN1, 16, 0, 0x80, readerOf lP, .root (.inr rfl), rfl, rfl, ⟨rfl, by decide⟩, .inr (by decide),
    fun q => by
      rw [refs_v]
      by_cases h : q = 0x80
      · subst h; decide
      · rw [List.count_eq_zero.mpr (by simpa using h)]; exact Nat.zero_le _,
    writesP, by decide, rfl⟩

/-- **The projection is a run of the contract** (`IRun`): the take, the
call's freeing drop through the cycle (`CallStep.drop`), the put. -/
theorem run {E : RuntimeEnv A} :
    IRun E G sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] t₃ :=
  .refSwap effK (.own (.drop (by decide) taskFree decw) (.refSwap effP (.nil _)))

theorem seqX : CallEvent.SeqX sW [.refSwap .take 0x100 t₁, .own t₂, .refSwap .put 0x100 t₃] := trivial

/-- **`r` survives holding its new word**: `w` freed, `r` at count 1
holding `v`, and the call holding nothing. -/
theorem end_eq : t₃.view.heap 0x40 = none ∧
    t₃.view.heap 0x100 = some (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x80]) ∧
    ∀ q, t₃.held q = 0 := by
  refine ⟨rfl, rfl, fun q => ?_⟩
  show mine₀ q + rW.2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q -
      (if q = 0x40 then 1 else 0) + rN1.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q = 0
  rw [refs_v, show rW.2.refs = [0x40] by decide, show rN1.2.refs = [] by decide,
    show ObjBody.refs (.sealed .ref 16 [0]) = [] by decide]
  unfold mine₀
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x80
    · subst h2; decide
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-! ### The execution's deletion

The references outside the heap after the take: the call's to `w` and
to `v`, the caller's frame's to `r`. -/

def extC : Nat → Nat := heldOf [(0x40, 1), (0x80, 1), (0x100, 1)]

theorem sound₁ : RCSoundMT t₁.view.heap extC := by
  rw [t₁_heap]
  exact RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := lK) (by decide)) (by decide)

/-- The execution's heap at the drop is the projected one with `r`'s slot
holding `w`: `lean_st_ref_put` has not stored yet. -/
theorem real_heap : t₁.view.heap.set 0x100 rW = sW.view.heap := funext fun c => by
  by_cases h : c = 0x100
  · subst h; rfl
  · show (if c = 0x100 then some rW else if c = 0x100 then some rN else VW.heap c) = VW.heap c
    simp [h]

/-- **The execution's deletion is the projected one** (`Deletion.reslot_held`):
on the heap whose `r` still holds `w`, the drop of `w` frees `w` only,
its cascade decrementing `r` and not freeing it, and ends as the
projected deletion with `r`'s slot holding `w` until the store. -/
theorem execution : 0x100 ∉ [0x40] ∧ ∃ rc', H₂ 0x100 = some ({ rN.1 with rc := rc' }, rN.2) ∧
    Deletion sW.view.heap 0x40 [0x40] (H₂.set 0x100 ({ rW.1 with rc := rc' }, rW.2)) := by
  rw [← real_heap]
  exact Deletion.reslot_held sound₁ delC (by decide) (.root (by decide)) (by rw [t₁_heap]; rfl) rfl

/-! ### A derived borrow (`Deletion.keeps_reach` through an edge)

The receiver held only through a field of a parent `p` the caller holds
(a borrow derived from `p`'s field): `r` has no counted reference of its
own outside the heap (`not_root`), and it is reachable from `p`'s, so the
drop of `w` still frees `w` alone, `r` decremented `2` to `1` (`p`'s
field and `w`'s), and the deletion on the heap whose `r` still holds `w`
is the projected one (`derived`). -/

/-- `p`, single-threaded at count 1 (the caller's), its one field `r`. -/
def pP : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

/-- `w` at `0x40`, `r` at `0x100` (its slot null after the take, held by
`w`'s and `p`'s fields), `p` at `0x200`. -/
def lD : List (Nat × Obj) := [(0x40, wC), (0x100, rN), (0x200, pP)]

/-- The call holds the taken `w`; the caller holds `p`, not `r`. -/
def extD : Nat → Nat := heldOf [(0x40, 1), (0x200, 1)]

def HD' : LeanHeap := ((LeanHeap.ofList lD).erase 0x40).set 0x100 rN1

theorem HD_some {c : Nat} {o : Obj} (h : LeanHeap.ofList lD c = some o) :
    (c = 0x40 ∧ o = wC) ∨ (c = 0x100 ∧ o = rN) ∨ (c = 0x200 ∧ o = pP) := by
  simp only [LeanHeap.ofList, lD, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem delD : Deletion (LeanHeap.ofList lD) 0x40 [0x40] HD' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨wC, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases HD_some hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  absent c hc := by
    have hc' : c ≠ 0x100 := by rintro rfl; cases hc
    show (if c = 0x100 then some rN1 else if c = 0x40 then none else LeanHeap.ofList lD c) = none
    simp only [hc', ite_false]
    split
    · rfl
    · exact hc

theorem soundD : RCSoundMT (LeanHeap.ofList lD) extD :=
  RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := lD) (by decide)) (by decide)

/-- `r` has no counted reference of its own besides the dropped one. -/
theorem not_root : ¬ single 0x40 0x100 < extD 0x100 := by decide

/-- **The derived borrow's receiver is kept and its slot unread**: `r` is
reachable from `p`'s counted reference through `p`'s field
(`Reachable.edge`), so the deletion does not free it, and it is the
deletion on the heap whose `r` still holds `w`, with `r`'s slot put back. -/
theorem derived : 0x100 ∉ [0x40] ∧ ∃ rc', HD' 0x100 = some ({ rN.1 with rc := rc' }, rN.2) ∧
    Deletion ((LeanHeap.ofList lD).set 0x100 rW) 0x40 [0x40]
      (HD'.set 0x100 ({ rW.1 with rc := rc' }, rW.2)) :=
  Deletion.reslot_held soundD delD (by decide)
    (.edge (a := 0x200) (o := pP) (.root (by decide)) rfl (by decide)) rfl rfl

/-! ### A receiver kept with no counted root (`Deletion.reslot` without `keeps_reach`)

Codex's case: the parent `p` is kept only by its own edge (a
single-threaded cycle of one) and refers to `r`; `r` holds `w`, which
refers back to `r`; the put comes through an alias that owns nothing, so
after the take only the call's `w` is counted outside the heap.
`keeps_reach`'s premise fails (`selfEdge_no_reach`: no object is a
qualifying root), yet the drop frees `w` alone, `r` decremented `2` to
`1`, and `Deletion.reslot` still gives the deletion on the heap whose `r`
holds `w` (`selfEdge`). So the reachability premise is strictly stronger
than the domain's `r ∉ F`. -/

/-- `p`, single-threaded at count 1, referring to itself and to `r`. -/
def pS : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x200, 0x100] [])

def lS : List (Nat × Obj) := [(0x40, wC), (0x100, rN), (0x200, pS)]

/-- Only the call's taken `w` is counted outside the heap. -/
def extS : Nat → Nat := heldOf [(0x40, 1)]

def HS' : LeanHeap := ((LeanHeap.ofList lS).erase 0x40).set 0x100 rN1

theorem HS_some {c : Nat} {o : Obj} (h : LeanHeap.ofList lS c = some o) :
    (c = 0x40 ∧ o = wC) ∨ (c = 0x100 ∧ o = rN) ∨ (c = 0x200 ∧ o = pS) := by
  simp only [LeanHeap.ofList, lS, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem delS : Deletion (LeanHeap.ofList lS) 0x40 [0x40] HS' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨wC, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases HS_some hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  absent c hc := by
    have hc' : c ≠ 0x100 := by rintro rfl; cases hc
    show (if c = 0x100 then some rN1 else if c = 0x40 then none else LeanHeap.ofList lS c) = none
    simp only [hc', ite_false]
    split
    · rfl
    · exact hc

/-- The counts are sound: `p`'s count is its own edge. -/
theorem soundS : RCSoundMT (LeanHeap.ofList lS) extS :=
  RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := lS) (by decide)) (by decide)

/-- No object is counted outside the heap besides the dropped reference. -/
theorem selfEdge_no_root (q : Nat) : ¬ single 0x40 q < extS q := by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [single, extS, heldOf, List.lookup, h, beq_false_of_ne h]

/-- **`keeps_reach`'s premise fails**: `r` is reachable from no
qualifying root. -/
theorem selfEdge_no_reach :
    ¬ Reachable (LeanHeap.ofList lS) (fun q => single 0x40 q < extS q) 0x100 := fun h => by
  generalize (0x100 : Nat) = c at h
  induction h with
  | root h => exact selfEdge_no_root _ h
  | edge _ _ _ ih => exact ih

/-- **`Deletion.reslot` still applies** (the domain's `r ∉ F`): the drop
frees `w` alone, `r` decremented, and the deletion on the heap whose `r`
still holds `w` is the projected one with `r`'s slot put back. -/
theorem selfEdge : 0x100 ∉ [0x40] ∧ ∃ rc', HS' 0x100 = some ({ rN.1 with rc := rc' }, rN.2) ∧
    Deletion ((LeanHeap.ofList lS).set 0x100 rW) 0x40 [0x40]
      (HS'.set 0x100 ({ rW.1 with rc := rc' }, rW.2)) :=
  ⟨by decide, delS.reslot (by decide) rfl rfl⟩

end PutCycleST

/-! ## What the sequential frame asks of an exchange (`IRun.seqSummaryX`)

A sequential run's frame (`StepFrame`) keeps what the caller's references
reach. An exchange changes its ref's body, so `IRun.seqSummaryX` asks
that no exchanged ref be the caller's (`¬ Protected`). The premise is
needed: `SwapLiftST`'s ref `g` is a global, so the caller's frame holds a
reference to it (`CallInv.globals`). The run, from a state meeting the
call's invariant, is sequential with its exchange, and its end is out of
the frame. -/

namespace NeedFrame

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.MarkEvent.SwapLiftST
open LeanObjectModelTests.MarkEvent.SwapLift (mine₀ G)

/-- The caller's frame: the box at `0x40` and `g`'s variable. -/
def F : CallFrame := ⟨heldOf [(0x40, 1), (0x100, 1)], []⟩

theorem storage : DropStorage V₀ (fun q => 0 < argRefs [0x80] q ∨ G q) := fun c _ o ho _ => by
  rcases V₀_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩

/-- **The call's invariant at its entry** (`CallInv`). -/
theorem inv : CallInv A F G cs :=
  SwapSeqST.entry_eq ▸ entryOK_of wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := lS) (by decide)) (by decide))
    (fun a ha _ => by simp at ha; subst ha; rfl)
    (fun q hq => by
      by_cases h1 : q = 0x40
      · subst h1; rfl
      · by_cases h2 : q = 0x100
        · subst h2; rfl
        · simp [F, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2] at hq)
    (fun g hg => by subst hg; decide) (fun _ h => nomatch h) storage

/-- `g` is the caller's (`Protected`): its variable's reference. -/
theorem protected_g : Protected F cs.view.heap 0x100 := .root (by decide)

/-- **The frame fails at the exchange's end**: `g`'s body changed. -/
theorem not_frame : ¬ StepFrame F cs t := fun h => by
  have := h.shape 0x100 protected_g
  unfold SameShape at this
  revert this; decide

/-- **`IRun.seqSummaryX`'s exclusion of the caller's refs is needed**:
with the invariant, the run and its sequential observation, the exchanged
`g` is the caller's, and the frame fails. -/
theorem needs_unprotected {E : RuntimeEnv A} :
    CallInv A F G cs ∧ IRun E G cs [.refSwap .swap 0x100 t] t ∧
      CallEvent.SeqX cs [.refSwap .swap 0x100 t] ∧
      0x100 ∈ CallEvent.refs [.refSwap .swap 0x100 t] ∧ Protected F cs.view.heap 0x100 ∧
      ¬ StepFrame F cs t :=
  ⟨inv, .refSwap effect (.nil _), trivial, by simp [CallEvent.refs], protected_g, not_frame⟩

end NeedFrame

/-! ## What the global results ask of an exchange (`IRun.callGlobal_readsX`, `IRun.globalFrameX`)

A persistent ref `x` (count 0, at `0x100`), a global, holds the box `c`
(`0x40`, at the multi-threaded count `-n`). The other threads hold `n`
references to `c` (`ext`), all of them outside the call (the base `B`).
One of them is acquired with its increment pending (`incPending c`, the
ledger `L`), so `c`'s count is its references, less one. The call
exchanges `x`'s word for the scalar `1` (`Ref.swap x 1` on the atomic
path, a persistent receiver; the swap prefix of `Ref.set x 1`, before its
drop of the displaced `c`), taking `x`'s reference to `c` into its own
hands. The runs end at the swap, where the call still holds `c`.

- **At `n = 1`, the swap loses `c`'s keeping.** Before it, `c` is kept by
  `x`'s edge (`Kept.edge`, its balance `1 - 1 = 0`). After it, no edge
  keeps `c`, and the balance cannot fund a root. `IRun.callGlobal_readsX`'s
  premise (`CallEvent.SwapsAll RefSwapKeepsKept`) fails, and so does its
  conclusion's `CallReads`. Every other premise holds.
- **At `n = 2`, the swap keeps it** (`c` a funded root, before and after),
  and `IRun.callGlobal_readsX` gives the invariant and `CallReads` at the
  end.
- **The exchanged `x` is the caller's** (`GlobalProtected`, its
  variable's reference), and its body changes, so the frame fails.
  `IRun.globalFrameX`'s exclusion is needed: every other premise holds. -/

namespace NeedGlobal

open LeanObjectModelTests.RelySteps (box)

abbrev G : Nat → Prop := (· = 0x100)

/-- The persistent ref, holding `c`. -/
def xP : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

/-- It, holding the scalar `1`. -/
def xP' : Obj := (xP.1, .sealed .ref 16 [1])

def l (n : Nat) : List (Nat × Obj) := [(0x40, box (-(n : Int))), (0x100, xP)]

def l' (n : Nat) : List (Nat × Obj) := [(0x40, box (-(n : Int))), (0x100, xP')]

def V (n : Nat) : AllocView := ⟨.ofList (l n), [], [(0x40, 16), (0x100, 16)]⟩

def ext (n : Nat) : Nat → Nat := heldOf [(0x40, n), (0x100, 1)]

def B (n : Nat) : Nat → Nat := heldOf [(0x40, n)]

def L : List InFlight := [.incPending 0x40]

/-- The call holding nothing. -/
def s (n : Nat) : CallState := ⟨V n, readerOf (l n), fun _ => 0, [], []⟩

/-- After the swap of `1` into `x`: the call holding `x`'s reference to
`c` (the displaced word, not yet dropped). -/
def t (n : Nat) : CallState :=
  ⟨{ V n with heap := (V n).heap.set 0x100 xP' }, readerOf (l' n),
    fun q => (s n).held q + xP.2.refs.count q - (ObjBody.sealed .ref 16 [1]).refs.count q, [], []⟩

abbrev evs (n : Nat) : List CallEvent := [.refSwap .swap 0x100 (t n)]

theorem V_heap {n c : Nat} {o : Obj} (h : (V n).heap c = some o) :
    (c = 0x40 ∧ o = box (-(n : Int))) ∨ (c = 0x100 ∧ o = xP) := by
  simp only [V, l, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem t_heap {n c : Nat} {o : Obj} (h : (t n).view.heap c = some o) :
    (c = 0x40 ∧ o = box (-(n : Int))) ∨ (c = 0x100 ∧ o = xP') := by
  simp only [t, LeanHeap.set] at h
  split at h
  · next he => cases h; exact .inr ⟨he, rfl⟩
  · next hne =>
    rcases V_heap h with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact absurd rfl hne

theorem writes (n : Nat) (hn : n = 1 ∨ n = 2) :
    WritesOnly (readerOf (l n)) (readerOf (l' n)) 0x100 xP.extent := fun x hx => by
  have e1 : xP.encode.length = 16 := by decide
  have e2 : xP'.encode.length = 16 := by decide
  have e3 : xP.extent = 16 := rfl
  show readerOf (l' n) x = readerOf (l n) x
  rcases hn with rfl | rfl <;>
  · rcases hx with hx | hx
    · have h : ¬ 256 ≤ x := by omega
      simp [readerOf, l, l', List.find?, h]
    · have h1 : ¬ x < 256 + xP.encode.length := by omega
      have h2 : ¬ x < 256 + xP'.encode.length := by omega
      simp [readerOf, l, l', List.find?, h1, h2]

/-- The swap of `1` into `x` on the atomic path (a persistent receiver):
`c` out, the scalar in. -/
theorem effect (n : Nat) (hn : n = 1 ∨ n = 2) : RefSwapEffect A G .swap (s n) 0x100 (t n) := by
  refine ⟨xP, 16, 0x40, 1, readerOf (l' n), .root (.inr rfl), rfl, rfl, ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inl (by decide))⟩,
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [1]) = [] by decide], writes n hn, ?_, rfl⟩
  rcases hn with rfl | rfl <;> decide

theorem run {E : RuntimeEnv A} (n : Nat) (hn : n = 1 ∨ n = 2) : IRun E G (s n) (evs n) (t n) :=
  .refSwap (effect n hn) (.nil _)

theorem seqX (n : Nat) : CallEvent.SeqX (s n) (evs n) := trivial

/-- **The call's state over the global invariant** (`CallGlobal`): `c`'s
count `n` is its `n` references outside the call and `x`'s edge, less the
pending increment. -/
theorem callGlobal (n : Nat) (hn : n = 1 ∨ n = 2) : CallGlobal (ext n) (L ++ []) [] (s n) [] where
  inv := by
    have hh : (fun q => ext n q + (s n).held q) = heldOf [(0x40, n), (0x100, 1)] := funext fun _ => rfl
    rw [hh]
    refine ⟨?_, fun _ h => nomatch h⟩
    rcases hn with rfl | rfl
    · exact globalCount_of_check (l := l 1) (by decide)
    · exact globalCount_of_check (l := l 2) (by decide)
  skips := UntrackedSkips.nil _
  objs c o ho := by
    rcases V_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨by unfold RcRange; decide, by decide⟩
    · exact ⟨by unfold RcRange; decide, by decide⟩
  raw_pending _ h := nomatch h
  raw_pos _ h := nomatch h
  raw_free _ h := nomatch h
  raw_nodup := List.nodup_nil
  resv_pending _ h := nomatch h
  resv_nodup := List.nodup_nil
  resv_raw _ h := nomatch h

theorem hG (n : Nat) : ∀ g, G g → 0 < ext n g := fun g hg => by subst hg; simp [ext, heldOf, List.lookup]

theorem hB (n : Nat) : ∀ q, B n q ≤ ext n q := fun q => by
  by_cases h1 : q = 0x40
  · subst h1; exact Nat.le_refl _
  · simp [B, heldOf, List.lookup, beq_false_of_ne h1]

/-- Before the swap `c` is kept by `x`'s edge (`x` untracked, persistent). -/
theorem kept_s (n : Nat) (hn : n = 1 ∨ n = 2) : Kept (B n) L [] (s n).view.heap 0x40 :=
  .edge (y := 0x100) (.untracked rfl (by decide)) rfl (by decide) (by simp)
    (by rcases hn with rfl | rfl <;> decide)

/-- **`CallReads` at the start** (the ledger's one entry, about `c`, which
the call reads through `x`, is about a kept object). -/
theorem reads_s (n : Nat) (hn : n = 1 ∨ n = 2) : CallReads G (B n) L [] (s n) where
  cleanSource e he _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [L] at h
  target e he c _ hc o _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr (kept_s n hn)

/-- `c` is not kept after the swap at `n = 1`: no edge to it remains,
and its balance `1 - 1` funds no root. -/
theorem not_kept_t : ¬ Kept (B 1) L [] (t 1).view.heap 0x40 := fun h => by
  cases h with
  | root _ hb => exact absurd hb (by decide)
  | untracked ho hu =>
    rcases t_heap ho with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact absurd hu (by decide)
    · cases h
  | edge _ hy hlt _ _ =>
    rcases t_heap hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (by decide)

/-- **`IRun.callGlobal_readsX`'s `RefSwapKeepsKept` premise is needed**:
at `n = 1`, every other premise holds, and the swap loses `c`'s keeping,
so `CallReads` fails at its end. -/
theorem readsX_needs_keeps {E : RuntimeEnv A} :
    IRun E G (s 1) (evs 1) (t 1) ∧ CallEvent.SeqX (s 1) (evs 1) ∧
      CallReads G (B 1) L [] (s 1) ∧ CallGlobal (ext 1) (L ++ []) [] (s 1) [] ∧
      UntrackedResets (s 1).view.heap [] ∧ (∀ g, G g → 0 < ext 1 g) ∧ (∀ q, B 1 q ≤ ext 1 q) ∧
      ¬ CallEvent.SwapsAll (RefSwapKeepsKept (B 1) L []) (s 1) (evs 1) ∧
      ¬ CallReads G (B 1) L [] (t 1) := by
  refine ⟨run 1 (.inl rfl), seqX 1, reads_s 1 (.inl rfl), callGlobal 1 (.inl rfl),
    UntrackedResets.nil _, hG 1, hB 1, fun ⟨h, _⟩ => ?_, fun h => ?_⟩
  · exact not_kept_t (h (.incPending 0x40) (List.mem_singleton_self _) rfl _ rfl (by decide)
      (kept_s 1 (.inl rfl)))
  · have hr : (t 1).Reads G 0x40 := .root (.inl (by decide))
    rcases h.target (.incPending 0x40) (List.mem_singleton_self _) 0x40 hr rfl _ rfl (by decide) with
      h | h
    · cases h
    · exact not_kept_t h

/-- At `n = 2`, `c` is a funded root after the swap. -/
theorem keeps : CallEvent.SwapsAll (RefSwapKeepsKept (B 2) L []) (s 2) (evs 2) := by
  refine ⟨fun e he _ _ _ _ _ => ?_, trivial⟩
  simp only [L, List.mem_singleton] at he; subst he
  exact .root (by simp) (by decide)

/-- **`IRun.callGlobal_readsX` over a ref exchange** (`n = 2`): the
invariant and `CallReads` at the swap's end. -/
theorem readsX_run {E : RuntimeEnv A} :
    EventLedgerOK G L [] (s 2) (evs 2) ∧
      ∃ R₂ K₂, EventSkips (s 2) (evs 2) R₂ K₂ ∧ CallGlobal (ext 2) (L ++ ([] ++ R₂)) [] (t 2) ([] ++ K₂) ∧
        UntrackedResets (t 2).view.heap ([] ++ R₂) ∧ CallReads G (B 2) L [] (t 2) :=
  IRun.callGlobal_readsX (E := E) (run 2 (.inr rfl)) (fun _ h => h) (hG 2) (hB 2) (seqX 2) keeps
    (reads_s 2 (.inr rfl)) (callGlobal 2 (.inr rfl)) (UntrackedResets.nil _)

theorem hokL (n : Nat) (hn : n = 1 ∨ n = 2) : HeapListOK A (l n) := by
  rcases hn with rfl | rfl <;> decide

theorem wf (n : Nat) (hn : n = 1 ∨ n = 2) : (V n).WF A (readerOf (l n)) := by
  have hok := hokL n hn
  rcases hn with rfl | rfl <;>
  · refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil,
      (fun _ h => nomatch h), by decide, fun b hb => ?_, hok.readerOf_within⟩
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;>
    · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
      rcases V_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | decide

theorem storage (n : Nat) : DropStorage (V n) (fun q => 0 < (s n).held q ∨ G q) := fun c _ o ho hl => by
  rcases V_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨16, by simp [V]⟩, by unfold Packable; decide⟩
  · exact absurd hl (by decide)

theorem readsLaid (n : Nat) (hn : n = 1 ∨ n = 2) : (s n).ReadsLaid A G [] :=
  CallState.ReadsLaid.of_laid (wf n hn).laid (storage n) (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- The swap's ledger condition (`EventLedgerOK`): `x` is not being
deleted and no entry is from it. -/
theorem ledgerOK (n : Nat) : EventLedgerOK G L [] (s n) (evs n) :=
  ⟨List.not_mem_nil, fun e he => by
    simp only [L, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩, trivial⟩

/-- `x` is the caller's (`GlobalProtected`): its variable's reference. -/
theorem protected_x (n : Nat) : GlobalProtected (ext n) L (s n).view.heap 0x100 :=
  .root (by simp [ext, heldOf, List.lookup])

/-- **The global frame fails at the exchange's end**: `x`'s body changed. -/
theorem not_frame (n : Nat) : ¬ GlobalFrame (ext n) L [] (s n).view (s n).bytes (t n).view (t n).bytes :=
  fun h => by
    have := h.shape 0x100 (protected_x n)
    simp [SameShape, s, t, V, LeanHeap.set, LeanHeap.ofList, List.lookup, l, xP, xP'] at this

/-- **`IRun.globalFrameX`'s exclusion of the caller's refs is needed**:
every other premise holds, the exchanged `x` is the caller's, and the
frame fails. -/
theorem globalFrameX_needs_unprotected {E : RuntimeEnv A} :
    IRun E G (s 1) (evs 1) (t 1) ∧ CallEvent.SeqX (s 1) (evs 1) ∧ EventLedgerOK G L [] (s 1) (evs 1) ∧
      CallGlobal (ext 1) (L ++ []) [] (s 1) [] ∧ UntrackedResets (s 1).view.heap [] ∧
      (s 1).ReadsLaid A G [] ∧ 0x100 ∈ CallEvent.refs (evs 1) ∧
      GlobalProtected (ext 1) L (s 1).view.heap 0x100 ∧
      ¬ GlobalFrame (ext 1) L [] (s 1).view (s 1).bytes (t 1).view (t 1).bytes :=
  ⟨run 1 (.inl rfl), seqX 1, ledgerOK 1, callGlobal 1 (.inl rfl), UntrackedResets.nil _,
    readsLaid 1 (.inl rfl), by simp [CallEvent.refs], protected_x 1, not_frame 1⟩

end NeedGlobal

end LeanObjectModelTests.RefST
