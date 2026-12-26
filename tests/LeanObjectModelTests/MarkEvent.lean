/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkSplit
import LeanObjectModelTests.RelyAccess
import LeanObjectModelTests.CallRules

/-!
# The call's own `lean_mark_mt` and `lean_st_ref_swap` among other threads

Non-vacuity of the contract's mark and ref exchange events (`IRun.mark`,
`IRun.refSwap`, `RefSwapEffect`), of the lift's mark segment
(`MarkSegment`) and of the call's own exchange of a shared ref
(`OwnStepM.refx`), and what they tell apart:
- the sticky reset run of `MarkSplit.lean` (`callRun_steps`: the call's
  start, iteration and finish) is a mark segment; it realizes the
  contract's return (`MarkSegment.ret`), and a lifted run of the
  observation `[mark]` (`ILiftTrace.mark`) and the lift's end
  (`ILifts.run`) take it;
- a scalar root's mark is the fast path, its segment empty;
- a mark event whose view leaves the marked count as it was is no run
  of the contract (`MarkMtCall.Ret`'s count), and a mark whose root the
  call's own steps protect has no segment (the start's reservation
  check);
- `Ref.set` of a scalar on a multi-threaded ref is a contract exchange
  (`RefSwapEffect`), and the call's own exchange of a ref its caller
  retains, under `RefSwapOK`, is an own step (`OwnStepM.refx`);
- a single-threaded ref's exchange is a contract exchange on its own path
  (`effectST`), whose lift asks the receiver's authority (`RefSwapDom`),
  and lifts as the call's own in-place store into the ref when the
  caller's frame holds it (`SwapLiftST`);
- a code whose sequential observation is that exchange (`SwapSeq`):
  its observation `ICallObs.SeqX` and not `ICallObs.Seq`, the code legal
  among other threads (`CodeSpec.LegalI`) and not under that clause read
  with `Seq`, its run the one `ILiftsAt.codeRunSeq` builds, and the
  allocator premise (`AllocServesE`) serving after the exchange.
The application-level `Ref.set` (mark, exchange, drop) is A3d's.
-/

namespace LeanObjectModelTests.MarkEvent

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
  LeanObjectModelTests.MarkSplit

private abbrev A : AddrProfile := .aarch64_va48

private abbrev Q : Nat → Prop := fun _ => False

/-- A traversal reaches nothing from a root with no object. -/
theorem markReach_root {P : Int → Bool} {H : LeanHeap} {r c : Nat} (h : MarkReach P H r c) :
    ∃ o, H r = some o := by
  induction h with
  | root ho => exact ⟨_, ho⟩
  | child _ _ _ _ _ ih => exact ih

/-! ## The sticky reset's mark as a segment -/

/-- The call state at the sticky reset's entry: the call holds the
object's one reference, no token. -/
def cs₀ (rd : ByteReader) : CallState := ⟨Vr cs, rd, hs, [], []⟩

/-- The marked object, at `markMtRc` of its count. -/
def os' : Obj := (⟨markMtRc cs, 8, 0, 0⟩, .ctor [] [])

theorem idle_ss0 (rd : ByteReader) : (cr (ss0 rd)).g.CallIdle := GState.callIdle_nil rfl

theorem idle_ss3 (rd' : ByteReader) : (cr (ss3 rd')).g.CallIdle := GState.callIdle_nil rfl

/-- **The call's start, iteration and finish are a mark segment** rooted
at the object, the record asking no worklist growth. -/
theorem segment : ∃ rd rd', MarkSegment A [] Q Q (fun _ => 0) 0x100 [] (cr (ss0 rd)) (cr (ss3 rd')) ∧
    (Vr cs).WF A rd ∧ ∀ x, (x < 0x100 ∨ 0x100 + 4 ≤ x) → rd' x = rd x := by
  obtain ⟨rd, rd', -, -, -, h01, h12, h23, -, hV, hB⟩ := callRun_steps
  have hn₁ : ¬ (cr (cg1 rd)).g.CallIdle := fun h => absurd (h rc0 (by simp [cr, cg1])) (by decide)
  have hn₂ : ¬ (cr (cg2 rd')).g.CallIdle := fun h => absurd (h rc1 (by simp [cr, cg2])) (by decide)
  refine ⟨rd, rd', ⟨idle_ss0 rd, idle_ss3 rd', .inr ⟨_, _, _, _, _, _, _, _, h01, hn₁,
    ⟨rc0, by simp [cr, cg1], rfl, rfl⟩, .own ⟨h12, hn₂⟩ (.done _), h23, fun r hr _ => ?_⟩⟩, hV, hB⟩
  simp only [cr, cg2, List.mem_singleton] at hr
  subst hr
  decide

/-- **The segment realizes the contract's return** (`MarkSegment.ret_of_laid`,
from the laid-out entry, its scalar premise the layout's): the sequential walk from the root over the
start's heap, run to its end, marked the root, and the segment's end is
as it leaves it. -/
example : ∃ (rd rd' : ByteReader) (t : MarkWalk),
    MarkRun isUnshared markMtRc (.start (Vr cs).heap 0x100) t ∧ t.todo = [] ∧ 0x100 ∈ t.done ∧
    MarkLocal (Vr cs).heap rd t.done t (ss3 rd').V.heap rd' := by
  obtain ⟨rd, rd', hS, hV, -⟩ := segment
  obtain ⟨-, -, t, hr, he, -, hL⟩ :=
    hS.ret_of_laid (fun _ h => h) (fun _ h h' => absurd h h') (crDisc rd) (RunState.Laid.of_laid hV.laid)
  have hM := (MarkRun.complete (fun _ h => isUnshared_markMtRc h) (fun h => absurd h (by decide)) hr he).1
  exact ⟨rd, rd', t, hr, he, hM.root os os_at (by decide), hL⟩

/-- **The observation `[mark]` has a lifted run through the segment**,
a run of the call's own steps and the other threads'
(`ILiftTrace.grun`). -/
example : ∃ rd rd', ILiftTrace A [] Q Q (fun _ => 0) (cr (ss0 rd)) (cs₀ rd) [.mark 0x100 [] Vs1 rd']
    (cr (ss3 rd')) ∧
    ∃ c p, GRun (OwnStepM A [] Q Q (fun _ => 0)) (OtherStep A [] Q (fun _ => 0)) c p
      (cr (ss0 rd)) (cr (ss3 rd')) := by
  obtain ⟨rd, rd', hS, -⟩ := segment
  have htr : ILiftTrace A [] Q Q (fun _ => 0) (cr (ss0 rd)) (cs₀ rd) [.mark 0x100 [] Vs1 rd']
      (cr (ss3 rd')) := .mark hS rfl rfl (.nil _ _)
  exact ⟨rd, rd', htr, htr.grun⟩

/-- **The contract's mark event, as the segment leaves it**: the call
reads the root, in `lean_mark_mt`'s domain, and the view and bytes at
the segment's end are a return of it (`IRun.mark`), through
`MarkSegment.iRun_of_laid` at this walking mark: the root's
`MarkMtPre` is the segment's start's, the scalar premise the layout's. -/
theorem iRun {E : RuntimeEnv A} : ∃ rd rd',
    IRun E (fun _ => False) (cs₀ rd) [.mark 0x100 [] Vs1 rd'] ((cs₀ rd).withView Vs1 rd') ∧
    MarkSegment A [] Q Q (fun _ => 0) 0x100 [] (cr (ss0 rd)) (cr (ss3 rd')) ∧ (Vr cs).WF A rd := by
  obtain ⟨rd, rd', hS, hV, -⟩ := segment
  have hA : (cr (ss0 rd)).At (cs₀ rd) :=
    ⟨rfl, rfl, rfl, fun _ => by simp [cr, cs₀], fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
  exact ⟨rd, rd', hS.iRun_of_laid (fun _ h => h) (fun _ h h' => absurd h h') (crDisc rd)
    (RunState.Laid.of_laid hV.laid) hA (.inr (show 0 < hs 0x100 by decide)) (.nil _), hS, hV⟩

/-- **The lift's end through the mark** (`ILifts.run`): from the entry,
in the discipline, laid out, with no token, a call whose observation is
`[mark]` runs as the call's own steps and the other threads', ending at
the marked object, at its call state with the view the mark leaves. -/
example {E : RuntimeEnv A} : ∃ rd rd' c p τ,
    GRun (OwnStepM A [] Q Q (fun _ => 0)) (OtherStep A [] Q (fun _ => 0)) c p (cr (ss0 rd)) τ ∧
    τ.At ((cs₀ rd).withView Vs1 rd') ∧ τ.g.V.heap 0x100 = some os' := by
  obtain ⟨rd, rd', hI, hS, hV⟩ := iRun (E := E)
  have hA : (cr (ss0 rd)).At (cs₀ rd) :=
    ⟨rfl, rfl, rfl, fun _ => by simp [cr, cs₀], fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
  have hl : (cr (ss0 rd)).Laid A (fun _ => 0) := RunState.Laid.of_laid hV.laid
  have ht : (cr (ss0 rd)).g.TokensOK := by
    refine ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun b hb => ?_⟩
    simp [cr, ss0, Vr, AllocView.ofHeap] at hb
  obtain ⟨c, p, τ, hr, hτ, hF⟩ := ILifts.run (Fin := fun τ _ => τ.g.V.heap 0x100 = some os')
    (G := fun _ => False) (fun _ h => h) (fun _ _ h => absurd ‹_› h) hI
    ⟨idle_ss0 rd, .inr fun _ _ _ _ h => h, fun τ _ hV _ _ _ _ => by
      show τ.g.V.heap 0x100 = some os'; rw [hV]; decide⟩
    ⟨_, hS, rfl, rfl, fun _ _ _ => trivial⟩ hA (crDisc rd) hl ht
  exact ⟨rd, rd', c, p, τ, hr, hτ, hF⟩

/-- **The generic lift through the mark** (`IRun.iLifts`): what the lift
asks of `[mark]` follows from the contract's run, the call's marking idle
at the start (`IRun.iLifts`' premise, the run having a non-`env` event)
and `IRestarts`' mark case, `Fin` at every segment's end leaving the
mark's view, met here. -/
example {E : RuntimeEnv A} : ∃ rd rd', ILifts A [] Q Q (fun _ => 0) (fun _ => False)
    (fun τ _ => τ.g.V.heap 0x100 = some os') (cr (ss0 rd)) (cs₀ rd) [.mark 0x100 [] Vs1 rd'] := by
  obtain ⟨rd, rd', hI, -, hV⟩ := iRun (E := E)
  have hA : (cr (ss0 rd)).At (cs₀ rd) :=
    ⟨rfl, rfl, rfl, fun _ => by simp [cr, cs₀], fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
  have hl : (cr (ss0 rd)).Laid A (fun _ => 0) := RunState.Laid.of_laid hV.laid
  have ht : (cr (ss0 rd)).g.TokensOK := by
    refine ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun b hb => ?_⟩
    simp [cr, ss0, Vr, AllocView.ofHeap] at hb
  have hno : ¬ ∃ t, CallEvent.own t ∈ [CallEvent.mark 0x100 [] Vs1 rd'] := fun ⟨t, ht⟩ => by
    simp at ht
  exact ⟨rd, rd', hI.iLifts (fun _ h => h) hA (crDisc rd) hl ht (fun _ => idle_ss0 rd)
    (fun _ _ h => nomatch h) (fun h => absurd h hno)
    ⟨.inr fun _ _ _ _ h => h, fun τ _ hV _ _ _ _ _ =>
      ⟨(fun _ _ h => nomatch h), by show τ.g.V.heap 0x100 = some os'; rw [hV]; decide⟩⟩⟩

/-! ## The fast path, and what the mark tells apart -/

/-- **A scalar root's mark is the fast path**: the segment is empty, and
its return marks nothing. -/
example : ∃ rd, MarkSegment A [] Q Q (fun _ => 0) 1 [] (cr (ss0 rd)) (cr (ss0 rd)) ∧
    MarkRet (Vr cs).heap rd 1 [] (Vr cs).heap rd := by
  obtain ⟨rd, -, -, hV, -⟩ := segment
  have hS : MarkSegment A [] Q Q (fun _ => 0) 1 [] (cr (ss0 rd)) (cr (ss0 rd)) :=
    ⟨idle_ss0 rd, idle_ss0 rd, .inl ⟨.inl (by decide), by decide, rfl, rfl⟩⟩
  obtain ⟨-, -, hR⟩ := hS.ret (fun _ h => h) (fun _ h h' => absurd h h') (crDisc rd) (RunState.Laid.of_laid hV.laid) fun _ h => hV.1.scalar_none h
  exact ⟨rd, hS, hR⟩

/-- **A mark event leaving the count as it was is no run of the
contract**: the root is unshared, so in the `MarkSet`, and its count
after the call is `markMtRc`'s (`MarkMtCall.Ret`). -/
example {E : RuntimeEnv A} (rd : ByteReader) {u : CallState}
    {reqs : List Nat} : ¬ IRun E (fun _ => False) (cs₀ rd) [.mark 0x100 reqs (Vr cs) rd] u := by
  intro h
  cases h with
  | mark _ _ _ _ hR _ =>
    obtain ⟨t, hr, he, -, hH, -, -⟩ := hR
    obtain ⟨hM, ht⟩ := MarkRun.complete (fun _ h => isUnshared_markMtRc h) (fun h => absurd h (by decide))
      hr he
    have hx : 0x100 ∈ t.done := hM.root os os_at (by decide)
    have := hH 0x100 hx
    rw [ht] at this
    simp only [cs₀, LeanHeap.markRc, hx, ↓reduceIte, os_at] at this
    exact absurd this (by decide)

/-- **A mark whose root the call's own steps protect has no segment**:
the start's record reserves the root (`MarkSplit.start`'s `¬ Q`), and
the call's own steps of the segment reserve against the protected set
(`OwnStepM.walk`'s `MarkSplit A Qm`). -/
example (rd : ByteReader) {τ : RunState} :
    ¬ MarkSegment A [] (· = 0x100) (· = 0x100) (fun _ => 0) 0x100 [] (cr (ss0 rd)) τ := by
  rintro ⟨-, -, ⟨hf, -⟩ | ⟨_, _, _, _, _, _, s₀, _, hst, hb₀, ⟨r, hr, hbc, hw⟩, -⟩⟩
  · rcases hf with h | ⟨o, ho, hu⟩
    · exact absurd h (by decide)
    · rw [show (cr (ss0 rd)).g.V.heap 0x100 = some os from os_at] at ho; cases ho
      exact absurd hu (by decide)
  · -- the start's record reserves the root's `MarkSet`, the root in it
    obtain ⟨-, -, step⟩ := hst.busy (.inr hb₀)
    cases step with
    | start hw0 hu0 _ hMS _ hall _ _ _ _ _ _ _ _ hmk _ _ =>
      rw [hmk] at hr
      simp only [cr, ss0, List.nil_append, List.mem_singleton] at hr
      subst hr
      subst hw
      exact (hall _ (hMS.root _ hw0 hu0)).1 rfl
    | step hi => simp [cr, ss0] at hi
    | fail hi => simp [cr, ss0] at hi
    | finish hi => simp [cr, ss0] at hi

/-! ## A mark's requests in the observation's demand -/

/-- **A mark's worklist growth requests are the call's**
(`ICallObs.requests`): a mark event's `reqs` in order, then a failed
mark's granted and refused requests at its end. -/
example (s : CallState) (V : AllocView) (rd : ByteReader) :
    ({ events := [.mark 0x100 [256] V rd], ending := some (.markFailed 0x200 [256] 512 V rd) } :
      ICallObs).requests s = [256, 256, 512] := rfl

/-- Each counted at its word-rounded size (`ICallObs.demand`). -/
example (s : CallState) (V : AllocView) (rd : ByteReader) :
    ({ events := [.mark 0x100 [256] V rd], ending := some (.markFailed 0x200 [256] 512 V rd) } :
      ICallObs).demand s = 1024 := by
  simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request, ICallEnd.request, align8]

/-! ## A mark of a root the call only borrows (BROOT: a non-scalar root must be held)

Every v4.38.0-rc1 caller of `lean_mark_mt` marks an object whose reference
the calling thread owns, so the contract's mark event asks the call to
hold its root (`IRun.mark`'s `IsScalar w ∨ 0 < s.held w`). A root the
call reads only through a field of an object it holds is no caller's. -/

namespace BRoot

/-- A parent at `0x200` whose one field is an unshared child at `0x400`. -/
def fieldHeap : LeanHeap :=
  .ofList [(0x200, (⟨1, 16, 1, 0⟩, .ctor [0x400] [])), (0x400, (⟨1, 8, 0, 0⟩, .ctor [] []))]

/-- The call holds the parent's one reference and none to the child. -/
def sField (rd : ByteReader) : CallState :=
  ⟨.ofHeap fieldHeap, rd, fun q => if q = 0x200 then 1 else 0, [], []⟩

/-- The call reads the child (through the parent's field): the old root
premise, `CallState.Reads`, would have admitted a mark of it. -/
example (rd : ByteReader) : (sField rd).Reads (fun _ => False) 0x400 :=
  .edge (a := 0x200) (.root (.inl (by simp [sField]))) (o := (⟨1, 16, 1, 0⟩, .ctor [0x400] []))
    rfl (by decide)

/-- **A mark of a root reached only through a field is no contract run**:
the child is not a tagged scalar, and the call holds no reference to it.
Stated over any view, bytes and rest of the events, so it holds however the
event is indexed. -/
example {E : RuntimeEnv A} (rd : ByteReader) {V : AllocView} {rd' : ByteReader}
    {evs : List CallEvent} {u : CallState} {reqs : List Nat} :
    ¬ IRun E (fun _ => False) (sField rd) (.mark 0x400 reqs V rd' :: evs) u := by
  intro h
  cases h with
  | mark hroot =>
    rcases hroot with hs | hh
    · exact absurd hs (by decide)
    · exact absurd hh (by simp [sField])

end BRoot

/-! ## The ref exchange

`Ref.set` of `lean_box(3)` on a multi-threaded ref holding `lean_box(1)`
(`RelyAccess.lean`'s `RefWriteBytes`): a contract exchange
(`RefSwapEffect`), its bytes the new word's. -/

namespace RefSwapEvent

open LeanObjectModelTests.RelyAccess.RefWriteBytes (R R₂ g₀)

/-- The call state before the exchange: the call holds the ref. -/
def s : CallState := ⟨g₀.V, g₀.rd, heldOf LeanObjectModelTests.RelyAccess.RefWriteBytes.hl, [], []⟩

/-- The call state after it. -/
def t : CallState :=
  ⟨{ g₀.V with heap := g₀.V.heap.set 0x300 (R.1, .sealed .ref 16 [3]) }, readerOf [(0x300, R₂)],
    fun q => heldOf LeanObjectModelTests.RelyAccess.RefWriteBytes.hl q + R.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q, [], []⟩

theorem writes : WritesOnly g₀.rd (readerOf [(0x300, R₂)]) 0x300 R.extent := fun x hx => by
  have h1 : ¬ (0x300 ≤ x ∧ x < 0x300 + R.encode.length) := by
    have : R.encode.length = 16 := by decide
    have : R.extent = 16 := rfl
    omega
  have h2 : ¬ (0x300 ≤ x ∧ x < 0x300 + R₂.encode.length) := by
    have : R₂.encode.length = 16 := by decide
    have : R.extent = 16 := rfl
    omega
  show readerOf [(0x300, R₂)] x = readerOf LeanObjectModelTests.RelyAccess.RefWriteBytes.l x
  simp [readerOf, LeanObjectModelTests.RelyAccess.RefWriteBytes.l, List.find?, h1, h2]

/-- **`Ref.set` on a multi-threaded ref is the contract's exchange**. Its
stored word is the scalar `3`, whose `lean_mark_mt` returns at once, so the
observation elides that mark (`RefSwapEffect`'s convention): the swap
alone is the event. -/
theorem effect : RefSwapEffect A (fun _ => False) .swap s 0x300 t :=
  ⟨R, 16, 1, 3, readerOf [(0x300, R₂)], .root (.inl (show 0 < heldOf LeanObjectModelTests.RelyAccess.RefWriteBytes.hl 0x300 by decide)), rfl, rfl,
    ⟨by decide, by decide⟩, .inl ⟨by decide, .inr (.inl (by decide))⟩, fun q => by
      rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide]; exact Nat.zero_le _,
    writes, by decide, rfl⟩

/-- The observation `[refSwap]` is a run of the contract. -/
example {E : RuntimeEnv A} : IRun E (fun _ => False) s [.refSwap .swap 0x300 t] t := .refSwap effect (.nil _)

/-- A single-threaded ref (count `1`) holding `lean_box(0)`, laid out by its
encoding, and the same ref after its word is exchanged for `3`. -/
def RS : Obj := (⟨1, 16, 0, OpaqueKind.ref.tag⟩, .sealed .ref 16 [1])

def RS₂ : Obj := (RS.1, .sealed .ref 16 [3])

def sST : CallState :=
  ⟨⟨.ofList [(0x300, RS)], [], [(0x300, 16)]⟩, readerOf [(0x300, RS)],
    heldOf LeanObjectModelTests.RelyAccess.RefWriteBytes.hl, [], []⟩

def tST : CallState :=
  ⟨{ sST.view with heap := sST.view.heap.set 0x300 RS₂ }, readerOf [(0x300, RS₂)],
    fun q => heldOf LeanObjectModelTests.RelyAccess.RefWriteBytes.hl q + RS.2.refs.count q -
      RS₂.2.refs.count q, [], []⟩

theorem writesST : WritesOnly sST.bytes tST.bytes 0x300 RS.extent := fun x hx => by
  have h1 : ¬ (0x300 ≤ x ∧ x < 0x300 + RS.encode.length) := by
    have : RS.encode.length = 16 := by decide
    have : RS.extent = 16 := rfl
    omega
  have h2 : ¬ (0x300 ≤ x ∧ x < 0x300 + RS₂.encode.length) := by
    have : RS₂.encode.length = 16 := by decide
    have : RS.extent = 16 := rfl
    omega
  show readerOf [(0x300, RS₂)] x = readerOf [(0x300, RS)] x
  simp [readerOf, List.find?, h1, h2]

/-- The single-threaded exchange meets every clause of the atomic-only
exchange `RefSwapEffect` was before OWN-TAKEPUT but its count guard: the ref read, both words not null, the
stored word a scalar, its reference held, only the extent written, to
bytes encoding the new ref, the next state the effect's. -/
example : ∃ (o : Obj) (size v v' : Nat) (rd' : ByteReader),
    sST.Reads (fun _ => False) 0x300 ∧ sST.view.heap 0x300 = some o ∧
    o.2 = .sealed .ref size [v] ∧ ¬ o.1.rc ≤ 0 ∧ v ≠ 0 ∧ v' ≠ 0 ∧
    (IsScalar v' ∨ ∃ o', sST.view.heap v' = some o' ∧ isUnshared o'.1.rc = false) ∧
    (∀ q, (ObjBody.sealed .ref size [v']).refs.count q ≤ sST.held q) ∧
    WritesOnly sST.bytes rd' 0x300 o.extent ∧ ObjAt A rd' 0x300 (o.1, .sealed .ref size [v']) ∧
    tST = ⟨{ sST.view with heap := sST.view.heap.set 0x300 (o.1, .sealed .ref size [v']) }, rd',
      fun q => sST.held q + o.2.refs.count q - (ObjBody.sealed .ref size [v']).refs.count q,
      sST.raw, sST.resv⟩ :=
  ⟨RS, 16, 1, 3, readerOf [(0x300, RS₂)],
    .root (.inl (show 0 < heldOf LeanObjectModelTests.RelyAccess.RefWriteBytes.hl 0x300 by decide)),
    rfl, rfl, by decide, by decide, by decide, .inl (by decide), fun q => by
      rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide]; exact Nat.zero_le _,
    writesST, by decide, rfl⟩

/-- **A single-threaded ref's exchange is a contract exchange on its own
path**: at a positive count `lean_st_ref_swap` stores in place, with no
compare-and-swap and no marking (`RefSwapPath`'s second disjunct), so the
same exchange is a `RefSwapEffect`. -/
theorem effectST : RefSwapEffect A (fun _ => False) .swap sST 0x300 tST :=
  ⟨RS, 16, 1, 3, readerOf [(0x300, RS₂)],
    .root (.inl (show 0 < heldOf LeanObjectModelTests.RelyAccess.RefWriteBytes.hl 0x300 by decide)),
    rfl, rfl, ⟨by decide, by decide⟩, .inr (by decide), fun q => by
      rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide]; exact Nat.zero_le _,
    writesST, by decide, rfl⟩

/-- The single-threaded path asks nothing of the stored word: at a positive
count `lean_st_ref_swap` and `lean_st_ref_put` store it unmarked, so any
word, an unshared object's included, meets `RefSwapPath` there. -/
example (H : LeanHeap) (v' : Nat) : RefSwapPath H 1 v' := .inr (by decide)

/-- **Its lift asks the receiver's authority** (`RefSwapDom`'s
single-threaded branch): from a run state at `sST`'s view at which
neither the call nor its caller's frame holds the ref, and no object
holds it in a field (the ref is the view's only object: no owning edge
to it, REFST-BORROW's authority), the lift of the exchange is false.
(`SwapLiftST` lifts one held by the frame, `SwapLiftField` one held
through a field.) -/
example {Ψ : RetPolicy} {Q₀ Q' : Nat → Prop} {hf' : Nat → Nat} {G : Nat → Prop}
    {Fin : RunState → CallState → Prop} {σ : RunState} {cs : CallState} {evs : List CallEvent}
    (hV : σ.g.V = sST.view) (hm : σ.mine 0x300 = 0) (hh : hf' 0x300 = 0) :
    ¬ ILifts A Ψ Q₀ Q' hf' G Fin σ cs (.refSwap .swap 0x300 tST :: evs) := fun h => by
  have := ((h.2.2.2.2.2.1 RS RS₂.2 (by rw [hV]; rfl) (by simp [tST, RS₂, LeanHeap.set])).2
    (by decide)).1
  rw [hm, hh] at this
  rcases this with h | h | ⟨z, hz, -, oz, hoz, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rw [hV] at hoz
    by_cases e : z = 0x300
    · exact hz e
    · simp only [sST, LeanHeap.ofList, List.lookup] at hoz
      have : (z == 0x300) = false := by simpa using e
      rw [this] at hoz
      cases hoz

/-- **A put into a full slot is no contract exchange** (`RefOp.Words`), on
either path: on the atomic one the runtime asserts the old word null
(unchecked in a release build, which leaks it), on the single-threaded one
it decrements the old word before its store (REFST-PUTFULL). The same
words as a swap, `1` for `3`, are no put. -/
example : ¬ RefSwapEffect A (fun _ => False) .put s 0x300 t := by
  rintro ⟨o, _, _, _, _, -, ho, hb, ⟨hv, -⟩, -⟩
  have : some o = some R := ho.symm.trans rfl
  cases this; cases hb; exact absurd hv (by decide)

example : ¬ RefSwapEffect A (fun _ => False) .put sST 0x300 tST := by
  rintro ⟨o, _, _, _, _, -, ho, hb, ⟨hv, -⟩, -⟩
  have : some o = some RS := ho.symm.trans rfl
  cases this; cases hb; exact absurd hv (by decide)

end RefSwapEvent

/-! ## The call's own exchange of a ref its caller retains

In `RelySteps.lean`'s `RefSwapRetained` the caller's frame retains a
multi-threaded ref `g` and the protected box; here the call holds the
reference to `v` (`0x80`) it stores. Its exchange of `v` for `g`'s
scalar is `RefSwapOK` (`swapOK`) and so an own step (`OwnStepM.refx`).
In `OnlyPath` the slot is the caller's only path to the box: the lift's
domain for the exchange fails (`not_ok`). -/

namespace OwnRefx

open LeanObjectModelTests.RelySteps.RefSwapRetained (s s' hf swapOK held_eq g₀)
open LeanObjectModelTests.RelySteps.RefSet (g₁ c p c_eq)

/-- The call's run state: it holds `v`. -/
def sm : RunState := ⟨s.g, fun q => if q = 0x80 then 1 else 0, fun _ => False, fun _ => False, none⟩

/-- After the exchange: it holds `g`'s old word's reference (none, a scalar). -/
def sm' : RunState := ⟨s'.g, fun q => sm.mine q + p q - c q, fun _ => False, fun _ => False, none⟩

/-- **The call's own exchange is an own step** (`OwnStepM.refx`). -/
example : OwnStep A [] (· = 0x40) hf c p sm sm' :=
  .refx (x := 0x100) (o := g₀) (b := g₁.2) ⟨rfl, .ref, swapOK, (by decide), List.not_mem_nil,
    fun _ => rfl, .root (.inl (by decide)), rfl, fun _ => rfl, fun _ => rfl,
    (fun q => by show c q ≤ (if q = 0x80 then 1 else 0); rw [c_eq]; exact Nat.le_refl _),
    (fun q => by show c q ≤ heldOf _ q; rw [c_eq, held_eq]; (repeat' split) <;> omega),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
    (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])), .inr (by decide), rfl, rfl,
    GState.callIdle_nil rfl, rfl, ⟨16, 1, 0x80, rfl, rfl, .inl (by decide)⟩, fun _ h => nomatch h⟩

end OwnRefx

namespace OwnRefxOnlyPath

open LeanObjectModelTests.RelySteps.RefSwapRetained.OnlyPath (s gb hf not_ok)
open LeanObjectModelTests.RelySteps.RefSet (g₁)

/-- The call state after an exchange of `v` for the box. -/
def t : CallState :=
  ⟨{ s.g.V with heap := s.g.V.heap.set 0x100 (gb.1, g₁.2) }, fun _ => none, fun _ => 0, [], []⟩

/-- **The lift's domain rejects the exchange that loses the caller's
only path to the box** (`ILifts`'s `RefSwapOK`). -/
example {Q₀ : Nat → Prop} {G : Nat → Prop} {Fin : RunState → CallState → Prop} {cs : CallState}
    {evs : List CallEvent} :
    ¬ ILifts A [] Q₀ LeanObjectModelTests.RelySteps.RefSwapRetained.Q hf G Fin s cs
      (.refSwap .swap 0x100 t :: evs) := fun h =>
  not_ok ((h.2.2.2.2.2.1 gb g₁.2 rfl (by simp [t, LeanHeap.set])).1 (by decide)).1

end OwnRefxOnlyPath

/-! ## The generic lift through a ref exchange

`RefSwapRetained`'s heap (the caller retaining the ref `g` at `0x100`,
multi-threaded, and the protected box at `0x40`), now laid out by its
encoding, the call holding `v` (`0x80`) and reading `g` as a global: the
contract's exchange of `g`'s scalar for `v` (`RefSwapEffect`) meets what
the lift asks (`ILifts`) through the generic lift (`IRun.iLifts`), from
`IRestarts`' ref-exchange case: the ref outside `Q₀`, the globals rooted
and `RefSwapOK`, the rest of the exchange's domain derived. -/

namespace SwapLift

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.RelySteps.RefSwapRetained (g₀ hf V₀ hf_eq held_eq swapOK)

abbrev lS : List (Nat × Obj) := LeanObjectModelTests.RelySteps.RefSwapRetained.l
abbrev hlS : List (Nat × Nat) := LeanObjectModelTests.RelySteps.RefSwapRetained.hl
abbrev QS : Nat → Prop := LeanObjectModelTests.RelySteps.RefSwapRetained.Q
open LeanObjectModelTests.RelySteps.RefSet (g₁)

/-- The call holds `v`. -/
def mine₀ : Nat → Nat := fun q => if q = 0x80 then 1 else 0

def σ : RunState :=
  ⟨⟨V₀, readerOf lS, heldOf hlS, [], [], [], [], [], [], []⟩, mine₀,
      fun _ => False, fun _ => False, none⟩

def cs : CallState := ⟨V₀, readerOf lS, mine₀, [], []⟩

/-- `g`'s new encoding. -/
def l₁ : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, (g₀.1, g₁.2))]

def t : CallState :=
  ⟨{ V₀ with heap := V₀.heap.set 0x100 (g₀.1, g₁.2) }, readerOf l₁,
    fun q => mine₀ q + g₀.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

abbrev G : Nat → Prop := (· = 0x100)

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) :
    (c = 0x40 ∧ o = box (-1)) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = g₀) := by
  simp only [V₀, LeanObjectModelTests.RelySteps.RefSwapRetained.l, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wf : V₀.WF A (readerOf lS) := by
  have hok : HeapListOK A lS := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₀_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem discipline : Discipline QS hf σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lS) (hl := hlS) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ]) fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  sharedClosed := GState.sharedClosed_of_ofList _

theorem writes : WritesOnly (readerOf lS) (readerOf l₁) 0x100 g₀.extent := fun x hx => by
  have e1 : g₀.encode.length = 16 := by decide
  have e2 : (Obj.encode (g₀.1, g₁.2)).length = 16 := by decide
  have e3 : g₀.extent = 16 := rfl
  show readerOf l₁ x = readerOf lS x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, LeanObjectModelTests.RelySteps.RefSwapRetained.l, l₁, List.find?, h]
  · have h1 : ¬ x < 256 + g₀.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (g₀.1, g₁.2)).length := by omega
    simp [readerOf, LeanObjectModelTests.RelySteps.RefSwapRetained.l, l₁, List.find?, h1, h2]

/-- `Ref.set g v` on the multi-threaded ref: the contract's exchange. -/
theorem effect : RefSwapEffect A G .swap cs 0x100 t :=
  ⟨g₀, 16, 1, 0x80, readerOf l₁, .root (.inr rfl), rfl, rfl, ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inr ⟨box (-1), rfl, by decide⟩)⟩, fun q => by
      show (ObjBody.sealed .ref 16 [0x80]).refs.count q ≤ mine₀ q
      rw [show ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] by decide]
      by_cases h : q = 0x80
      · subst h; decide
      · simp [mine₀, h, Ne.symm h],
    writes, by decide, rfl⟩

/-- At the end the ref holds `v`. -/
def Fin (τ : RunState) (_ : CallState) : Prop := τ.g.V.heap 0x100 = some (g₀.1, g₁.2)

/-- **The generic lift through the exchange** (`IRun.iLifts`): from the
contract's run `[refSwap]`, the discipline, the layout and `IRestarts`'
ref-exchange case (`g` outside `Q`, the global `g` held by the caller's
frame, `RefSwapOK`), `ILifts`, its domain for the exchange (reached by
the call, off the deletion list, no `stale` slot) derived. -/
example {E : RuntimeEnv A} : ILifts A [] QS QS hf G Fin σ cs [.refSwap .swap 0x100 t] := by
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
      fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), by
        show (t.view.heap 0x100) = _; simp [t, LeanHeap.set]⟩⟩
  have : o = g₀ := by
    have : σ.g.V.heap 0x100 = some g₀ := rfl
    rw [this] at ho; cases ho; rfl
  subst this
  have : b = g₁.2 := by
    simp [t, LeanHeap.set] at hb; exact hb.symm
  subst this
  exact ⟨fun _ => ⟨swapOK, fun e => nomatch e⟩, fun h => absurd h (by decide)⟩

end SwapLift

/-! ## A code whose sequential observation exchanges a ref

The exchange of `SwapLift` as a code's whole execution: called with `v`,
it stores `v` in the global ref `g` (`Ref.set g v` on the
multi-threaded ref, the atomic path of `lean_st_ref_swap`) and returns
the scalar `1`. Its sequential observation is `[.refSwap .swap 0x100 t]`,
sequential with its exchanges admitted (`ICallObs.SeqX`) and not
exchange-free (`ICallObs.Seq`): it is legal among other threads
(`CodeSpec.LegalI`, whose first clause reads `SeqX`), not under that
clause read with `Seq`, and its run is the one `ILiftsAt.codeRunSeq`
builds from the observation alone. The allocator premise over events
(`AllocServesE`) ranges over its exchanging prefix. -/

namespace SwapSeq

open SwapLift
open LeanObjectModelTests.RelySteps.RefSwapRetained (g₀ hf V₀ swapOK)
open LeanObjectModelTests.RelySteps.RefSet (g₁)

/-- The code: from `[v]` at `V₀`, exchange `g`'s scalar for `v` and
return `1`. -/
def swapSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd io
    | .ok (r, V', rd') => args = [0x80] ∧ V = V₀ ∧ rd = readerOf lS ∧
        io = ⟨[.refSwap .swap 0x100 t], none⟩ ∧ r = 1 ∧ V' = t.view ∧ rd' = t.bytes
    | .abort => False
  globals := G

theorem entry_eq : CallState.entry [0x80] V₀ (readerOf lS) = SwapLift.cs := by
  have : argRefs [0x80] = mine₀ := funext fun q => by
    unfold argRefs mine₀
    by_cases h : q = 0x80
    · subst h; decide
    · have : ([0x80] : List Nat).count q = 0 := List.count_eq_zero.mpr (by simpa using h)
      simp [h, this]
  simp [CallState.entry, SwapLift.cs, this]

theorem t_held : t.held = resultRefs 1 := funext fun q => by
  show mine₀ q + g₀.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q = resultRefs 1 q
  rw [show g₀.2.refs = [] by decide, show ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] by decide]
  unfold mine₀ resultRefs
  by_cases h : q = 0x80
  · subst h; decide
  · have : ([0x80] : List Nat).count q = 0 := List.count_eq_zero.mpr (by simpa using h)
    simp [h, this, show IsScalar 1 by decide]

/-- The observation is sequential with its exchanges admitted. -/
theorem obs_seqX : ICallObs.SeqX ⟨[.refSwap .swap 0x100 t], none⟩ SwapLift.cs :=
  ⟨trivial, fun _ h => nomatch h⟩

/-- It is not exchange-free. -/
theorem obs_not_seq : ¬ ICallObs.Seq ⟨[.refSwap .swap 0x100 t], none⟩ SwapLift.cs := fun h => h.1

/-- **Legal among other threads** (`CodeSpec.LegalI`): its execution the
one among other threads, its observation `SeqX`; its run the exchange
(`IRun.refSwap`), ending holding nothing, demanding nothing. -/
theorem swap_legalI (E : RuntimeEnv A) : swapSpec.LegalI E [0x80] V₀ (readerOf lS) := by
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

/-- **Not legal with `LegalI`'s first clause read with `Seq`**: the
clause as it read before the exchanges were admitted fails for this
code. -/
theorem swap_not_legal_seq : ¬ ∀ io out, swapSpec.Exec [0x80] V₀ (readerOf lS) io out →
    swapSpec.ExecI [0x80] V₀ (readerOf lS) io out ∧ io.Seq (CallState.entry [0x80] V₀ (readerOf lS)) :=
  fun h => by
    have := (h ⟨[.refSwap .swap 0x100 t], none⟩ (.ok (1, t.view, t.bytes))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).2
    rw [entry_eq] at this
    exact obs_not_seq this

/-- At the end the ref holds `v`. -/
def P : Nat → RunState → Prop := fun _ τ => τ.g.V.heap 0x100 = some (g₀.1, g₁.2)

/-- **The code's contract among other threads at `σ`** (`ILiftsAt`): its
one execution's run lifts (`IRun.iLifts`, `IRestarts`' ref-exchange
case, `RefSwapOK` the caller's retaining of `g`, `swapOK`). -/
theorem swap_iLiftsAt (E : RuntimeEnv A) : ILiftsAt A [] QS QS hf E σ swapSpec [0x80] V₀ (readerOf lS) P := by
  intro _ _ _ _ _ _ _ _ _
  refine ⟨swap_legalI E, fun io r V₂ rd₂ hex => ?_⟩
  obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hex
  rw [entry_eq]
  have hA : σ.At SwapLift.cs :=
    ⟨rfl, rfl, rfl, fun _ => by simp [σ, SwapLift.cs], (fun _ h => nomatch h), (fun _ h => nomatch h),
      List.nodup_nil⟩
  have ht : σ.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ, V₀] at hb
  have hrun : IRun E G SwapLift.cs [.refSwap .swap 0x100 t] t := .refSwap effect (.nil _)
  refine hrun.iLifts (Ψ := []) (fun _ h => h) hA discipline (RunState.Laid.of_laid wf.laid) ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    ⟨(by decide), fun g hg => .inl (by subst hg; decide), fun o b ho hb => ?_,
      fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), GState.callIdle_nil rfl, by
        show (t.view.heap 0x100) = _; simp [t, LeanHeap.set]⟩⟩
  have : o = g₀ := by
    have : σ.g.V.heap 0x100 = some g₀ := rfl
    rw [this] at ho; cases ho; rfl
  subst this
  have : b = g₁.2 := by
    simp [t, LeanHeap.set] at hb; exact hb.symm
  subst this
  exact ⟨fun _ => ⟨swapOK, fun e => nomatch e⟩, fun h => absurd h (by decide)⟩

/-- **The code's run from its sequential observation**
(`ILiftsAt.codeRunSeq`, its observation `SeqX`): the call's own steps
alone from `σ`, ending at the exchange's view and bytes, holding
nothing, `g` holding `v`. -/
theorem swap_codeRunSeq (E : RuntimeEnv A) :
    ∃ c p τ, GRun (OwnStepM A [] QS QS hf) (fun _ _ _ _ => False) c p σ τ ∧
      τ.g.V = t.view ∧ τ.g.rd = t.bytes ∧ τ.mine = resultRefs 1 ∧ (∀ b, ¬ τ.mineTok b) ∧
      τ.g.CallIdle ∧ τ.g.V.heap 0x100 = some (g₀.1, g₁.2) := by
  have hm : σ.mine = argRefs [0x80] := by
    have := congrArg CallState.held entry_eq; exact this.symm
  have ht : σ.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ, V₀] at hb
  exact ILiftsAt.codeRunSeq (fun _ h => h) (fun _ h h' => absurd h h') (swap_iLiftsAt E) discipline
    (RunState.Laid.of_laid wf.laid) ht (GState.callIdle_nil rfl) rfl rfl hm (fun _ h => h) trivial
    ⟨[.refSwap .swap 0x100 t], none⟩ 1 t.view t.bytes ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (entry_eq ▸ obs_seqX)

/-- **The separating counterexample for `CodeSpec.LegalI`**: the code is
`LegalI` (`swap_legalI`), not `LegalI` with its first clause read with
`Seq`, the form `CodeSpec.Legal.legalI` concluded before `LegalI` read
`SeqX` (now `CodeSpec.Legal.legalI_seq`, `CodeSpec.LegalI.seq_old`). -/
theorem swap_not_legalI_old (E : RuntimeEnv A) : ¬ (
    (∀ io out, swapSpec.Exec [0x80] V₀ (readerOf lS) io out →
      swapSpec.ExecI [0x80] V₀ (readerOf lS) io out ∧
        io.Seq (CallState.entry [0x80] V₀ (readerOf lS))) ∧
    ∀ io out, swapSpec.ExecI [0x80] V₀ (readerOf lS) io out →
      ICallPost E swapSpec.globals swapSpec.policy [0x80] V₀ (readerOf lS) io out ∧
        io.demand (CallState.entry [0x80] V₀ (readerOf lS)) ≤ swapSpec.bound [0x80] V₀.heap) :=
  fun h => swap_not_legal_seq h.1

/-- **The separating counterexample for `ILiftsAt`**: the code meets
`ILiftsAt` at `σ` (`swap_iLiftsAt`), not `ILiftsAt` with `LegalI`'s
first clause read with `Seq`, the form `CodeLiftsAt.iLiftsAt` concluded
before `LegalI` read `SeqX` (now `CodeLiftsAt.iLiftsAt_seq`,
`ILiftsAt.seq_old`): `σ` meets its entry conditions. -/
theorem swap_not_iLiftsAt_old (E : RuntimeEnv A) : ¬ (
    Discipline QS hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle → σ.g.V = V₀ →
      σ.g.rd = readerOf lS → σ.mine = argRefs [0x80] → (∀ b, ¬ σ.mineTok b) →
      swapSpec.Pre [0x80] V₀ (readerOf lS) →
      ((∀ io out, swapSpec.Exec [0x80] V₀ (readerOf lS) io out →
          swapSpec.ExecI [0x80] V₀ (readerOf lS) io out ∧
            io.Seq (CallState.entry [0x80] V₀ (readerOf lS))) ∧
        ∀ io out, swapSpec.ExecI [0x80] V₀ (readerOf lS) io out →
          ICallPost E swapSpec.globals swapSpec.policy [0x80] V₀ (readerOf lS) io out ∧
            io.demand (CallState.entry [0x80] V₀ (readerOf lS)) ≤ swapSpec.bound [0x80] V₀.heap) ∧
      ∀ io g V₂ rd₂, swapSpec.ExecI [0x80] V₀ (readerOf lS) io (.ok (g, V₂, rd₂)) →
        ILiftsP A [] QS QS (fun _ => False) hf swapSpec.globals
          (fun τ _ => τ.g.CallIdle ∧ P g τ) σ (CallState.entry [0x80] V₀ (readerOf lS)) io.events) :=
  fun h => by
    have hm : σ.mine = argRefs [0x80] := (congrArg CallState.held entry_eq).symm
    have ht : σ.g.TokensOK := by
      refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
      simp [σ, V₀] at hb
    exact swap_not_legalI_old E (h discipline (RunState.Laid.of_laid wf.laid) ht
      (GState.callIdle_nil rfl) rfl rfl hm (fun _ h => h) trivial).1

/-- The exchanging prefix is a run of the contract, sequential with its
exchanges admitted: in `AllocServesE`'s domain. -/
theorem swap_prefix : ∃ u, IRun (.anyRoom A) G SwapLift.cs [.refSwap .swap 0x100 t] u ∧
    CallEvent.SeqX SwapLift.cs [.refSwap .swap 0x100 t] :=
  ⟨t, .refSwap effect (.nil _), trivial⟩

/-- The exchange's prefix is reachable under every allocator: it grants
and reserves nothing. -/
theorem swap_reaches (M : AllocRel) : M.Reaches SwapLift.cs [] (CallEvent.states SwapLift.cs [.refSwap .swap 0x100 t]) :=
  ⟨fun _ h => by simp [CallEvent.next, CallState.grant, SwapLift.cs, t] at h,
    fun _ h => by simp [CallEvent.next, CallState.reservation, SwapLift.cs, t] at h, trivial⟩

/-- **The allocator premise serves after the exchange**: an allocator
meeting `AllocServesE` at the entry, with room for `B` bytes, refuses no
positive request of at most `B` bytes after the call's exchange of `g`.
Over `Seq`-prefixes alone the premise would promise nothing here. -/
theorem allocServesE_swap {M : AllocRel} {B n : Nat} (hA : AllocServesE A SwapLift.cs G B M)
    (hroom : V₀.Room A B) (hn : 0 < n) (hle : align8 n ≤ B) :
    ¬ M [t] n none := by
  have := hA hroom [.refSwap .swap 0x100 t] n swap_prefix (swap_reaches M) hn (by
    simpa [CallEvent.requests, CallEvent.request] using hle)
  simpa [CallEvent.states, CallEvent.next] using this

/-- The exchanging prefix is not exchange-free: outside the domain of
the premise read over `CallEvent.Seq`. -/
theorem swap_prefix_not_seq : ¬ CallEvent.Seq SwapLift.cs [.refSwap .swap 0x100 t] := id

/-- The entry has room for a 16-byte block. -/
theorem room : V₀.Room A 16 := by
  refine .inr ⟨0x1000, by decide, fun q _ h => show q < 2 ^ 48 by omega,
    ⟨by decide, show 0x1000 + 16 ≤ 2 ^ 48 by decide, by decide, fun a o ho => ?_,
      fun b hb => by simp [V₀] at hb, fun b hb => ?_⟩⟩
  · rcases V₀_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr (by decide)
  · simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact .inr (by decide)

/-- An allocator meeting `AllocServesE` at the entry, with its 16 bytes
of room, does not refuse an 8-byte request after the exchange (a
no-refusal check: which address, if any, it answers with is `M`'s). -/
example {M : AllocRel} (hA : AllocServesE A SwapLift.cs G 16 M) : ¬ M [t] 8 none :=
  allocServesE_swap hA room (by decide) (by decide)

end SwapSeq

/-! ## A single-threaded ref's exchange, lifted

`SwapLift` with `g` single-threaded (count 1), held by the caller's frame
only: `Ref.set g v` stores `v` in place (`lean_st_ref_swap` when
`ref_maybe_mt` fails), the contract's exchange on the single-threaded
path, and its lift is the call's own in-place store into the ref
(`ILiftTrace.refSwapUpd`, `OwnRefUpd`): the frame's authority
(`0 < hf g`) and the update's keep rule. -/

namespace SwapLiftST

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.RelySteps.RefSwapRetained (hf hf_eq)
open LeanObjectModelTests.RelySteps.RefSet (g₁)
open SwapLift (mine₀ G)

abbrev QS : Nat → Prop := LeanObjectModelTests.RelySteps.RefSwapRetained.Q

/-- `g` single-threaded, holding the scalar `1`. -/
def gS : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

def lS : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, gS)]

def hlS : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x100, 1)]

def V₀ : AllocView := ⟨.ofList lS, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

def σ : RunState :=
  ⟨⟨V₀, readerOf lS, heldOf hlS, [], [], [], [], [], [], []⟩, mine₀,
      fun _ => False, fun _ => False, none⟩

def cs : CallState := ⟨V₀, readerOf lS, mine₀, [], []⟩

def l₁ : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, (gS.1, g₁.2))]

def t : CallState :=
  ⟨{ V₀ with heap := V₀.heap.set 0x100 (gS.1, g₁.2) }, readerOf l₁,
    fun q => mine₀ q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

theorem held_eq (y : Nat) : heldOf hlS y =
    (if y = 0x40 then 1 else 0) + (if y = 0x80 then 1 else 0) + if y = 0x100 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x80
    · subst h2; decide
    · by_cases h3 : y = 0x100
      · subst h3; decide
      · simp [heldOf, hlS, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          h1, h2, h3]

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) :
    (c = 0x40 ∧ o = box (-1)) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gS) := by
  simp only [V₀, lS, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wf : V₀.WF A (readerOf lS) := by
  have hok : HeapListOK A lS := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₀_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem discipline : Discipline QS hf σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lS) (hl := hlS) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ]) fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  sharedClosed := GState.sharedClosed_of_ofList _

theorem writes : WritesOnly (readerOf lS) (readerOf l₁) 0x100 gS.extent := fun x hx => by
  have e1 : gS.encode.length = 16 := by decide
  have e2 : (Obj.encode (gS.1, g₁.2)).length = 16 := by decide
  have e3 : gS.extent = 16 := rfl
  show readerOf l₁ x = readerOf lS x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lS, l₁, List.find?, h]
  · have h1 : ¬ x < 256 + gS.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (gS.1, g₁.2)).length := by omega
    simp [readerOf, lS, l₁, List.find?, h1, h2]

/-- `Ref.set g v` on the single-threaded ref: the contract's exchange on
the single-threaded path (`RefSwapPath`'s `0 < rc`). -/
theorem effect : RefSwapEffect A G .swap cs 0x100 t :=
  ⟨gS, 16, 1, 0x80, readerOf l₁, .root (.inr rfl), rfl, rfl, ⟨by decide, by decide⟩,
    .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x80]).refs.count q ≤ mine₀ q
      rw [show ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] by decide]
      by_cases h : q = 0x80
      · subst h; decide
      · simp [mine₀, h, Ne.symm h],
    writes, by decide, rfl⟩

/-- At the end the ref holds `v`. -/
def Fin (τ : RunState) (_ : CallState) : Prop := τ.g.V.heap 0x100 = some (gS.1, g₁.2)

/-- **The lift of a single-threaded ref's exchange** (`IRun.iLifts`,
`RefSwapDom`'s single-threaded branch): the caller's frame holds `g`
(`0 < hf g`), and the store keeps what the caller retains (`UpdateKeeps`:
its protected box is a root of its frame). -/
example {E : RuntimeEnv A} : ILifts A [] QS QS hf G Fin σ cs [.refSwap .swap 0x100 t] := by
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
      fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), by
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

end SwapLiftST

/-! ## A single-threaded ref reached through a field, lifted (REFST-BORROW)

`SwapLiftST` with `g` held by no thread: its one reference is the field
of a parent `p` (`0x200`, a single-threaded constructor) that the
caller's frame holds, as a global, and `Ref.set g v` runs on the
borrowed `@& g` read out of `p`'s field (a compiled `p.field.set v`
reads the field without an increment). Neither the call nor its caller's
frame holds `g` (`σ.mine g = hf g = 0`, `held g = 0`): the authority an
in-place store asked before REFST-BORROW (`UpdateStep.recv`'s
`c g < held g`, `OwnStepM.update`'s `c g < mine g` or `0 < hf g`) fails,
yet the runtime stores in place (io.cpp:1594-1611 at a positive count),
and the call's own store had no lift (a completeness gap: `refx` asks
`rc ≤ 0`). The store is lifted through the new authority, an owning
edge to `g` from an object the call reaches (`RefSwapDom`'s third
disjunct, `OwnStepM.update`'s third `own` disjunct, `UpdateStep.recv`'s
second):
- `lifts`: the lift;
- `old_auth_fails`: the authority before REFST-BORROW fails here;
- `envUpdate` and `old_recv_fails`: the same store as another thread's
  step, an `UpdateStep` only through `recv`'s new disjunct (its old form
  false for every consumption), and `envWrite`: the rely admitted that
  step before REFST-BORROW, as a slot write (`EnvStepP.write`), so the
  widening of `recv` is the own side's, carried by `OwnStep.envStep`;
- `not_cases_old` and `not_edge_back_old`: the forced weakenings of
  `OwnFacts.cases` and `OwnFacts.edge_back`, their forms before
  REFST-BORROW refuted by the lifted store's facts.
The negative (no owning edge to the ref: rejected) is the authority
failure above, at `sST`, whose only object is the ref. -/

namespace SwapLiftField

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.RelySteps.RefSet (g₁)
open SwapLift (mine₀)
open SwapLiftST (gS)

abbrev QS : Nat → Prop := (· = 0x40)

/-- The parent: a single-threaded constructor whose one field is `g`. -/
def pP : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

def lS : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, gS), (0x200, pP)]

/-- No thread holds `g`: its count, `1`, is `p`'s edge. -/
def hlS : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x200, 1)]

/-- The caller's frame holds the protected box and the parent. -/
def hf : Nat → Nat := heldOf [(0x40, 1), (0x200, 1)]

/-- The parent is a declared global. -/
abbrev G : Nat → Prop := (· = 0x200)

def V₀ : AllocView := ⟨.ofList lS, [], [(0x40, 16), (0x80, 16), (0x100, 16), (0x200, 16)]⟩

def σ : RunState :=
  ⟨⟨V₀, readerOf lS, heldOf hlS, [], [], [], [], [], [], []⟩, mine₀,
      fun _ => False, fun _ => False, none⟩

def cs : CallState := ⟨V₀, readerOf lS, mine₀, [], []⟩

def l₁ : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, (gS.1, g₁.2)), (0x200, pP)]

def t : CallState :=
  ⟨{ V₀ with heap := V₀.heap.set 0x100 (gS.1, g₁.2) }, readerOf l₁,
    fun q => mine₀ q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

theorem hf_eq (y : Nat) : hf y = (if y = 0x40 then 1 else 0) + if y = 0x200 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x200
    · subst h2; decide
    · simp [hf, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem held_eq (y : Nat) : heldOf hlS y =
    (if y = 0x40 then 1 else 0) + (if y = 0x80 then 1 else 0) + if y = 0x200 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x80
    · subst h2; decide
    · by_cases h3 : y = 0x200
      · subst h3; decide
      · simp [heldOf, hlS, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          h1, h2, h3]

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) :
    (c = 0x40 ∧ o = box (-1)) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gS) ∨
      (c = 0x200 ∧ o = pP) := by
  simp only [V₀, lS, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr (.inl ⟨by simpa using he, rfl⟩))
      · split at h
        · next he => cases h; exact .inr (.inr (.inr ⟨by simpa using he, rfl⟩))
        · cases h

theorem wf : V₀.WF A (readerOf lS) := by
  have hok : HeapListOK A lS := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₀_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem discipline : Discipline QS hf σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lS) (hl := hlS) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ]) fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  sharedClosed := GState.sharedClosed_of_ofList _

theorem writes : WritesOnly (readerOf lS) (readerOf l₁) 0x100 gS.extent := fun x hx => by
  have e1 : gS.encode.length = 16 := by decide
  have e2 : (Obj.encode (gS.1, g₁.2)).length = 16 := by decide
  have e3 : gS.extent = 16 := rfl
  show readerOf l₁ x = readerOf lS x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lS, l₁, List.find?, h]
  · have h1 : ¬ x < 256 + gS.encode.length := by omega
    have h2 : ¬ x < 256 + (Obj.encode (gS.1, g₁.2)).length := by omega
    simp [readerOf, lS, l₁, List.find?, h1, h2]

/-- `Ref.set g v` on the borrowed single-threaded ref, read through the
global parent's field: the contract's exchange on the single-threaded
path. -/
theorem effect : RefSwapEffect A G .swap cs 0x100 t :=
  ⟨gS, 16, 1, 0x80, readerOf l₁, .edge (.root (.inr rfl)) rfl (by decide), rfl, rfl,
    ⟨by decide, by decide⟩, .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x80]).refs.count q ≤ mine₀ q
      rw [show ObjBody.refs (.sealed .ref 16 [0x80]) = [0x80] by decide]
      by_cases h : q = 0x80
      · subst h; decide
      · simp [mine₀, h, Ne.symm h],
    writes, by decide, rfl⟩

/-- The authority before REFST-BORROW fails: the store consumes no
reference to `g` the call holds, and the caller's frame holds none. -/
theorem old_auth_fails : ¬ (g₁.2.refs.count 0x100 < σ.mine 0x100 ∨ 0 < hf 0x100) := by decide

/-- `p`'s owning edge to `g`, from an object the call reaches (its
caller's frame holds `p`). -/
theorem edge : CallAccessible hf σ 0x200 ∧ σ.g.OwnsEdge 0x200 0x100 :=
  ⟨.root (.inl (by decide)), pP, rfl, by decide⟩

/-- At the end the ref holds `v`. -/
def Fin (τ : RunState) (_ : CallState) : Prop := τ.g.V.heap 0x100 = some (gS.1, g₁.2)

theorem hA : σ.At cs :=
  ⟨rfl, rfl, rfl, fun _ => by simp [σ, cs], (fun _ h => nomatch h), (fun _ h => nomatch h),
    List.nodup_nil⟩

theorem keep : UpdateKeeps 0x100 hf ((QS, hf) :: []) σ.g (σ.liftIn [] t σ.g.raw σ.g.resv).g := by
  intro P R hm _ a oa hP _ _ _
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  subst hP
  exact .root (by decide)

/-- **The lift of a borrowed single-threaded ref's exchange**
(`IRun.iLifts`, `RefSwapDom`'s single-threaded branch at its third
disjunct): no reference to `g` is the call's or its caller's frame's,
and the owning edge from `p` is the authority. -/
theorem lifts {E : RuntimeEnv A} : ILifts A [] QS QS hf G Fin σ cs [.refSwap .swap 0x100 t] := by
  have ht : σ.g.TokensOK := by
    refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ?_⟩
    simp [σ, V₀] at hb
  have hrun : IRun E G cs [.refSwap .swap 0x100 t] t := .refSwap effect (.nil _)
  refine hrun.iLifts (Ψ := []) (fun _ h => h) hA discipline (RunState.Laid.of_laid wf.laid) ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    ⟨(by decide), fun g hg => .inl (by subst hg; decide), fun o b ho hb => ?_,
      fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), by
        show (t.view.heap 0x100) = _; simp [t, LeanHeap.set]⟩⟩
  have : o = gS := by
    have : σ.g.V.heap 0x100 = some gS := rfl
    rw [this] at ho; cases ho; rfl
  subst this
  have : b = g₁.2 := by
    simp [t, LeanHeap.set] at hb; exact hb.symm
  subst this
  exact ⟨fun h => absurd h (by decide),
    fun _ => ⟨.inr (.inr ⟨0x200, by decide, edge.1, edge.2⟩), keep⟩⟩

/-- The lifted store as the call's own step (`RefSwapEffect.ownRefUpd`),
its facts (`OwnStepM.facts_or`, not a marking's walk: the store keeps
the markings). -/
theorem facts : ∃ c p o', OwnFacts A [] QS QS hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) ∧
    o' = (gS.1, g₁.2) ∧ (σ.liftIn [] t σ.g.raw σ.g.resv).g.V.heap 0x100 = some o' := by
  have hreach : CallAccessible hf σ 0x100 := .edge edge.1 rfl (by decide) trivial
  obtain ⟨c, p, o', hupd, -⟩ := effect.ownRefUpd (Ψ := []) (Q₀ := QS) (Q := QS) hA discipline
    (GState.callIdle_nil rfl) (by decide) List.not_mem_nil (fun _ => rfl) hreach rfl (by decide)
    (fun b hb => by
      have : b = g₁.2 := by simp [t, LeanHeap.set] at hb; exact hb.symm
      subst this
      exact .inr (.inr ⟨0x200, by decide, edge.1, edge.2⟩)) keep
  have ho' := hupd.step.heap_y
  have e : o' = (gS.1, g₁.2) := by
    have : (σ.liftIn [] t σ.g.raw σ.g.resv).g.V.heap 0x100 = some (gS.1, g₁.2) := by
      simp [RunState.liftIn, t, LeanHeap.set]
    exact Option.some.inj (ho'.symm.trans this)
  rcases OwnStepM.facts_or hupd.ownStepM discipline.inv with hF | hW
  · exact ⟨c, p, o', hF, e, ho'⟩
  · exact absurd hupd.step.marks hW.step.marks_ne

/-- `OwnFacts.cases`' conclusion before REFST-BORROW: its in-place
update arm asked `0 < s.mine x + hf x`. -/
def OldCases (Q : Nat → Prop) (hf c : Nat → Nat) (s s' : RunState) (x : Nat) (o o' : Obj) : Prop :=
  (o' = ({ o.1 with rc := o'.1.rc }, o.2) ∧ MtMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0)) ∨
    (¬ Q x ∧ x ∉ s.g.D ∧ ¬ Accessible hf s x ∧ ¬ DelAccess s x ∧ 0 < s.mine x + hf x ∧
      o'.1.rc = o.1.rc ∧ isUnshared o.1.rc = true ∧ (∀ z, s.g.L.count (.stale x z) = 0) ∧
      ∀ z, o'.2.refs.count z ≤ o.2.refs.count z + c z) ∨
    (o' = (o.1, o'.2) ∧ OwnSlotWrite Q hf c s s' x o o'.2)

/-- **`OwnFacts.cases` before REFST-BORROW is false**: the lifted
borrowed store's facts, at the ref, meet none of its arms (the body
changed, no reference to the ref the call's or the frame's, and not a
shared slot write). -/
theorem not_cases_old : ¬ ∀ c p s', OwnFacts A [] QS QS hf c p σ s' → ∀ {x : Nat} {o o' : Obj},
    σ.g.V.heap x = some o → s'.g.V.heap x = some o' → OldCases QS hf c σ s' x o o' := fun h => by
  obtain ⟨c, p, o', hF, rfl, ho'⟩ := facts
  rcases h c p _ hF (x := 0x100) (o := gS) rfl ho' with ⟨e, -⟩ | ⟨-, -, -, -, hpos, -⟩ | ⟨-, hw⟩
  · exact absurd (congrArg Prod.snd e) (by decide)
  · exact absurd hpos (by decide)
  · exact absurd (hw.guard.1 ⟨16, [1], rfl⟩) (by decide)

/-- `OwnFacts.edge_back`'s conclusion before REFST-BORROW: its in-place
update arm asked `0 < s.mine y + hf y`. -/
def OldEdgeBack (Q : Nat → Prop) (hf c : Nat → Nat) (s s' : RunState) (y z : Nat) (o : Obj) : Prop :=
  s.g.L.count (.stale y z) < o.2.refs.count z ∨
    (0 < c z ∧ ¬ Accessible hf s y ∧ ¬ DelAccess s y ∧ 0 < s.mine y + hf y) ∨
    (0 < c z ∧ ∃ b, OwnSlotWrite Q hf c s s' y o b)

/-- **`OwnFacts.edge_back` before REFST-BORROW is false**: the lifted
borrowed store's new edge, from the ref to the stored `v`, meets none of
its arms. -/
theorem not_edge_back_old : ¬ ∀ c p s', OwnFacts A [] QS QS hf c p σ s' → ∀ {y z : Nat} {o o' : Obj},
    σ.g.V.heap y = some o → s'.g.V.heap y = some o' →
    s'.g.L.count (.stale y z) < o'.2.refs.count z → OldEdgeBack QS hf c σ s' y z o := fun h => by
  obtain ⟨c, p, o', hF, rfl, ho'⟩ := facts
  have hlt : (σ.liftIn [] t σ.g.raw σ.g.resv).g.L.count (.stale 0x100 0x80) <
      (gS.1, g₁.2).2.refs.count 0x80 := by
    simp only [RunState.liftIn, σ, List.append_nil]; decide
  rcases h c p _ hF (y := 0x100) (z := 0x80) (o := gS) rfl ho' hlt with h | ⟨-, -, -, hpos⟩ |
      ⟨-, b, hw⟩
  · exact absurd h (by decide)
  · exact absurd hpos (by decide)
  · exact absurd (hw.guard.1 ⟨16, [1], rfl⟩) (by decide)

/-! ### The same store as another thread's step -/

/-- The ref after another thread's `Ref.set g 3` (a scalar: no reference
moves). -/
def gS₃ : Obj := (gS.1, .sealed .ref 16 [3])

def l₃ : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, gS₃), (0x200, pP)]

/-- The state before: as `σ`'s, the thread `T` now holding `p` (the
global state does not say which thread holds what). -/
def gE : GState := σ.g

def gE' : GState :=
  ⟨{ V₀ with heap := V₀.heap.set 0x100 gS₃ }, readerOf l₃, heldOf hlS, [], [], [], [], [], [], []⟩

theorem writes₃ : WritesOnly (readerOf lS) (readerOf l₃) 0x100 gS.extent := fun x hx => by
  have e1 : gS.encode.length = 16 := by decide
  have e2 : gS₃.encode.length = 16 := by decide
  have e3 : gS.extent = 16 := rfl
  show readerOf l₃ x = readerOf lS x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lS, l₃, List.find?, h]
  · have h1 : ¬ x < 256 + gS.encode.length := by omega
    have h2 : ¬ x < 256 + gS₃.encode.length := by omega
    simp [readerOf, lS, l₃, List.find?, h1, h2]

/-- **The borrowed store as another thread's in-place update**: `T`
holds `p`, `p`'s field holds `g` (count 1, held by no thread), and `T`
runs `Ref.set` on the borrowed `@& g`. It is an `UpdateStep` through
`recv`'s second disjunct (no reference to `g` consumed; `p`'s owning
edge to it). -/
theorem envUpdate : UpdateStep A (fun _ => False) (fun _ => 0) (fun _ => 0) gE gE' 0x100 gS gS₃ where
  obj := rfl
  act := by
    have h := UpdateAct.store (o := gS) (u := 1) (v := 3) (b' := .sealed .ref 16 [3]) .ref
    have e1 : (ObjBody.sealed .ref 16 [1]).refWord 3 = false := by decide
    have e2 : (ObjBody.sealed .ref 16 [1]).refWord 1 = false := by decide
    simp only [gS, e1, e2] at h
    exact h
  guard := show (0 : Int) < 1 by decide
  notQ := id
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le _ := Nat.zero_le _
  recv := .inr ⟨⟨16, [1], .inl rfl⟩, 0x200, by decide, pP, rfl, by decide⟩
  view := rfl
  held := rfl
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writes₃
  objAt _ := by decide
  padded _ := fun _ _ e => nomatch e

/-- It is an `EnvStep` (`EnvStepP.update`): it protects nothing, so
its keep rule asks nothing. -/
theorem envStep : EnvStepP A [] (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) gE gE' :=
  .update envUpdate fun P R hm _ a _ hP => by
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    exact hP.elim

/-- **`UpdateStep` before REFST-BORROW rejected it**: `recv`'s first
disjunct, `c g < held g`, the whole of `recv` before, holds for no
consumption within what the threads hold (`consumed_le`): no thread
holds `g`. -/
theorem old_recv_fails : ∀ c : Nat → Nat, (∀ q, c q ≤ gE.held q) → ¬ c 0x100 < gE.held 0x100 :=
  fun c _ h => by
    have : gE.held 0x100 = 0 := by decide
    omega

/-- No object is retained by a frame holding nothing. -/
theorem not_lRetained (x : Nat) : ¬ LRetained (fun _ => 0) gE x := fun h => by
  induction h with
  | root h => exact absurd h (Nat.not_succ_le_zero 0)
  | edge _ _ _ _ ih => exact ih

/-- **The rely before REFST-BORROW admitted the step, as a slot write**
(`EnvStepP.write`, `SlotWrite.ref`, whose clauses are unchanged): the
ref is retained by no frame of the observing call's, so the write asks
no count of it. The borrowed store was missing from the call's own
steps, not from the other threads': REFST-BORROW is a completeness fix
of the call's lift (`lifts`), and `UpdateStep.recv`'s widening follows
it (`OwnStep.envStep` sends the call's own update to an
`EnvStepP.update`). -/
theorem envWrite : EnvStepP A [] (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) gE gE' :=
  .write (x := 0x100) (o := gS) (b := .sealed .ref 16 [3]) rfl .ref List.not_mem_nil id
    (.inl (not_lRetained 0x100)) rfl
    (fun y => by rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide]; rfl)
    (fun y => by rw [show gS.2.refs = [] by decide]; rfl)
    (fun _ => Nat.zero_le _) rfl (fun _ => rfl) rfl rfl rfl (fun h => absurd h (by decide))
    writes₃ (fun _ => by decide) rfl rfl (.inr (by decide)) rfl rfl (fun _ _ h => nomatch h)

end SwapLiftField

/-! ## A field-backed ref storing an alias of itself (REFST-BORROW, Codex r1)

`SwapLiftField`'s parent `p` owns the single-threaded ref `g`, and the
call holds one more reference to `g` (count 2: `p`'s edge and the
call's), which it stores into `g` itself: `Ref.set g g` on the borrowed
`@& g` read from `p`'s field, the owned alias consumed into the slot.
The runtime stores in place (`0 < rc`). The call's authority over `g`
beyond the store's consumption is none (`b.refs.count g = mine g = 1`),
its caller's frame holds none, and the store consumes a reference to
`g`; `p`'s edge, which the store leaves, is the authority. The form of
the new disjunct before Codex r1 (`b.refs.count g = 0` besides the edge)
fails here (`old_borrow_fails`). -/

namespace SwapLiftSelf

open LeanObjectModelTests.RelySteps (box)
open SwapLiftField (pP hf G QS)

/-- `g`, single-threaded at count 2, holding the scalar `1`. -/
def gA : Obj := (⟨2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

/-- `g` holding a reference to itself. -/
def gA' : Obj := (gA.1, .sealed .ref 16 [0x100])

def lS : List (Nat × Obj) := [(0x40, box (-1)), (0x100, gA), (0x200, pP)]

def hlS : List (Nat × Nat) := [(0x40, 1), (0x100, 1), (0x200, 1)]

def mine₀ : Nat → Nat := fun q => if q = 0x100 then 1 else 0

def V₀ : AllocView := ⟨.ofList lS, [], [(0x40, 16), (0x100, 16), (0x200, 16)]⟩

def σ : RunState :=
  ⟨⟨V₀, readerOf lS, heldOf hlS, [], [], [], [], [], [], []⟩, mine₀,
      fun _ => False, fun _ => False, none⟩

def cs : CallState := ⟨V₀, readerOf lS, mine₀, [], []⟩

def l₁ : List (Nat × Obj) := [(0x40, box (-1)), (0x100, gA'), (0x200, pP)]

def t : CallState :=
  ⟨{ V₀ with heap := V₀.heap.set 0x100 gA' }, readerOf l₁,
    fun q => mine₀ q + gA.2.refs.count q - gA'.2.refs.count q, [], []⟩

theorem held_eq (y : Nat) : heldOf hlS y =
    (if y = 0x40 then 1 else 0) + (if y = 0x100 then 1 else 0) + if y = 0x200 then 1 else 0 := by
  by_cases h1 : y = 0x40
  · subst h1; decide
  · by_cases h2 : y = 0x100
    · subst h2; decide
    · by_cases h3 : y = 0x200
      · subst h3; decide
      · simp [heldOf, hlS, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          h1, h2, h3]

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) :
    (c = 0x40 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gA) ∨ (c = 0x200 ∧ o = pP) := by
  simp only [V₀, lS, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wf : V₀.WF A (readerOf lS) := by
  have hok : HeapListOK A lS := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₀_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem discipline : Discipline QS hf σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lS) (hl := hlS) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [SwapLiftField.hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine₀ q + hf q ≤ heldOf hlS q
    rw [SwapLiftField.hf_eq, held_eq]; unfold mine₀; (repeat' split) <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ]) fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  sharedClosed := GState.sharedClosed_of_ofList _

theorem writes : WritesOnly (readerOf lS) (readerOf l₁) 0x100 gA.extent := fun x hx => by
  have e1 : gA.encode.length = 16 := by decide
  have e2 : gA'.encode.length = 16 := by decide
  have e3 : gA.extent = 16 := rfl
  show readerOf l₁ x = readerOf lS x
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, lS, l₁, List.find?, h]
  · have h1 : ¬ x < 256 + gA.encode.length := by omega
    have h2 : ¬ x < 256 + gA'.encode.length := by omega
    simp [readerOf, lS, l₁, List.find?, h1, h2]

/-- `Ref.set g g`: the contract's exchange on the single-threaded path,
the stored word the call's alias of `g`. -/
theorem effect : RefSwapEffect A G .swap cs 0x100 t :=
  ⟨gA, 16, 1, 0x100, readerOf l₁, .root (.inl (by decide)), rfl, rfl,
    ⟨by decide, by decide⟩, .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x100]).refs.count q ≤ mine₀ q
      rw [show ObjBody.refs (.sealed .ref 16 [0x100]) = [0x100] by decide]
      by_cases h : q = 0x100
      · subst h; decide
      · simp [mine₀, h, Ne.symm h],
    writes, by decide, rfl⟩

/-- **The new disjunct's form before Codex r1 fails here**: neither the
call beyond the store's consumption nor its caller's frame holds `g`,
and the store consumes a reference to it. -/
theorem old_borrow_fails : ¬ (gA'.2.refs.count 0x100 < σ.mine 0x100 ∨ 0 < hf 0x100 ∨
    gA'.2.refs.count 0x100 = 0) := by decide

def Fin (τ : RunState) (_ : CallState) : Prop := τ.g.V.heap 0x100 = some gA'

theorem keep : UpdateKeeps 0x100 hf ((QS, hf) :: []) σ.g (σ.liftIn [] t σ.g.raw σ.g.resv).g := by
  intro P R hm _ a oa hP _ _ _
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  subst hP
  exact .root (by decide)

/-- **The lift of the alias store** (`RefSwapDom`'s third disjunct, `p`'s
edge the authority). -/
theorem lifts {E : RuntimeEnv A} : ILifts A [] QS QS hf G Fin σ cs [.refSwap .swap 0x100 t] := by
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
      fun _ _ _ _ => ⟨(fun _ _ h => nomatch h), by
        show (t.view.heap 0x100) = _; simp [t, LeanHeap.set]⟩⟩
  have : o = gA := by
    have : σ.g.V.heap 0x100 = some gA := rfl
    rw [this] at ho; cases ho; rfl
  subst this
  have : b = gA'.2 := by
    simp [t, LeanHeap.set] at hb; exact (congrArg Prod.snd hb).symm
  subst this
  exact ⟨fun h => absurd h (by decide),
    fun _ => ⟨.inr (.inr ⟨0x200, by decide, .root (.inl (by decide)), pP, rfl, by decide⟩), keep⟩⟩

end SwapLiftSelf

/-! ## No acquisition borrows through a ref's slot (REFSWAP-PENDWALK)

`SwapLift`'s state with `g` holding the box `0x40` (its slot an owning
edge), the call holding `v`: shared `g`, shared box, no marks, as a
walking mark's segment leaves them. Before OWN-TAKEPUT, `PendStep.begin`
and `PendingOp.OK` asked a lender's objects only to be no unforced
thunks (`GState.NoClosureLender`), so another thread's `lean_inc_ref` of
the box could begin with `g`'s slot its lender (`.slot [0x100]`): the old
premises all hold (`begin_old`, `old_ok`). Its record lends through `g`,
so at the state after it `RefSwapOK`'s last clause fails at `g` for every
exchange that changes the slot (`not_refSwapOK`): the call's own
`Ref.set g v` (`SwapLift`) would have no `RefSwapOK` there, under a rely
that admits the step. Compiled code and the runtime acquire through a
ref's slot only in `lean_st_ref_get`, which on a shared ref exchanges
the slot rather than borrow through it (io.cpp:1531-1546); the begin is
no runtime behaviour. `GState.NoRefLender` excludes it (`not_noRefLender`, `not_ok`),
and with it the discipline gives the clause at every ref
(`DisciplineP.refSwap_notLender`), so no other thread's step reaches that
state from a disciplined one (`no_other`, through
`OtherStepP.discipline`). -/

namespace SwapLender

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.RelySteps.RefSet (g₁)

/-- `g`, multi-threaded, holding the box. -/
def gL : Obj := (⟨-2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

def lL : List (Nat × Obj) := [(0x40, box (-1)), (0x80, box (-1)), (0x100, gL)]

def hlL : List (Nat × Nat) := [(0x80, 1), (0x100, 2)]

/-- The caller's frame holds `g`. -/
def hfL : Nat → Nat := heldOf [(0x100, 1)]

def VL : AllocView := ⟨.ofList lL, [], [(0x40, 16), (0x80, 16), (0x100, 16)]⟩

def σ : RunState :=
  ⟨⟨VL, readerOf lL, heldOf hlL, [], [], [], [], [], [], []⟩, SwapLift.mine₀, fun _ => False,
    fun _ => False, none⟩

/-- After the other thread's check: its record, lending through `g`'s
slot, and its pending increment of the box. -/
def gB : GState :=
  ⟨VL, readerOf lL, fun q => heldOf hlL q + if q = 0x40 then 1 else 0,
    [] ++ List.replicate 1 (.incPending 0x40), [], [], [], [], [], [.acquire 0x40 1 (.slot [0x100])]⟩

theorem VL_heap {c : Nat} {o : Obj} (h : VL.heap c = some o) :
    (c = 0x40 ∧ o = box (-1)) ∨ (c = 0x80 ∧ o = box (-1)) ∨ (c = 0x100 ∧ o = gL) := by
  simp only [VL, lL, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wf : VL.WF A (readerOf lL) := by
  have hok : HeapListOK A lL := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [VL, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases VL_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

theorem held_le (q : Nat) : SwapLift.mine₀ q + hfL q ≤ heldOf hlL q := by
  by_cases h1 : q = 0x80
  · subst h1; decide
  · by_cases h2 : q = 0x100
    · subst h2; decide
    · simp [SwapLift.mine₀, hfL, hlL, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
        h1]

theorem discipline : Discipline (fun _ => False) hfL σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lL) (hl := hlL) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_le
  committed := RunState.committed_of_nil rfl held_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present _ ha := ha.elim
  notDeleting _ _ h := by cases h
  retained _ _ ha _ _ := ha.elim
  owned _ _ ha _ _ := ha.elim
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ]) fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne
  sharedClosed := GState.sharedClosed_of_ofList _

/-- `g`'s slot is a lender of the box: one owning edge, no entry against it. -/
theorem lender : (Lender.slot [0x100]).OK σ.g 0x40 :=
  ⟨by simp, by simp [σ], fun k y x h1 h2 => by cases k <;> simp at h1 h2, 0x100, rfl, gL, rfl,
    by decide⟩

theorem lender_B : (Lender.slot [0x100]).OK gB 0x40 :=
  ⟨by simp, by simp [gB], fun k y x h1 h2 => by cases k <;> simp at h1 h2, 0x100, rfl, gL, rfl,
    by decide⟩

theorem countWord : CountWordAt A VL (readerOf lL) 0x40 := by
  refine ⟨box (-1), rfl, by decide, by unfold RcRange; decide,
    (wf.1.objAt (show VL.heap 0x40 = some (box (-1)) from rfl)).rcBytes, by decide,
    fun _ => ⟨fun d od hd hne => ?_, (fun _ h => nomatch h), fun b hb hne => ?_⟩⟩
  · rcases VL_heap hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · decide
    · decide
  · simp only [VL, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide

/-- `g` is no unforced thunk. -/
theorem noClosure : ∀ y ∈ (Lender.slot [0x100]).nodes, σ.g.NoClosureLender y := by
  intro y hy o size v cl ho hb
  simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
  rw [show σ.g.V.heap 0x100 = some gL from rfl] at ho; cases ho; cases hb

/-- **The old rule admits the begin**: every premise of `PendStep.begin`
but OWN-TAKEPUT's new one, `GState.NoRefLender` of the lender's
objects. -/
theorem begin_old : (∀ y ∈ (Lender.slot [0x100]).nodes, σ.g.NoRefLender y) →
    PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) σ.g gB :=
  .begin (a := 0x40) (n := 1) (l := .slot [0x100]) (o := box (-1)) (Nat.le_refl _) (by decide) lender
    List.not_mem_nil rfl countWord (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl noClosure

/-- **The new premise fails**: `g` is a ref. -/
theorem not_noRefLender : ¬ ∀ y ∈ (Lender.slot [0x100]).nodes, σ.g.NoRefLender y :=
  fun h => h 0x100 (List.mem_singleton_self _) gL 16 [0x40] rfl rfl

/-- The record is well formed by the old `PendingOp.OK` (its count, its
lender, no closure lender) and not by the new (`GState.NoRefLender`). -/
theorem old_ok : 1 ≤ Layout.rcIncMax ∧ (Lender.slot [0x100]).OK gB 0x40 ∧
    ∀ y ∈ (Lender.slot [0x100]).nodes, gB.NoClosureLender y :=
  ⟨by decide, lender_B, noClosure⟩

theorem not_ok : ¬ (PendingOp.acquire 0x40 1 (.slot [0x100])).OK gB :=
  fun h => h.2.2.2 0x100 (List.mem_singleton_self _) gL 16 [0x40] rfl rfl

/-- **`RefSwapOK`'s last clause fails after the begin**: the record lends
through `g`. -/
theorem clause_fails : ¬ ∀ op ∈ gB.pend, 0x100 ∉ op.nodes :=
  fun h => h _ (List.mem_singleton_self _) (List.mem_singleton_self _)

/-- So no exchange changing `g`'s slot is `RefSwapOK` there: `Ref.set g v`
(`SwapLift`'s exchange, `g₁`'s body) among them. -/
theorem not_refSwapOK (Ψ : RetPolicy) (Q : Nat → Prop) (hf c : Nat → Nat) (b : ObjBody)
    (hb : b ≠ gL.2) : ¬ RefSwapOK Ψ Q hf c gB 0x100 gL b :=
  fun h => clause_fails (h.2.2.2.2 hb)

example : g₁.2 ≠ gL.2 := by decide

/-- **No other thread's step reaches that state under the discipline**:
`OtherStepP.discipline` keeps the discipline, which gives the clause
(`DisciplineP.refSwap_notLender`). -/
theorem no_other {c p : Nat → Nat} (σB : RunState) (hB : σB.g = gB) :
    ¬ OtherStepP A [] (fun _ => False) (fun _ => False) hfL c p σ σB := fun h => by
  have hd := (h.discipline discipline).2.1
  have hx : σB.g.V.heap 0x100 = some gL := by rw [hB]; rfl
  have := hd.refSwap_notLender hx rfl g₁.2 (by decide)
  rw [hB] at this
  exact clause_fails this

end SwapLender

end LeanObjectModelTests.MarkEvent
