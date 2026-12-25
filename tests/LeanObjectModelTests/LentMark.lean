/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnApply

/-!
# The call's own marking of a lent object (SC-2)

Non-vacuity of `LentMark` and `LentRun`, and of what the walk's check at
the own steps' `Q₀` admits. On `OwnApply.lean`'s `xs`, the call holding
one of `xX`'s two references and its caller's frame the other (`xhf`), `xX`
lent for in-place updates (`xQ = {0x40}`, `xQ₀ = ∅`):
- the call's own `lean_mark_mt` of `xX`, run alone, is a mark segment
  (`MarkSegment.solo`), whose end has `xX` at `markMtRc 2 = -2`;
- across it the caller sees a `LentRun` (`GRun.callMut`) and no
  `InPlaceRun` (`InPlaceRun.unshared`): `GRun.callMut`'s pre-SC-2
  `InPlaceRun` fails for this run (`GRun.callMutIdle` keeps it for an
  idle call's run, the witness `ApplyAux.nestRunMut` states);
- with `xX` in the own steps' set (`Q₀ = xQ`), the walk has no segment
  (`MarkSplit.start`'s `¬ Q₀`);
- the state after the start, `xX` reserved by the call's record, is a
  state of the discipline at `xQ` (`Discipline.reserved` asks `¬ Q` only
  of the reservations that are not the call's), while no other thread's
  step from `xs` reserves `xX` (its `EnvStep.walk` checks `xQ`);
- the lift of `[mark xX]` at `Q₀ ≠ Q` (`IRun.iLifts`);
- nesting: a callee passed the call's reference marks `xX`, and the
  resumed run gives the caller its `LentRun` (`GRun.nestInPlace`);
- `zX`, `xX` at `LEAN_RC_STUCK_ST`: its mark writes `LEAN_RC_STICKY`, a
  `LentRun` whose count change is no `CountMove` and no `RelyCount`;
- `rX`, a single-threaded ref lent as `xX` is: marked, then exchanged by
  the call's own `refx`, a `LentRun` across both; no `UpdateStep` of the
  marked ref;
- a code that marks `yX` (`nSpec`, after `OwnApply.lean`'s `yC` freed):
  the nest family without `CodeSpecs.OpsOnly` is false at it, and so are
  `CodeCall.post` and `CodeCall.globalInv` without `CodeSpec.OpsOnly`,
  their premises met at the code's entry over the global invariant
  (`n_entry`, `n_readsLaid`) but no `CallObs` reaching its return.
-/

namespace LeanObjectModelTests.LentMark

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv LeanObjectModelTests.OwnApply

private abbrev A : AddrProfile := .aarch64_va48

theorem xidle : xs.g.CallIdle := GState.callIdle_nil rfl

theorem xu : isUnshared xX.1.rc = true := by decide

theorem xhm : 0 < xs.mine 0x40 + xhf 0x40 := by decide

theorem xM : ∀ a, xQ a → ¬ xQ₀ a → 0 < xhf a := fun x hx _ => by subst hx; decide

/-- `xX`'s `MarkSet` is `xX` alone: it has no field. -/
theorem markSetX : MarkSet isUnshared xs.g.V.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := xs.g.V.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared xs.g.V.heap 1 (markStart isUnshared xs.g.V.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem preX : MarkMtPre 0x40 xs.g.V := by
  refine ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := xl) ho
  simp only [xl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp [xX]

/-- `xX` is private at `xs`: the frame's and the call's references are
its only ones (`Discipline.owned`). -/
theorem xowned : ¬ Accessible xhf xs 0x40 ∧ ¬ DelAccess xs 0x40 :=
  xdisc.owned 0x40 xX rfl xs_at xu

/-- The sequential walk of `xX` finishes. -/
theorem xrun : ∃ t, MarkRun isUnshared markMtRc (.start xs.g.V.heap 0x40) t ∧ t.todo = [] := by
  obtain ⟨S, hS, -⟩ := xdisc.inv.1
  exact markRun_terminates_of (P := isUnshared) (f := markMtRc) (fun _ h => isUnshared_markMtRc h) hS
    (.inr rfl) (fun h => absurd h (by decide))
    fun c hc o' ho' b hb => (((MarkReach.callAccessible xdisc xhm hc).child xdisc ho' hb).live_of xdisc).1

/-- **The call's own marking of the lent `xX` is a mark segment**
(`MarkSegment.solo`, its own steps protecting `xQ₀ = ∅`), its end `xs`
with `xX`'s count written to `markMtRc 2 = -2`. -/
theorem segment : ∃ reqs τ, MarkSegment A [] xQ₀ xQ xhf 0x40 reqs xs τ ∧
    τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) := by
  obtain ⟨t, ht, hte⟩ := xrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW, -⟩ := MarkSegment.solo (A := A) (Ψ := []) (Q₀ := xQ₀) xdisc xlaid xidle
    xs_at xu xhm preX markSetX (fun _ _ h => h) (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact xowned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact xowned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  refine ⟨_, _, hS, ?_⟩
  show V.heap 0x40 = _
  rw [hW.1]; decide

/-- **Across the mark, the caller sees a `LentRun`, and no `InPlaceRun`**
(`GRun.callMut` on the segment's run, `MarkSegment.grun`): `xX` ends at a
shared count, which no in-place run from its unshared one reaches
(`InPlaceRun.unshared`). -/
example : ∃ τ o', (∃ c p, GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p xs τ) ∧
    τ.g.V.heap 0x40 = some o' ∧ LentRun (xhf 0x40) xX o' ∧ ¬ InPlaceRun (xhf 0x40) xX o' := by
  obtain ⟨reqs, τ, hS, hτ⟩ := segment
  obtain ⟨c, p, hrun⟩ := hS.grun
  obtain ⟨o, o', ho, ho', hlr⟩ :=
    (hrun.callMut xdisc (fun _ h => h.elim) xM).2.2.2.2.2 0x40 rfl fun h => h
  rw [xs_at] at ho; cases ho
  rw [hτ] at ho'; cases ho'
  exact ⟨τ, _, ⟨c, p, hrun⟩, hτ, hlr, fun h => absurd (InPlaceRun.unshared h xu) (by decide)⟩

/-- **With `xX` among the own steps' objects, its marking has no
segment**: the start reserves the root's `MarkSet`, `xX` in it, which
the own walk's check at `Q₀ = xQ` refuses (`MarkSplit.start`). -/
example {reqs : List Nat} {τ : RunState} : ¬ MarkSegment A [] xQ xQ xhf 0x40 reqs xs τ := by
  rintro ⟨-, -, ⟨hf, -⟩ | ⟨_, _, _, _, _, _, s₀, _, hst, hb₀, ⟨r, hr, hbc, hw⟩, -⟩⟩
  · rcases hf with h | ⟨o, ho, hu⟩
    · exact absurd h (by decide)
    · rw [xs_at] at ho; cases ho; exact absurd hu (by decide)
  · obtain ⟨-, -, step⟩ := hst.busy (.inr hb₀)
    cases step with
    | start hw0 hu0 _ hMS _ hall _ _ _ _ _ _ _ _ hmk _ _ =>
      rw [hmk] at hr
      simp only [xs, List.nil_append, List.mem_singleton] at hr
      subst hr
      subst hw
      exact (hall _ (hMS.root _ hw0 hu0)).1 rfl
    | step hi => simp [xs] at hi
    | fail hi => simp [xs] at hi
    | finish hi => simp [xs] at hi

/-- **Mid-walk, a call-reserved lent object**: after the call's own start
of `xX`'s marking (`OwnStepM.markStart_of_private` at `xQ₀`), `xX` of `xQ`
is reserved by the call's record, and the state is one of the discipline
at `xQ` (`OwnStepM.discipline_mut`): `Discipline.reserved` asks `¬ Q`
only of what the call does not reserve. -/
example : Discipline xQ xhf (xs.markStart xhf 0x40 [0x40]) ∧
    (xs.markStart xhf 0x40 [0x40]).g.CallReserved 0x40 ∧ xQ 0x40 := by
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  have hst := OwnStepM.markStart_of_private (A := A) (Ψ := []) (Q₀ := xQ₀) xdisc xlaid xidle xs_at xu
    xhm markSetX preX fun x hx => by
      rw [hp x hx]
      exact ⟨fun h => h, fun h => xowned.1 h.accessible, xowned.2,
        GState.not_reserved_nil rfl _, GState.not_pendReach_nil rfl _⟩
  refine ⟨(hst.discipline_mut (fun _ h => h.elim) xM xdisc).2.1, ⟨xs.markRecord xhf 0x40 [0x40],
    by simp [RunState.markStart], rfl, by simp [RunState.markRecord]⟩, rfl⟩

/-- **No other thread's step from `xs` reserves `xX`**: a reservation
that is not the call's is outside `xQ` at the step's end (its
`Discipline.reserved`, `OtherStep.discipline`), and the step keeps the
call's records, none at `xs` (`OtherStep.callMarks`). -/
example {c p : Nat → Nat} {s' : RunState} (h : OtherStep A [] xQ xhf c p xs s') :
    ¬ s'.g.Reserved 0x40 := fun hr => by
  have hd' := (h.discipline xdisc).2.1
  refine (hd'.reserved 0x40 hr).2.1 (fun hc => ?_) rfl
  obtain ⟨r, hr', -, -⟩ := (GState.callReserved_congr h.callMarks 0x40).mp hc
  simp [xs] at hr'

/-- The call state at `xs`: the call's one reference to `xX`, no token. -/
def xcs : CallState := ⟨xV, xrd, xmine, [], []⟩

theorem xs_at_cs : xs.At xcs :=
  ⟨rfl, rfl, rfl, fun _ => by simp [xs, xcs], fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

/-- **The lift of `[mark xX]` at `Q₀ ≠ Q`** (`IRun.iLifts`, `ILifts.run`):
the contract's mark event, as the segment leaves it (`MarkSegment.iRun_of_laid`),
and `IRestarts`' mark case give what the lift asks, at the own steps'
`xQ₀ = ∅` and the discipline's `xQ`, `Fin` at every segment's end leaving
the mark's view (`xX` at `-2`). The segment itself, which exists only at
`xQ₀` (no segment at `xQ xQ`, above), is the observation's other-threads
side (`IEnvSteps`' mark case); `ILifts.run` runs the lift through it, to
a run of the call's own steps and the other threads' from `xs` to a state
at the event's end, `xX` at `-2`. -/
example {E : RuntimeEnv A} : ∃ reqs V rd, ∃ c p τ,
    GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p xs τ ∧
      τ.At (xcs.withView V rd) ∧ τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) ∧
      ILifts A [] xQ₀ xQ xhf (fun _ => False)
        (fun τ _ => τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2)) xs xcs [.mark 0x40 reqs V rd] := by
  obtain ⟨reqs, τ, hS, hτ⟩ := segment
  have hI : IRun E (fun _ => False) xcs [.mark 0x40 reqs τ.g.V τ.g.rd] (xcs.withView τ.g.V τ.g.rd) :=
    hS.iRun_of_laid (fun _ h => h.elim) xM xdisc xlaid xs_at_cs
      (.inr (show 0 < xmine 0x40 by decide)) (.nil _)
  have hno : ¬ ∃ t, CallEvent.own t ∈ [CallEvent.mark 0x40 reqs τ.g.V τ.g.rd] := fun ⟨t, ht⟩ => by
    simp at ht
  have hL : ILifts A [] xQ₀ xQ xhf (fun _ => False)
      (fun τ _ => τ.g.V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2)) xs xcs
      [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    hI.iLifts (fun _ h => h.elim) xs_at_cs xdisc xlaid xtoks (fun _ => xidle)
      (fun _ _ h => nomatch h) (fun h => absurd h hno)
      ⟨.inr fun _ _ _ _ h => h, fun τ' _ hV _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), by
        show τ'.g.V.heap 0x40 = _; rw [hV]; exact hτ⟩⟩
  have hE : IEnvSteps A [] xQ₀ xQ xhf xs xcs [.mark 0x40 reqs τ.g.V τ.g.rd] :=
    ⟨τ, hS, rfl, rfl, fun _ _ _ => trivial⟩
  obtain ⟨c, p, τ', hrun, hA, hfin⟩ :=
    hL.run (fun _ h => h.elim) xM hI hE xs_at_cs xdisc xlaid xtoks
  exact ⟨reqs, τ.g.V, τ.g.rd, c, p, τ', hrun, hA, hfin, hL⟩

/-! ### Nesting: a callee's own marking of what its caller lent -/

/-- The callee of `xs` passed its reference to `xX` (`a = xmine`). -/
abbrev ys : RunState := xs.callee xmine

abbrev yhf : Nat → Nat := xs.calleeHf xhf xmine

theorem yacc : Accessible yhf ys = Accessible xhf xs := by
  rw [← Accessible.resume, RunState.resume_callee (a := xmine) (σ := xs) (fun _ => Nat.le_refl _)]

/-- **A callee's own marking of the object its caller lent, seen from the
caller** (`GRun.nestInPlace`): the callee, passed the caller's reference
to `xX` (`Discipline.callee`), marks it alone (`MarkSegment.solo`, at the
policy `(xQ, xhf) :: []` and the own set `xQ₀ = ∅`); resumed, the
caller's run relates `xX` at entry and end by a `LentRun` at its frame's
reference, `xX` at the shared `-2`, which no `InPlaceRun` reaches. -/
example : ∃ t o', (∃ c p, GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p xs (xs.resume xmine t)) ∧
    t.g.V.heap 0x40 = some o' ∧ o'.1.rc = -2 ∧ LentRun (xhf 0x40) xX o' ∧
    ¬ InPlaceRun (xhf 0x40) xX o' := by
  have ha : ∀ q, xmine q ≤ xs.mine q := fun _ => Nat.le_refl _
  have hd : Discipline xQ yhf ys := xdisc.callee ha xidle
  obtain ⟨t, ht, hte⟩ := xrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW, -⟩ := MarkSegment.solo (A := A) (Ψ := [(xQ, xhf)]) (Q₀ := xQ₀) hd
    xwf.laid.laidOff xidle xs_at xu (by decide) preX markSetX (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact xowned.1 (yacc ▸ h.accessible))
    (fun x hx h => by rw [hp x hx] at h; exact xowned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  obtain ⟨c, p, hrun⟩ := hS.grun
  obtain ⟨hcall, -, hlent⟩ := GRun.nestInPlace (Ψ := []) xdisc ha xidle (fun _ h => h.elim) xM hrun
  obtain ⟨o, o', ho, ho', hlr⟩ := hlent 0x40 rfl fun h => h
  rw [xs_at] at ho; cases ho
  have hV : V.heap 0x40 = some ({ xX.1 with rc := -2 }, xX.2) := by rw [hW.1]; decide
  change V.heap 0x40 = _ at ho'
  rw [hV] at ho'; cases ho'
  exact ⟨_, _, ⟨c, p, hcall⟩, hV, rfl, hlr, fun h => absurd (InPlaceRun.unshared h xu) (by decide)⟩

/-! ### A stuck count marked sticky

`zX`, `xX` at `LEAN_RC_STUCK_ST`: a single-threaded count stuck by
overflow, held as `xX` is (the call one reference, the caller's frame the
other). `lean_mark_mt` writes it `LEAN_RC_STICKY` (`markMtRc`), a
multi-threaded count no other thread's count move reaches from the stuck
one (`¬ CountMove`: at or below `LEAN_RC_STICKY_DROP` a move never raises
it), nor a `RelyCount`: the third disjunct of `OwnStepM.discipline_mut`'s
count conclusion, `¬ Q₀ ∧ LentMark ∧ ¬ CountMove`, is the one this mark
takes. -/
def zX : Obj := (⟨Layout.rcStuckSt, 8, 0, 0⟩, .ctor [] [])

def zl : List (Nat × Obj) := [(0x40, zX)]

def zV : AllocView := ⟨.ofList zl, [], [(0x40, 8)]⟩

def zrd : ByteReader := readerOf zl

def zs : RunState := ⟨⟨zV, zrd, xheld, [], [], [], [], [], [], []⟩, xmine, fun _ => False, fun _ => False⟩

theorem zwf : zV.WF A zrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ zV.blocks, ((LeanHeap.ofList zl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ zl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList zl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [zV] at hq

theorem not_reach_zX {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach zV.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ zl, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem zs_at : zs.g.V.heap 0x40 = some zX := rfl

theorem zdisc : Discipline xQ xhf zs where
  inv := show GlobalInv zV xheld [] [] from
    ⟨globalCount_of_check (l := zl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => xsum q
  committed := RunState.committed_of_nil rfl fun q => xsum q
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList zl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; exact .root (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_zX ?_, not_reach_zX ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [zs_at] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [zs])
  pendingEdge := .of_nil (by simp [zs]) fun _ _ => by simp [zs]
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

theorem zu : isUnshared zX.1.rc = true := by decide

theorem zMarkSet : MarkSet isUnshared zs.g.V.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := zs.g.V.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared zs.g.V.heap 1 (markStart isUnshared zs.g.V.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem zpre : MarkMtPre 0x40 zs.g.V := by
  refine ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := zl) ho
  simp only [zl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp [zX]

theorem zowned : ¬ Accessible xhf zs 0x40 ∧ ¬ DelAccess zs 0x40 :=
  zdisc.owned 0x40 zX rfl zs_at zu

theorem zrun : ∃ t, MarkRun isUnshared markMtRc (.start zs.g.V.heap 0x40) t ∧ t.todo = [] := by
  obtain ⟨S, hS, -⟩ := zdisc.inv.1
  exact markRun_terminates_of (P := isUnshared) (f := markMtRc) (fun _ h => isUnshared_markMtRc h) hS
    (.inr rfl) (fun h => absurd h (by decide))
    fun c hc o' ho' b hb =>
      (((MarkReach.callAccessible zdisc (by decide) hc).child zdisc ho' hb).live_of zdisc).1

/-- The stuck count marked: `LEAN_RC_STICKY`, which no count move, and no
`RelyCount` at the frame's one reference, reaches from `LEAN_RC_STUCK_ST`. -/
theorem stuck_sticky : markMtRc Layout.rcStuckSt = Layout.rcSticky ∧
    ¬ CountMove Layout.rcStuckSt Layout.rcSticky ∧ ¬ RelyCount (xhf 0x40) Layout.rcStuckSt Layout.rcSticky := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro (h | ⟨h, -⟩)
    · have := (h (by decide)).2.2 (by decide); exact absurd this (by decide)
    · exact absurd h (by decide)
  · intro h; unfold RelyCount at h; rw [ite_eq_right_iff.mpr (by decide)] at h; exact absurd h (by decide)

/-- **The call's own marking of the stuck lent `zX`** (`MarkSegment.solo`):
a mark segment ending at `LEAN_RC_STICKY`; across it the caller sees a
`LentRun` at its frame's reference (`GRun.callMut`), which is no
`InPlaceRun` and whose count change is no `CountMove`, and the end is a
state of the discipline at `xQ`. -/
example : ∃ reqs τ o', MarkSegment A [] xQ₀ xQ xhf 0x40 reqs zs τ ∧ Discipline xQ xhf τ ∧
    τ.g.V.heap 0x40 = some o' ∧ o'.1.rc = Layout.rcSticky ∧ LentRun (xhf 0x40) zX o' ∧
    ¬ InPlaceRun (xhf 0x40) zX o' ∧ ¬ CountMove zX.1.rc o'.1.rc := by
  obtain ⟨t, ht, hte⟩ := zrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW, -⟩ := MarkSegment.solo (A := A) (Ψ := []) (Q₀ := xQ₀) zdisc zwf.laid.laidOff
    (GState.callIdle_nil rfl) zs_at zu (by decide) zpre zMarkSet (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact zowned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact zowned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  have hV : V.heap 0x40 = some ({ zX.1 with rc := Layout.rcSticky }, zX.2) := by rw [hW.1]; decide
  obtain ⟨c, p, hrun⟩ := hS.grun
  obtain ⟨hd', -, -, -, -, hlent⟩ := hrun.callMut zdisc (fun _ h => h.elim) xM
  obtain ⟨o, o', ho, ho', hlr⟩ := hlent 0x40 rfl fun h => h
  rw [zs_at] at ho; cases ho
  change V.heap 0x40 = _ at ho'
  rw [hV] at ho'; cases ho'
  exact ⟨_, _, _, hS, hd', hV, rfl, hlr, fun h => absurd (InPlaceRun.unshared h zu) (by decide),
    stuck_sticky.2.1⟩

/-- One reset object's corrections: its one entry. -/
theorem markResetLedger_singleton {H : LeanHeap} {S : List Nat} {held : Nat → Nat}
    {L : List InFlight} {c : Nat}
    (h : (H c).any (markMtResets ·.1.rc) = true ∧ resetGap H S held L c ≠ 0) :
    markResetLedger H S held L [c] = [.reset c (resetGap H S held L c)] := by
  simp only [markResetLedger, List.filterMap_cons, List.filterMap_nil, h, ne_eq, not_false_eq_true,
    and_self, ite_true]

/-- **The stuck count's correction, pinned** (`MarkSegment.solo`'s
ledger, `markResetLedger` at the start): the segment appends exactly one
entry, the reset of `zX`, whose gap is `0x70000000` less the edges to it
(none) and its holders' references (`2`), so that `GlobalCount` reads the
sticky count. -/
example : ∃ τ, MarkSegment A [] xQ₀ xQ xhf 0x40 (Classical.choose zrun).reqs zs τ ∧
    τ.g.L = [.reset 0x40 (0x70000000 - 2)] := by
  obtain ⟨ht, hte⟩ := Classical.choose_spec zrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, -, S, hSup, rfl⟩ := MarkSegment.solo (A := A) (Ψ := []) (Q₀ := xQ₀) zdisc
    zwf.laid.laidOff (GState.callIdle_nil rfl) zs_at zu (by decide) zpre zMarkSet (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact zowned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact zowned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  have hdone : (Classical.choose zrun).done = [0x40] := by
    have hset := (MarkRun.complete (fun _ h => isUnshared_markMtRc h) (fun h => absurd h (by decide))
      ht hte).1
    exact List.perm_singleton.mp (hset.perm zMarkSet)
  have he : edgesFrom zs.g.V.heap S 0x40 = 0 := by
    have key : ∀ b, ((zs.g.V.heap b).map fun o => o.2.refs.count 0x40).getD 0 = 0 := fun b => by
      cases h : zs.g.V.heap b with
      | none => rfl
      | some o =>
        have h1 := mem_of_lookup (l := zl) h
        simp only [zl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
        obtain ⟨-, rfl⟩ := h1; rfl
    clear hSup hS
    induction S with
    | nil => rfl
    | cons b S ih => rw [edgesFrom_cons, key b, ih]
  have hres : (zs.g.V.heap 0x40).any (markMtResets ·.1.rc) = true := by rw [zs_at]; decide
  have hh : xheld 0x40 = 2 := by decide
  have hL0 : zs.g.L = [] := rfl
  have hH0 : zs.g.held = xheld := rfl
  refine ⟨_, hS, ?_⟩
  dsimp only
  rw [hdone, hL0, hH0]
  have hgap : resetGap zs.g.V.heap S xheld [] 0x40 = 0x70000000 - 2 := by
    unfold resetGap; rw [he, hh, ledgerAt_nil]; omega
  have hcond : (zs.g.V.heap 0x40).any (markMtResets ·.1.rc) = true ∧
      resetGap zs.g.V.heap S xheld [] 0x40 ≠ 0 := ⟨hres, by rw [hgap]; omega⟩
  rw [markResetLedger_singleton hcond, hgap, List.nil_append]

/-! ### A lent ref, marked, then exchanged

`rX`, a single-threaded ref at count 2 holding the scalar `box 0`, held
as `xX` is and lent as it is (`xQ`, `xQ₀ = ∅`). The call's own marking
makes it multi-threaded (`-2`); its exchange of the scalar for `box 1`
is then the call's own exchange of a shared ref (`OwnStepM.refx`), and
the run, the mark and the exchange, is one across which the caller sees
a `LentRun` (`GRun.callMut`; the exchange an `InPlaceStep`'s shared slot
write). No update of the ref is a step there: `UpdateStep` asks a ref
at a positive count (`Obj.UpdateGuard`). -/
def rX : Obj := (⟨2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

def rl : List (Nat × Obj) := [(0x40, rX)]

def rV : AllocView := ⟨.ofList rl, [], [(0x40, 16)]⟩

def rrd : ByteReader := readerOf rl

def rs : RunState := ⟨⟨rV, rrd, xheld, [], [], [], [], [], [], []⟩, xmine, fun _ => False, fun _ => False⟩

theorem rwf : rV.WF A rrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ rV.blocks, ((LeanHeap.ofList rl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ rl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList rl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [rV] at hq

theorem not_reach_rX {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach rV.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ rl, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem rs_at : rs.g.V.heap 0x40 = some rX := rfl

theorem rdisc : Discipline xQ xhf rs where
  inv := show GlobalInv rV xheld [] [] from
    ⟨globalCount_of_check (l := rl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => xsum q
  committed := RunState.committed_of_nil rfl fun q => xsum q
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList rl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [rs_at] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_rX ?_, not_reach_rX ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [rs_at] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [rs])
  pendingEdge := .of_nil (by simp [rs]) fun _ _ => by simp [rs]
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

theorem ru : isUnshared rX.1.rc = true := by decide

theorem rMarkSet : MarkSet isUnshared rs.g.V.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := rs.g.V.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared rs.g.V.heap 1 (markStart isUnshared rs.g.V.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem rpre : MarkMtPre 0x40 rs.g.V := by
  refine ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := rl) ho
  simp only [rl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1; simp [rX]

theorem rowned : ¬ Accessible xhf rs 0x40 ∧ ¬ DelAccess rs 0x40 :=
  rdisc.owned 0x40 rX rfl rs_at ru

theorem rrun : ∃ t, MarkRun isUnshared markMtRc (.start rs.g.V.heap 0x40) t ∧ t.todo = [] := by
  obtain ⟨S, hS, -⟩ := rdisc.inv.1
  exact markRun_terminates_of (P := isUnshared) (f := markMtRc) (fun _ h => isUnshared_markMtRc h) hS
    (.inr rfl) (fun h => absurd h (by decide))
    fun c hc o' ho' b hb =>
      (((MarkReach.callAccessible rdisc (by decide) hc).child rdisc ho' hb).live_of rdisc).1

/-- The ref marked. -/
def rM : Obj := ({ rX.1 with rc := -2 }, rX.2)

/-- The ref after the exchange: `box 1` for `box 0`. -/
def rE : Obj := (rM.1, .sealed .ref 16 [3])

/-- The state after the call's exchange at `τ`. -/
def swapR (τ : RunState) : RunState :=
  ⟨⟨{ τ.g.V with heap := τ.g.V.heap.set 0x40 rE }, writeBytes τ.g.rd 0x40 rE.encode,
    τ.g.held, τ.g.L, τ.g.D, τ.g.dels, τ.g.raw,
    τ.g.resv, τ.g.marks, τ.g.pend⟩,
    τ.mine, τ.mineTok, τ.hfTok⟩

/-- **The call's own marking of the lent ref, then its exchange**: the
mark segment ends at `rM` (`MarkSegment.solo`); from there the exchange is
an own step (`OwnStepM.refx`: the ref shared, the exchange `RefSwapOK`,
the caller's frame retaining the protected ref itself); across both the
caller sees a `LentRun` from `rX` to `rE`, which is no `InPlaceRun`; and
no update of the marked ref is an `UpdateStep`. -/
example : ∃ reqs τ, MarkSegment A [] xQ₀ xQ xhf 0x40 reqs rs τ ∧ τ.g.V.heap 0x40 = some rM ∧
    OwnStepM A [] xQ₀ xQ xhf (fun _ => 0) (fun _ => 0) τ (swapR τ) ∧
    (∃ c p, GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p rs (swapR τ)) ∧
    (swapR τ).g.V.heap 0x40 = some rE ∧ LentRun (xhf 0x40) rX rE ∧ ¬ InPlaceRun (xhf 0x40) rX rE ∧
    ∀ c p g' o', ¬ UpdateStep A xQ₀ c p τ.g g' 0x40 rM o' := by
  obtain ⟨t, ht, hte⟩ := rrun
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW, S, -, hKe⟩ := MarkSegment.solo (A := A) (Ψ := []) (Q₀ := xQ₀) rdisc rwf.laid.laidOff
    (GState.callIdle_nil rfl) rs_at ru (by decide) rpre rMarkSet (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact rowned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact rowned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  have hK : ∀ e ∈ K, ∃ a d, e = .reset a d := hKe ▸ markResetLedger_resets
  have hV : V.heap 0x40 = some rM := by rw [hW.1]; decide
  have hlen : rE.encode.length ≤ rM.extent := by decide
  have hstep : OwnStepM A [] xQ₀ xQ xhf (fun _ => 0) (fun _ => 0)
      { rs with g := { rs.g with V := V, rd := rd, L := rs.g.L ++ K } }
      (swapR { rs with g := { rs.g with V := V, rd := rd, L := rs.g.L ++ K } }) :=
    .refx (x := 0x40) (o := rM) (b := rE.2) {
      obj := hV
      write := .ref
      ok := ⟨⟨16, [1], rfl⟩, by decide, fun _ _ h => absurd h (Nat.lt_irrefl 0),
        fun P R hm a oa hP _ _ _ => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
          subst hP; exact .root (by decide),
        fun _ op h => nomatch h⟩
      notQ := id
      notD := List.not_mem_nil
      noStale := fun z => List.count_eq_zero.mpr fun h => by
        obtain ⟨a, d, he⟩ := hK _ (by simpa [rs] using h)
        cases he
      reach := .root (.inl (show 0 < xmine 0x40 + xhf 0x40 by decide))
      view := rfl
      consumedEq := fun _ => by rw [show rE.2.refs = [] by decide]; rfl
      producedEq := fun _ => by rw [show rM.2.refs = [] by decide]; rfl
      consumed := fun _ => Nat.zero_le _
      consumedHeld := fun _ => Nat.zero_le _
      mine := funext fun _ => by simp [swapR]
      held := funext fun _ => by simp [swapR]
      ledger := rfl
      D := rfl
      dels := rfl
      raw := rfl
      resv := rfl
      marks := rfl
      writes := fun x hx => writeBytes_writesOnly _ _ _ x (by omega)
      objAt := fun _ => ObjAt.of_encode (o := (rM.1, rE.2)) (by decide) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)
      stutter := .inr (by decide)
      mineTok := rfl
      hfTok := rfl
      idle := GState.callIdle_nil rfl
      pend := rfl
      words := ⟨16, 1, 3, rfl, rfl, .inl (by decide)⟩
      noWin := fun _ h => nomatch h }
  obtain ⟨c, p, hrun⟩ := hS.grun
  have hall := hrun.append (.own hstep (.done _))
  obtain ⟨-, -, -, -, -, hlent⟩ := hall.callMut rdisc (fun _ h => h.elim) xM
  obtain ⟨o, o', ho, ho', hlr⟩ := hlent 0x40 rfl fun h => h
  have hE : (swapR { rs with g := { rs.g with V := V, rd := rd, L := rs.g.L ++ K } }).g.V.heap 0x40 =
      some rE := by simp [swapR, LeanHeap.set]
  rw [rs_at] at ho; cases ho
  rw [hE] at ho'; cases ho'
  refine ⟨_, _, hS, hV, hstep, ⟨_, _, hall⟩, hE, hlr, fun h => absurd (InPlaceRun.unshared h ru) (by decide),
    fun _ _ _ _ h => absurd (show (0 : Int) < -2 from h.guard) (by decide)⟩


/-! ## The mark's domain (S2)

`ILifts` and `IRestarts` ask a mark's domain at the state before it
(`MarkDom Q₀`): a tagged scalar root, or no object of its `MarkSet` in
the own steps' `Q₀`. With `xX` in `Q₀`, the mark of `xX` is outside it,
and the clause excludes nothing a lifted run reaches: no lifted run of
the mark exists (`ILiftTraceP.not_of_markDom`), nor other threads' steps
for it (`IEnvStepsP.not_of_markDom`), as no segment does. -/

theorem not_markDom : ¬ MarkDom xQ xs.g.V.heap 0x40 := by
  rintro (h | h)
  · exact absurd h (by decide)
  · exact h [0x40] markSetX 0x40 (List.mem_singleton_self _) rfl

example {s : CallState} {reqs : List Nat} {V : AllocView} {rd : ByteReader} {evs : List CallEvent}
    {τ : RunState} :
    ¬ ILiftTrace A [] xQ xQ xhf xs s (.mark 0x40 reqs V rd :: evs) τ ∧
      ¬ IEnvSteps A [] xQ xQ xhf xs s (.mark 0x40 reqs V rd :: evs) :=
  ⟨ILiftTraceP.not_of_markDom xdisc.inv not_markDom, IEnvStepsP.not_of_markDom xdisc.inv not_markDom⟩

/-- At `Q₀ = ∅` the mark of `xX` is in its domain. -/
example : MarkDom xQ₀ xs.g.V.heap 0x40 := .inr fun _ _ _ _ h => h

/-! ## The merged nest statements need `OpsOnly` (S2)

`ApplyAux.nestRunMut`, `ApplyAux.nestKept` and
`ApplyAux.nestKept_or_published` ask every code to be observed as
operations alone (`CodeSpecs.OpsOnly`). Without it they are false: on
`OwnApply.lean`'s `lean_apply_2(yC, yX, box 0)` from `ys` (`yX` lent at
count 3, the call holding two of its references, its caller's frame
the third), a code that marks `yX` and returns it (`nSpec`) is legal,
and the application's domain holds (`nDom`). Every run to the outcome
ends at `nV`, with `yX` at `markMtRc 3 = -3`, so no loan of `yX` there
is related to `yX` by an `InPlaceRun` (`InPlaceRun.unshared`), and no
loan before a publishing step is shared after one. -/

section NestMark

/-- After the release of `yC` and the code's `lean_mark_mt` of `yX`. -/
def nV : AllocView := { yV₁ with heap := yV₁.heap.markRc [0x40] markMtRc }

def nrd : ByteReader := writeBytes yrd 0x40 (rcBytes (markMtRc 3))

theorem nV_X : nV.heap 0x40 = some ({ yX.1 with rc := -3 }, yX.2) := by decide

/-- The code's observation: its mark of `yX`. -/
def nObs : ICallObs := ⟨[.mark 0x40 [] nV nrd], none⟩

/-- A code of two arguments that marks the first, `yX`, and returns it,
at the entry `lean_apply_2(yC, yX, box 0)` reaches from `OwnApply.ys`. -/
def nSpec : CodeSpec where
  Pre xs V rd := xs = [0x40, box 0] ∧ V = yV₁ ∧ rd = yrd
  Exec _ _ _ io out := io = nObs ∧ out = .ok (0x40, nV, nrd)
  bound _ _ := 0

def nSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some nSpec else none

theorem nWrites : MarkWrites [0x40] markMtRc yV₁ yrd nV nrd := by
  refine ⟨rfl, fun x hx => writeBytes_writesOnly _ 0x40 _ x ?_, fun c hc o ho => ?_⟩
  · rcases hx 0x40 (List.mem_singleton_self _) with h | h
    · exact .inl h
    · exact .inr (by simpa [rcBytes] using h)
  · rw [List.mem_singleton] at hc; subst hc
    rw [yV₁_X] at ho; cases ho
    exact writeBytes_bytesAt _ _ _

theorem nMarkSet : MarkSet isUnshared yV₁.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := yV₁.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared yV₁.heap 1 (markStart isUnshared yV₁.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem nPre : MarkMtPre 0x40 yV₁ := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [yV₁_X]; rfl), fun M _ c _ o ho sz fs => ?_⟩
  simp only [yV₁, AllocView.freeObj, LeanHeap.erase] at ho
  split at ho
  · cases ho
  · have := mem_of_lookup ho
    simp only [yl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [yX, yC]

theorem nRet : MarkRet yV₁.heap yrd 0x40 [] nV.heap nrd := by
  refine ⟨_, .step (.mark (x := 0x40) (rest := []) (o := yX) rfl (by decide) yV₁_X (by decide)) (.refl _),
    rfl, rfl, fun c hc => ?_, fun c hc o ho => ?_, fun c hc o ho y h1 h2 => ?_⟩
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc; decide
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    rw [yV₁_X] at ho; cases ho
    exact writeBytes_bytesAt _ _ _
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    exact writeBytes_writesOnly _ 0x40 _ y (.inr (by simpa [rcBytes] using h1))

theorem nRefs : argRefs [0x40, box 0] = resultRefs 0x40 := funext fun q => by
  rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
  by_cases hq : q = 0x40
  · subst hq; simp [argRefs, single, resultRefs, show ¬ IsScalar 0x40 by decide]
  · simp [argRefs, single, resultRefs, hq]

theorem nLegal {E : RuntimeEnv A} : nSpec.Legal E [0x40, box 0] yV₁ yrd := by
  rintro io out ⟨rfl, rfl⟩
  refine ⟨⟨⟨by decide, rfl, _, .mark (.inr (show 0 < argRefs [0x40, box 0] 0x40 by decide)) (by decide)
    nPre (fun h => ?_) nRet (.nil _), rfl, rfl, nRefs, rfl, rfl⟩,
    ⟨⟨[0x40], nMarkSet, nWrites⟩, trivial⟩, fun e he => by cases he⟩, Nat.le_refl 0⟩
  rcases h with h | ⟨o, ho, hu⟩
  · exact absurd h (by decide)
  · rw [show (CallState.entry [0x40, box 0] yV₁ yrd).view.heap 0x40 = some yX from yV₁_X] at ho
    cases ho; exact absurd hu (by decide)

theorem nLegalI {E : RuntimeEnv A} :
    ∀ fn spec, nSpecs fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd := by
  intro fn spec hS xs V rd hpre
  simp only [nSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) nLegal
  · cases hS

/-- The code marks: its table is not observed as operations alone. -/
theorem nSpecs_not_opsOnly : ¬ CodeSpecs.OpsOnly nSpecs := fun h => by
  obtain ⟨obs, he⟩ := h 0x1000 nSpec rfl _ _ _ _ _ (show nSpec.Exec [0x40, box 0] yV₁ yrd nObs
    (.ok (0x40, nV, nrd)) from ⟨rfl, rfl⟩)
  have := congrArg ICallObs.events he
  simp only [nObs, CallObs.toI] at this
  cases e : obs.states with
  | nil => rw [e] at this; cases this
  | cons t ts => rw [e] at this; cases this

/-- `lean_apply_2(yC, yX, box 0)`: `yC` freed, then its code marks `yX`. -/
theorem nApply (E : RuntimeEnv A) :
    ApplyAux nSpecs E 1 0x100 [0x40, box 0] OwnApply.ys.g.V OwnApply.ys.g.rd (.ok (0x40, nV, nrd)) := by
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  refine ⟨yHdr, 0x1000, 2, [], rfl, ?_⟩
  simp only [show applyCase ([] : List Nat).length 2 [0x40, box 0].length = .exact by decide]
  exact ⟨nSpec, rfl, yV₁, yrd, yrel, ⟨rfl, rfl, rfl⟩, _, rfl, rfl⟩

/-- The application's domain: the release's (`yRelDom`), and the code's
contract among other threads, whose one event, the mark, reserves
nothing of `xQ₀ = ∅` (`MarkDom`) and ends idle (`MarkSegment`). -/
theorem nDom (E : RuntimeEnv A) : ApplyDom A [] xQ₀ xQ xhf nSpecs E (fun _ _ => True) 1 OwnApply.ys 0x100 [0x40, box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  intro hdr fn ar fixed ho
  rw [show OwnApply.ys.g.V.heap 0x100 = some yC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 2 [0x40, box 0].length = .exact by decide]
  refine ⟨yRelDom fun h => h, fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [nSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro _ _ _ hidle _ _ _ _ hpre
  refine ⟨nLegalI (E := E) 0x1000 nSpec rfl _ _ _ hpre, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨rfl, -⟩ := hx
  exact ⟨hidle, .inr fun _ _ _ _ h => h, fun τ hS _ _ _ _ _ => ⟨hS.2.1, trivial⟩⟩

/-- **No run to the outcome keeps `yX` the call's loan in place**: it
ends at `nV`, where `yX` is at `-3`, which no `InPlaceRun` from `yX`
(unshared) reaches. -/
theorem nNoInPlace {u : RunState} (hV : u.g.V = nV) (n : Nat) :
    ¬ ∃ o', u.g.V.heap 0x40 = some o' ∧ InPlaceRun n yX o' := by
  rintro ⟨o', ho', hip⟩
  rw [hV, nV_X] at ho'; cases ho'
  exact absurd (InPlaceRun.unshared hip (by decide)) (by decide)

set_option linter.unusedVariables false in
/-- **`ApplyAux.nestKept` without `OpsOnly` is false.** -/
theorem nestKept_marking_false : ¬ ∀ {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {P : Nat → RunState → Prop} {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hu : isUnshared o.1.rc = true) (hQx : Q x)
    (hk : argRefs (f :: args) x < σ.mine x),
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
      ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o' := fun h => by
  obtain ⟨-, -, -, u, -, hV, -, -, -, -, -, o', hl', hip⟩ := h (Ψ := []) (Q₀ := xQ₀) (Q := xQ) (hf := xhf)
    (P := fun _ _ => True) (E := .anyRoom A) (fun _ h => h.elim) (fun x hx _ => by subst hx; decide)
    1 OwnApply.ys (nApply _) (nDom _) ydisc ylaid ytoks (GState.callIdle_nil rfl) yArgs yLoan (by decide) rfl
    (by decide)
  exact nNoInPlace hV 0 ⟨o', hl'.1, hip⟩

set_option linter.unusedVariables false in
/-- **`ApplyAux.nestRunIdle` without `OpsOnly` is false**: its run of
own steps between idle states would relate `yX` at the end to `yX` by
an `InPlaceRun` (`GRun.callMutIdle`), which none at `-3` is. -/
theorem nestRunIdle_marking_false : ¬ ∀ {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat}
    {S : CodeSpecs} {E : RuntimeEnv A} {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader},
    ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')) →
    ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args →
    Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
    (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧ u₁.g.CallIdle) ∧
          ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ P r u := fun h => by
  obtain ⟨c, p, u, hA, hV, -⟩ := h (Ψ := []) (Q₀ := xQ₀) (Q := xQ) (hf := xhf)
    (P := fun _ _ => True) (E := .anyRoom A) (fun _ h => h.elim) (fun x hx _ => by subst hx; decide)
    1 OwnApply.ys (nApply _) (nDom _) ydisc ylaid ytoks (GState.callIdle_nil rfl) yArgs
  obtain ⟨o, o', ho, ho', hr⟩ := hA.of_above.callMutIdle ydisc (fun _ h => h.elim)
    (fun x hx _ => by subst hx; decide) 0x40 rfl id
  rw [OwnApply.ys_at] at ho; cases ho
  exact nNoInPlace hV _ ⟨o', ho', hr⟩

set_option linter.unusedVariables false in
/-- **`ApplyAux.nestRunMut` without `OpsOnly` is false**: its
`InPlaceRun` clause, at `yX`. -/
theorem nestRunMut_marking_false : ¬ ∀ {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {P : Nat → RunState → Prop} {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q),
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ x o, LoanLive hf σ x o → LoanTrace hf x o tr) ∧
      (∀ x, Q x → ¬ Q₀ x → ∃ o o', σ.g.V.heap x = some o ∧ u.g.V.heap x = some o' ∧
        InPlaceRun (hf x) o o') ∧
      ∀ st ∈ tr, st.own = true → ∀ q, σ.mine q - argRefs (f :: args) q ≤ st.post.mine q := fun h => by
  obtain ⟨-, -, -, u, -, hV, -, -, -, -, -, hip, -⟩ := h (Ψ := []) (Q₀ := xQ₀) (Q := xQ) (hf := xhf)
    (P := fun _ _ => True) (E := .anyRoom A) (fun _ h => h.elim) (fun x hx _ => by subst hx; decide)
    1 OwnApply.ys (nApply _) (nDom _) ydisc ylaid ytoks (GState.callIdle_nil rfl) yArgs
  obtain ⟨o, o', ho, ho', hr⟩ := hip 0x40 rfl id
  rw [OwnApply.ys_at] at ho; cases ho
  exact nNoInPlace hV _ ⟨o', ho', hr⟩

set_option linter.unusedVariables false in
/-- **`ApplyAux.nestKept_or_published` without `OpsOnly` is false**:
its first disjunct as `nestKept_marking_false`'s; its second asks a
loan related to `yX` by an `InPlaceRun` that is shared, which none is
(`InPlaceRun.unshared`). -/
theorem nestKept_or_published_marking_false : ¬ ∀ {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat}
    {S : CodeSpecs} {P : Nat → RunState → Prop} {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x)
    (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hQx : Q x)
    (hk : argRefs (f :: args) x < σ.mine x),
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧
      (((∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
          ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o') ∨
        ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (w : RunState) (om : Obj),
          tr = pre ++ st :: tail ∧ TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) pre cp pp σ w ∧
          OwnStepM A Ψ Q₀ Q hf st.c st.p w st.post ∧ st.own = true ∧
          (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post x ob) ∧ LoanLive hf w x om ∧
          InPlaceRun 0 o om ∧ OwnStepPublishes Q₀ hf st.c w st.post x ∧
          isUnshared om.1.rc = false) := fun h => by
  have hh := h (Ψ := []) (Q₀ := xQ₀) (Q := xQ) (hf := xhf)
    (P := fun _ _ => True) (E := .anyRoom A) (fun _ h => h.elim) (fun x hx _ => by subst hx; decide)
    1 OwnApply.ys (nApply _) (nDom _) ydisc ylaid ytoks (GState.callIdle_nil rfl) yArgs yLoan rfl (by decide)
  obtain ⟨_, _, _, u, _, hV, _, _, _, _, hor⟩ := hh
  rcases hor with ⟨-, o', hl', hip⟩ | ⟨-, -, -, -, -, -, om, -, -, -, -, -, -, hip, -, hsh⟩
  · exact nNoInPlace hV 0 ⟨o', hl'.1, hip⟩
  · rw [InPlaceRun.unshared hip (by decide)] at hsh; cases hsh

/-- **The general form over the marking code** (`ApplyAux.nestRunMutLent`,
through `ApplyAux.nestRun` and `ILiftsAt.codeRunSeq`, the mark the
code's last event): the application nests as one caller run to `nV`,
across which the caller sees `yX` by a `LentRun` at its frame's
reference, `yX` at `-3`. -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState) (o' : Obj),
    TRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) tr c p OwnApply.ys u ∧ u.g.V = nV ∧
      u.g.CallIdle ∧ u.g.V.heap 0x40 = some o' ∧ LentRun (xhf 0x40) yX o' ∧ o'.1.rc = -3 := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, hui, -, hlent, -⟩ := ApplyAux.nestRunMutLent (A := A)
    (fun _ h => h.elim) (fun x hx _ => by subst hx; decide) 1 OwnApply.ys (nApply E) (nDom E) ydisc ylaid
    ytoks (GState.callIdle_nil rfl) yArgs
  obtain ⟨o, o', ho, ho', hlr⟩ := hlent 0x40 rfl id
  rw [OwnApply.ys_at] at ho; cases ho
  have ho'' := ho'
  rw [hV, nV_X] at ho''; cases ho''
  exact ⟨tr, c, p, u, _, htr, hV, hui, ho', hlr, rfl⟩

/-! ### `CodeCall.post` and `CodeCall.globalInv` need `OpsOnly`

The code's entry, after `yC`'s free, is over the global invariant (the
threads outside the call holding `yX`'s other two references), its
layout and storage laid, and the code legal there. Its one execution
marks `yX`, so no observation of operations alone (`CallObs.toI`) is
one the spec admits: the old forms' `∃ obs : CallObs` fails. -/

theorem yV₁_heap : yV₁.heap = LeanHeap.ofList [(0x40, yX)] := funext fun c => by
  by_cases e : c = 0x100
  · subst e; rfl
  · by_cases e' : c = 0x40
    · subst e'; rfl
    · have b1 : (c == 0x40) = false := by simpa using e'
      have b2 : (c == 0x100) = false := by simpa using e
      simp [yV₁, yV, AllocView.freeObj, LeanHeap.erase, LeanHeap.ofList, yl, List.lookup, e, b1, b2]

def nExt : Nat → Nat := heldOf [(0x40, 2)]

theorem n_held : (fun q => nExt q + argRefs ([0x40, box 0] ++ []) q) = heldOf [(0x40, 3)] :=
  funext fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · have hb : (q == 0x40) = false := by simpa using h
      by_cases hs : IsScalar q
      · simp [nExt, heldOf, argRefs, List.lookup, hb, hs]
      · have hq : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
        have hm : q ∉ [0x40, box 0] := by simp [h, hq]
        simp [nExt, heldOf, argRefs, List.lookup, hb, hs, List.count_eq_zero_of_not_mem hm]

/-- The code's entry over the global invariant. -/
theorem n_entry : CallGlobal nExt [] [] (CallState.entry ([0x40, box 0] ++ []) yV₁ yrd) [] := by
  refine CallGlobal.entry ?_ (UntrackedSkips.nil _) fun c o ho => ?_
  · show GlobalInv yV₁ (fun q => nExt q + argRefs ([0x40, box 0] ++ []) q) ([] ++ []) []
    rw [n_held, List.append_nil]
    refine ⟨?_, fun _ h => (nomatch h)⟩
    show GlobalCount yV₁.heap _ _ _
    rw [yV₁_heap]; exact globalCount_of_check (by decide)
  · have ho : yV₁.heap c = some o := ho
    rw [yV₁_heap] at ho
    have := mem_of_lookup ho
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨by unfold RcRange; decide, by decide⟩

/-- Its layout and storage: `yV`'s, `yC` freed. -/
theorem n_readsLaid :
    (CallState.entry ([0x40, box 0] ++ []) yV₁ yrd).ReadsLaid A (fun _ => False) [] := by
  refine ⟨⟨fun _ => False, ?_, fun _ _ _ _ h => h⟩, fun c _ o ho _ => ?_, fun _ h => (nomatch h),
    fun _ h => (nomatch h)⟩
  · exact (ywf.laid.laidOff (X := fun _ => False)).freeObj (p := 0x100) (n := 24) (by decide)
      (fun _ _ => rfl)
  · have ho : yV₁.heap c = some o := ho
    rw [yV₁_heap] at ho
    have := mem_of_lookup ho
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨⟨8, by decide⟩, show 0x40 < 2 ^ 48 by decide⟩

theorem n_not_toI {obs : CallObs} (he : obs.toI = nObs) : False := by
  have := congrArg ICallObs.events he
  simp only [nObs, CallObs.toI] at this
  cases e : obs.states with
  | nil => rw [e] at this; cases this
  | cons t ts => rw [e] at this; cases this

set_option linter.unusedVariables false in
/-- **`CodeCall.post` without `OpsOnly` is false**: the code's return is
legal (`CodeCall.post_events`), but through no `CallObs`. -/
theorem codeCall_post_marking_false : ¬ ∀ {R : Nat → Prop} {resv : List (Nat × Nat)}
    {ext B : Nat → Nat} {L K : List InFlight} {D : List Nat} {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)),
    ∃ obs : CallObs, spec.Exec l V₀ rd₀ obs.toI (.ok (g, V₂, rd₂)) ∧
      CallPost E spec.globals spec.policy l V₀ rd₀ obs (.ok (g, V₂, rd₂)) := fun h => by
  obtain ⟨obs, ⟨he, -⟩, -⟩ := h (B := fun _ => 0) (E := .anyRoom A) (spec := nSpec)
    (l := [0x40, box 0]) (rest := []) (V₀ := yV₁) (rd₀ := yrd) (V₂ := nV) (rd₂ := nrd) (g := 0x40)
    n_readsLaid (fun _ h => h) (fun _ _ _ => nLegal) ⟨nObs, rfl, rfl⟩ (fun _ h => h.elim)
    (fun _ => Nat.zero_le _) n_entry CallReads.nil
  exact n_not_toI he

set_option linter.unusedVariables false in
/-- **`CodeCall.globalInv` without `OpsOnly` is false**: the code's
return keeps the invariant (`CodeCall.globalInv_events`), its run's
entries its events', but along no `CallObs`. -/
theorem codeCall_globalInv_marking_false : ¬ ∀ {R : Nat → Prop} {resv : List (Nat × Nat)}
    {ext B : Nat → Nat} {L K : List InFlight} {D : List Nat} {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)),
    g < addrSpace ∧
      ∃ (obs : CallObs) (K₂ : List InFlight), spec.Exec l V₀ rd₀ obs.toI (.ok (g, V₂, rd₂)) ∧
        TraceSkips (CallState.entry l V₀ rd₀) obs.states K₂ ∧
        CallGlobal ext L D (CallState.entry (g :: rest) V₂ rd₂) (K ++ K₂) ∧
        CallReads R B L D (CallState.entry (g :: rest) V₂ rd₂) ∧
        (CallState.entry (g :: rest) V₂ rd₂).ReadsLaid A R resv := fun h => by
  obtain ⟨-, obs, -, ⟨he, -⟩, -⟩ := h (B := fun _ => 0) (E := .anyRoom A) (spec := nSpec)
    (l := [0x40, box 0]) (rest := []) (V₀ := yV₁) (rd₀ := yrd) (V₂ := nV) (rd₂ := nrd) (g := 0x40)
    n_readsLaid (fun _ h => h) (fun _ _ _ => nLegal) ⟨nObs, rfl, rfl⟩ (fun _ h => h.elim)
    (fun _ => Nat.zero_le _) n_entry CallReads.nil
  exact n_not_toI he

/-- And the general forms hold there: the code's return, legal, through
its marking observation (`CodeCall.post_events`). -/
example : ∃ io, nSpec.Exec [0x40, box 0] yV₁ yrd io (.ok (0x40, nV, nrd)) ∧
    SCallPost (.anyRoom A) nSpec.globals nSpec.policy [0x40, box 0] yV₁ yrd io
      (.ok (0x40, nV, nrd)) :=
  CodeCall.post_events (B := fun _ => 0) n_readsLaid (fun _ h => h) (fun _ _ _ => nLegal)
    ⟨nObs, rfl, rfl⟩ (fun _ h => h.elim) (fun _ => Nat.zero_le _) n_entry CallReads.nil


end NestMark

end LeanObjectModelTests.LentMark
