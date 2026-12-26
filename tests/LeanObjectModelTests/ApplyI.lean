/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallLiftI
import LeanObjectModelTests.EnvStepP

/-!
# The interleaved application (`ApplyI.lean`, `ApplyIRun.lean`)

Non-vacuity of `ApplyAuxI`, `ApplyEnvSteps`, `ApplyDomI` and
`ApplyAuxI.nestRun`, on `lean_apply_2(rC, box 0, box 3)` of
`OwnApply.lean` (`rs`: the shared closure `rC` at `-3`, held by the
call, its caller's frame and another thread), its code `relSpecI`
(`CallLiftI.lean`: among other threads, another thread may release its
reference to `rC` during it):

- **an application only the interleaved relation has**
  (`relApplyI`): the other thread's release during the code (`rC` at
  `-2`), then `apply_oversat`'s drop of `rC` after it (`-1`), then the
  scalar result applied to `box 3`; no sequential application of the
  same specs from the same view and bytes ends there (`rel_not_seq`:
  `relSpecI`'s sequential execution changes nothing, so the drop leaves
  `-2`);
- **the same application as one run of the caller's**
  (`relApplyI_run`, from `ApplyAuxI.nestRun`): its domain the
  sequential one (`rDom`, through `ApplyDomI.nil_iff`), its code's
  observation realized by the other thread's step (`relEnv`), ending at
  `rC` at `-1`;
- **the release at each boundary**: before `OverReturn` (`relObs₁`,
  the code sequential), its domain under a policy admitting it there
  (`rDom₁`), realized as the other thread's step in the caller's frame
  (`relEnvI₁`) and nested (`relApplyI₁_run`); before the dispatch
  (`relApplyID`, the dispatch reading `rC`'s header after it,
  `relD_not_pre`), its domain (`rDomD`), realization (`relEnvID`) and
  nested run (`relApplyID_run`); and before the code's entry
  (`relApplyIE`), its domain (`rDomE`, the code's contract at the
  entry after the release, `relLifts₁`, and the resumed drop freeing
  `rC`, `resume_rV₃`), realization (`relEnvIE`) and nested run
  (`relApplyIE_run`);
- **the release before the return, after `fix_args`** of the shared
  closure `fC` (`fApplyI`), with a continuation that holds only after
  that step (`fK`, `fC` at `-1`): its domain (`fDom`), realization at
  every end `fix_args`'s own steps leave (`fEnv`) and nested run
  (`fApplyI_run`);
- **the exclusive `apply_oversat` across the boundaries**: the retired
  block of `eC` (`OwnApply.lean`'s `ks`) is the call's pending token at
  every entry (`eEntry_retired`), survives every realization of any
  boundary's steps, where `OverReturn` can still free it
  (`eRetired_gap`, `eEnter_retired`), and another thread's free of it
  is no step of theirs (`eFree_not_other`); and concretely (`xGap`):
  from `xs`, of the discipline, `apply_oversat`'s own steps reach an
  entry with `eC` retired (`OverCall.nestRun`), another thread's
  release of a shared object there is a step of theirs, and the retired
  block is still freed after it.
-/

namespace LeanObjectModelTests.ApplyI

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLiftI.Release

private abbrev A : AddrProfile := .aarch64_va48

/-- The transcript: no other threads' step at a boundary, the other
thread's release during the code (`[.env rV₁ rrd₁]`), `OverReturn` from
`rC` at `-2` to `-1`, then the scalar round. -/
def relObs : ApplyObsI Unit :=
  .over ⟨[], (), (rV, rrd)⟩ ⟨0x1000, 1, []⟩ ⟨false, rHdr, 24, rrd⟩ [] ⟨[.env rV₁ rrd₁], none⟩ (box 0)
    (rV₁, rrd₁) ⟨[], (), (rV₃, rrd₃)⟩ (.scalar ⟨[], (), (rV₃, rrd₃)⟩ [])

/-- **`lean_apply_2(rC, box 0, box 3)` among other threads, the release
during the code**: `rC` ends at `-1`. -/
theorem relApplyI (E : RuntimeEnv A) :
    ApplyAuxI relSpecIs (ApplyPhaseB E) 3 0x40 [box 0, box 3] (rV, rrd) relObs
      (.ok (box 0, rV₃, rrd₃)) :=
  .over (by decide) rfl (by decide) ⟨(rV, rrd), rfl, rOverCall, rfl⟩
    ⟨relSpecI, by simp [relSpecIs], trivial, rfl, box_isScalar 0, .inr ⟨rfl, rrel⟩⟩
    ⟨(rV₃, rrd₃), rfl, rOverReturn⟩
    (.scalar (box_isScalar 0) ⟨(rV₃, rrd₃), rfl, by simp [DecEach, box_isScalar, ApplyGap.endAt]⟩)

/-- **No sequential application ends there**: `relSpecI`'s sequential
execution leaves the view and bytes as they were, so `apply_oversat`'s
drop of `rC` after it leaves `-2`, not `-1`. -/
theorem rel_not_seq (E : RuntimeEnv A) :
    ¬ ApplyAux relSpecIs E 3 0x40 [box 0, box 3] rV rrd (.ok (box 0, rV₃, rrd₃)) := by
  intro h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x40 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [rV_at] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide] at h
  obtain ⟨spec, hS, n, V₀, rd₀, hoc, -, hrest⟩ := h
  simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨rfl, rfl⟩ : V₀ = rV ∧ rd₀ = rrd := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
    exact ⟨hoc.1.trans (nil_view rV).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
  rcases hrest with ⟨⟨_, h⟩, -⟩ | ⟨g, V₂, rd₂, V₃, rd₃, ⟨obs, hobs⟩, hret, hrec⟩
  · exact h
  obtain ⟨-, hg, -, rfl, rfl⟩ := hobs
  simp only [List.length_nil, Nat.sub_zero, List.take_succ_cons, List.take_zero, List.nil_append,
    List.cons.injEq, and_true] at hg
  subst hg
  unfold OverReturn at hret
  simp only [Bool.false_eq_true, ↓reduceIte] at hret
  rw [iteF (show rHdr.rc ≠ 1 by decide)] at hret
  obtain ⟨o, ho, hdr⟩ := hret
  rw [rV_at] at ho
  cases ho
  simp only [rC, rHdr, show decRef (-3) = some (-2) by decide,
    show ¬ ((-2 : Int) = -3) by decide, ↓reduceIte] at hdr
  obtain ⟨o', -, rfl, -, -⟩ := hdr
  rw [iteT (box_isScalar 0)] at hrec
  obtain ⟨-, hdec⟩ := hrec
  simp only [List.length_nil, Nat.sub_zero, List.drop_succ_cons, List.drop_zero, DecEach,
    box_isScalar, ↓reduceIte] at hdec
  have := congrArg (fun V : AllocView => V.heap 0x40) hdec.1
  exact absurd this (by decide)

/-- With no other threads' step at the boundaries, the sequential
domain (`rDom`) is the interleaved one. -/
theorem rDomI (E : RuntimeEnv A) :
    ApplyDomI A [] rQ rQ rhf relSpecIs E (fun _ es => es = []) (fun _ _ => True) 3 rs 0x40
      [box 0, box 3] :=
  (ApplyDomI.nil_iff 3 rs 0x40 [box 0, box 3]).mpr (rDom E)

theorem argRefs_box0_zero (q : Nat) : argRefs [box 0] q = 0 := by
  rw [argRefs_box0]; simp [resultRefs, box_isScalar]

/-- **The transcript realized**: no step at the boundaries, and the
code's observation, the other thread's release, a step of theirs at
the code's entry (`relEnv`). -/
theorem relEnvI :
    ApplyEnvSteps A [] rQ rQ rhf (fun _ es => es = []) rs 0x40 [box 0, box 3] relObs := by
  refine ⟨rfl, rs, .nil _, fun _ u hOE hu => ⟨rfl, u, .nil _, fun _ => ?_⟩⟩
  have ha : ∀ q, argRefs [box 0] q ≤ u.mine q := fun q => by rw [argRefs_box0_zero]; omega
  obtain ⟨c, p, σ', hO, hV, hrd, -⟩ := relEnv hOE (hu.1.callee ha hu.2.2.2)
    ((RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hu.2.1)) hu.2.2.1
  exact ⟨σ', .env hO hV hrd (.nil _ _), fun _ => ⟨rfl, _, .nil _, fun _ u₃ _ =>
    ⟨rfl, u₃, .nil _, fun _ u _ => ⟨rfl, u, .nil _, trivial⟩⟩⟩⟩

/-- **The interleaved application as one run of the caller's**
(`ApplyAuxI.nestRun`): from `rs`, to `rC` at `-1`, the call holding what
it held less `rC`'s reference, idle. -/
theorem relApplyI_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧
      (∀ q, u.mine q + argRefs (0x40 :: [box 0, box 3]) q = rs.mine q + resultRefs (box 0) q) ∧
      u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, -⟩ :=
    ApplyAuxI.nestRun (fun _ h => h) (fun _ h h' => absurd h h') (relApplyI E) rs rfl rfl (rDomI E)
      relEnvI rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hm, hi⟩

/-! ## The same release at a boundary: after the code, before `OverReturn` -/

/-- The boundary policy: no other threads' step but the other thread's
release after the code (`.cleanup`), to `rC` at `-2`. -/
def B₁ : ApplyBoundaryPolicy := fun j es => es = [] ∨ (j = .cleanup ∧ es = [(rV₁, rrd₁)])

theorem gap_nil {j : ApplyBoundary} (hj : j ≠ .cleanup) {s u : RunState} {es : ApplyGap}
    (hB : B₁ j es) (hg : ApplyGapTrace A [] rQ rhf s es u) : u = s := by
  rcases hB with rfl | ⟨rfl, -⟩
  · cases hg; rfl
  · exact absurd rfl hj

/-- The transcript: the code's sequential execution (no event, `rC` at
`-3` when it returns), then the other thread's release (`[(rV₁, rrd₁)]`,
`rC` at `-2`) before `OverReturn`, which drops it to `-1`. -/
def relObs₁ : ApplyObsI Unit :=
  .over ⟨[], (), (rV, rrd)⟩ ⟨0x1000, 1, []⟩ ⟨false, rHdr, 24, rrd⟩ [] ⟨[], none⟩ (box 0)
    (rV, rrd) ⟨[(rV₁, rrd₁)], (), (rV₃, rrd₃)⟩ (.scalar ⟨[], (), (rV₃, rrd₃)⟩ [])

/-- **`lean_apply_2(rC, box 0, box 3)` among other threads, the release
after the code**: `OverReturn` runs at the view the other thread's step
leaves, so `rC` ends at `-1` (where no sequential application ends,
`rel_not_seq`). -/
theorem relApplyI₁ (E : RuntimeEnv A) :
    ApplyAuxI relSpecIs (ApplyPhaseB E) 3 0x40 [box 0, box 3] (rV, rrd) relObs₁
      (.ok (box 0, rV₃, rrd₃)) :=
  .over (by decide) rfl (by decide) ⟨(rV, rrd), rfl, rOverCall, rfl⟩
    ⟨relSpecI, by simp [relSpecIs], trivial, rfl, box_isScalar 0, .inl ⟨rfl, rfl, rfl⟩⟩
    ⟨(rV₃, rrd₃), rfl, rOverReturn⟩
    (.scalar (box_isScalar 0) ⟨(rV₃, rrd₃), rfl, by simp [DecEach, box_isScalar, ApplyGap.endAt]⟩)

/-- **Its domain**: `rDom`'s, each boundary's closure over the steps
`B₁` admits: at the code's end, both with no step and after the other
thread's release, the drop of `rC` exhausts nothing (`rC` at `-3` or
`-2`), and the rest's domain is the scalar round's. -/
theorem rDom₁ (E : RuntimeEnv A) :
    ApplyDomI A [] rQ rQ rhf relSpecIs E B₁ (fun _ _ => True) 3 rs 0x40 [box 0, box 3] := by
  simp only [ApplyDomI]
  intro es s hB hg
  obtain rfl := gap_nil (by decide) hB hg
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
  · intro _ w hw; rw [rRefs] at hw; cases hw
  · intro h; cases h
  · intro _ _ _; decide
  intro spec hS n V₀ rd₀ hoc s₁ hOE es e hB hg
  obtain rfl := gap_nil (by decide) hB hg
  simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨rfl, rfl⟩ : V₀ = rV ∧ rd₀ = rrd := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
    exact ⟨hoc.1.trans (nil_view rV).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
  have hV₁ : e.g.V = rV ∧ e.g.rd = rrd := by
    obtain ⟨-, _, _, _, _, _, rfl⟩ := hOE; exact ⟨rfl, rfl⟩
  rw [hV₁.1, hV₁.2]
  have hrest : ∀ σ₃ : RunState,
      ApplyDomI A [] rQ rQ rhf relSpecIs E B₁ (fun _ _ => True) 2 σ₃ (box 0)
        ([box 0, box 3].drop (1 - ([] : List Nat).length)) := fun σ₃ => by
    simp only [ApplyDomI]
    intro es s hB hg
    obtain rfl := gap_nil (by decide) hB hg
    rw [iteT (box_isScalar 0)]
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => trivial⟩
    show DecEachDom A rQ rhf _ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial
  refine relLifts E hOE fun τ _ hne => ?_
  intro es x hB hg
  rcases hB with rfl | ⟨-, rfl⟩
  · cases hg
    exact ⟨fun _ _ => ⟨fun c hc => absurd hc (hne c), fun b _ _ hb => absurd hb (hne b)⟩,
      fun _ _ _ σ₃ _ => hrest σ₃⟩
  · cases hg with
    | cons _ hV _ hn =>
      cases hn
      have hne' : ∀ c, ¬ DropExhausts x.g.V.heap 0x40 c := fun c =>
        no_exhaust (by rw [hV]; exact rV₁_at) (by decide) c
      exact ⟨fun _ _ => ⟨fun c hc => absurd hc (hne' c), fun b _ _ hb => absurd hb (hne' b)⟩,
        fun _ _ _ σ₃ _ => hrest σ₃⟩

/-- **The transcript realized**: the code's empty observation, and the
other thread's release after it a step of theirs in the caller's frame
(`OtherStep.releaseLive`: the call, its caller's frame and the other
thread each hold one of `rC`'s three references). -/
theorem relEnvI₁ : ApplyEnvSteps A [] rQ rQ rhf B₁ rs 0x40 [box 0, box 3] relObs₁ := by
  refine ⟨.inl rfl, rs, .nil _, fun _ u hOE _ => ⟨.inl rfl, u, .nil _, fun _ => ⟨_, .nil _ _, ?_⟩⟩⟩
  have ha : ∀ q, argRefs [box 0] q ≤ u.mine q := fun q => by rw [argRefs_box0_zero]; omega
  have hX : ∀ ys, ys = [box 0] → u.resume (argRefs ys) (u.callee (argRefs ys)) = u := by
    rintro _ rfl; exact RunState.resume_callee ha
  rw [hX _ (by rfl)]
  intro hw
  obtain ⟨-, K, raw', mt, hK, hraw, rfl⟩ := hOE
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, rfl⟩ := hK
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  obtain ⟨-, rfl, rfl⟩ := hraw.resolve_right fun ⟨_, h, _⟩ => absurd h (by decide)
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hw.1 hw.2.1 hw.2.2.1 (a := 0x40)
    (o := rC) (rc' := -2) (by decide) (GState.not_reserved_nil rfl _) rfl (by decide) (by decide)
    (.inl (by decide)) rrel
  exact ⟨.inr ⟨rfl, rfl⟩, _, .cons hst rfl rfl (.nil _),
    fun _ u₃ _ => ⟨.inl rfl, u₃, .nil _, fun _ u' _ => ⟨.inl rfl, u', .nil _, trivial⟩⟩⟩

/-- **The release at the boundary, as one run of the caller's**
(`ApplyAuxI.nestRun`): from `rs`, to `rC` at `-1`. -/
theorem relApplyI₁_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧
      (∀ q, u.mine q + argRefs (0x40 :: [box 0, box 3]) q = rs.mine q + resultRefs (box 0) q) ∧
      u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, -⟩ :=
    ApplyAuxI.nestRun (fun _ h => h) (fun _ h h' => absurd h h') (relApplyI₁ E) rs rfl rfl (rDom₁ E)
      relEnvI₁ rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hm, hi⟩

/-! ## The release at the return boundary, after `fix_args`

`fC`, a shared closure of arity 2 at `-3` (the call, its caller's frame
and another thread each holding a reference), applied to `box 0`:
`fix_args` builds the closure `fP` at `0x100` and releases `fC` (to
`-2`); then, before the application returns, the other thread releases
its reference (`-1`). The continuation holds only after that step. -/

def fC : Obj := (rHdr, .closure 0x1000 2 [])

def fl : List (Nat × Obj) := [(0x40, fC)]

def fV : AllocView := ⟨.ofList fl, [], [(0x40, 24)]⟩

def frd : ByteReader := readerOf fl

def fs : RunState := ⟨⟨fV, frd, rheld, [], [], [], [], [], [], []⟩, rmine, fun _ => False, fun _ => False, none⟩

theorem fwf : fV.WF A frd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ fV.blocks, ((LeanHeap.ofList fl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ fl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList fl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [fV] at hq

theorem fdisc_of {mine hf : Nat} (h : mine + hf ≤ 3) (hf1 : 0 < hf) :
    Discipline rQ (heldOf [(0x40, hf)])
      ⟨⟨fV, frd, rheld, [], [], [], [], [], [], []⟩, heldOf [(0x40, mine)], fun _ => False, fun _ => False, none⟩ where
  inv := show GlobalInv fV rheld [] [] from
    ⟨globalCount_of_check (l := fl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    by_cases e : q = 0x40
    · subst e; simp [heldOf, List.lookup, rheld]; omega
    · simp only [heldOf_one _ e, rheld]; simp
  committed := RunState.committed_of_nil rfl fun q => by
    by_cases e : q = 0x40
    · subst e; simp [heldOf, List.lookup, rheld]; omega
    · simp only [heldOf_one _ e, rheld]; simp
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList fl
  threadLocal := RunState.threadLocal_of_allShared fl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha; exact .root (by simp [heldOf, List.lookup]; omega)
  owned a o ha ho h := by
    subst ha; rw [show fV.heap 0x40 = some fC from rfl] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp)
  pendingEdge := .of_nil (by simp) fun _ _ => by simp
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

theorem fdisc : Discipline rQ rhf fs := fdisc_of (mine := 1) (hf := 1) (by decide) (by decide)

theorem flaid : fs.Laid A rhf := fwf.laid.laidOff

theorem ftoks : fs.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [fs, fV] at hb

theorem fRefs : (ObjBody.closure 0x1000 2 []).refs = [] := by decide

/-- The closure `fix_args` builds. -/
def fP : Obj := fixArgsObj 0x1000 2 ([] ++ [box 0])

def fV₀ : AllocView := fV.addObj 0x100 fP

def frd₀ : ByteReader := writeBytes frd 0x100 fP.encode

/-- After `fix_args`'s release of `fC` (`-2`), and after the other
thread's (`-1`). -/
def fV₁ : AllocView := { fV₀ with heap := fV₀.heap.setRc 0x40 (-2) }

def frd₁ : ByteReader := writeBytes frd₀ 0x40 (rcBytes (-2))

def fV₂ : AllocView := { fV₁ with heap := fV₁.heap.setRc 0x40 (-1) }

def frd₂ : ByteReader := writeBytes frd₁ 0x40 (rcBytes (-1))

def fC₁ : Obj := (⟨-2, 0, 0, Layout.tagClosure⟩, .closure 0x1000 2 [])

def fC₂ : Obj := (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 2 [])

theorem fV₀_at : fV₀.heap 0x40 = some fC := by decide

theorem fV₁_at : fV₁.heap 0x40 = some fC₁ := by decide

theorem fV₂_at : fV₂.heap 0x40 = some fC₂ := by decide

theorem fFix (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) :
    FixArgs E 0x40 [box 0] fV frd (.ok (0x100, fV₁, frd₁)) := by
  have ho : fV.heap 0x40 = some (rHdr, .closure 0x1000 2 []) := rfl
  have he : fP.extent = 32 := by decide
  have hlen : fP.encode.length ≤ 32 := he ▸ Obj.encode_length_le (by decide)
  refine ⟨rHdr, 0x1000, 2, [], ho, ?_, frd₀, ?_, ?_, ?_⟩
  · show fV.FreshBlock E fP.extent 0x100
    rw [he]
    refine ⟨by decide, hE, by decide, ?_, by simp [fV], ?_⟩
    · intro a o h
      by_cases ha : a = 0x40
      · subst ha; rw [ho] at h; cases h; decide
      · simp only [fV, fl, LeanHeap.ofList, List.lookup] at h
        split at h
        · simp_all
        · cases h
    · intro b hb; simp only [fV, List.mem_singleton] at hb; subst hb; decide
  · show WritesOnly frd frd₀ 0x100 fP.extent
    rw [he]; exact fun x hx => writeBytes_writesOnly frd 0x100 fP.encode x (by omega)
  · show ObjAt A frd₀ 0x100 fP
    exact ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt _ _ _)
  · show ReleaseClosure 0x40 fV₀ frd₀ fV₁ frd₁
    refine ⟨rHdr, 0x1000, 2, [], fV₀_at, ?_⟩
    rw [iteF (show rHdr.rc ≠ 1 by decide), fRefs]
    refine ⟨fV₀, frd₀, ⟨nil_view fV₀, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩, _, fV₀_at, ?_⟩
    simp only [fC, rHdr, show decRef (-3) = some (-2) by decide]
    simp only [show ¬ ((-2 : Int) = -3) by decide, ↓reduceIte]
    exact ⟨_, fV₀_at, rfl, fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes (-2)) x
      (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem frel : DecRefLive 0x40 fV₁ frd₁ (.ok (fV₂, frd₂)) :=
  ⟨fC₁, -1, fV₁_at, by decide, fC₁, fV₁_at, rfl,
    fun x hx => writeBytes_writesOnly frd₁ 0x40 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

/-- The transcript: `fix_args` at once, then the other thread's release
before the return. -/
def fObs : ApplyObsI Unit := .under ⟨[], (), (fV₁, frd₁)⟩ 0x100 [(fV₂, frd₂)]

/-- **`lean_apply_1(fC, box 0)` among other threads, the release before
the return**: the application returns `fP` at the view the other
thread's step leaves, `fC` at `-1`. -/
theorem fApplyI (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) :
    ApplyI relSpecIs (ApplyPhaseB E) 0x40 [box 0] (fV, frd) fObs (.ok (0x100, fV₂, frd₂)) :=
  ⟨by simp, .under (d := ⟨0x1000, 2, []⟩) (by decide) rfl (by decide) ⟨(fV₁, frd₁), rfl, fFix E hE⟩⟩

/-- The boundary policy: no step but the other thread's release before
the return. -/
def B₂ : ApplyBoundaryPolicy := fun j es => (j ≠ .finish ∧ es = []) ∨ (j = .finish ∧ es = [(fV₂, frd₂)])

/-- The continuation: `fC` at `-1`, which holds only after the other
thread's release. -/
def fK : Nat → RunState → Prop := fun _ u => u.g.V.heap 0x40 = some fC₂

/-- **Its domain**: a packable result, the release's domain, and the
continuation after every admitted step before the return (the one
release, to `fC` at `-1`). -/
theorem fDom (E : RuntimeEnv A) :
    ApplyDomI A [] rQ rQ rhf relSpecIs E B₂ fK 2 fs 0x40 [box 0] := by
  simp only [ApplyDomI]
  intro es s hB hg
  obtain rfl : s = fs := by
    rcases hB with ⟨-, rfl⟩ | ⟨h, -⟩
    · cases hg; rfl
    · cases h
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show fs.g.V.heap 0x40 = some fC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 2 [box 0].length = .under by decide]
  refine ⟨fun r V' rd' h => ?_, ?_, fun _ _ _ _ _ _ es x hB hg => ?_⟩
  · obtain ⟨_, _, _, _, -, ⟨hn, hfr, -⟩, -⟩ := h
    exact AddrProfile.packable_of_le (by decide) hn (E.fresh_ok _ _ hfr)
  · refine ⟨fun h => absurd h (by decide), fun _ => ⟨?_, fun _ => by decide, fun _ => show (0x40, fC.extent) ∈ fV.blocks by decide⟩⟩
    intro w hw; rw [fRefs] at hw; cases hw
  · rcases hB with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl h
    cases hg with
    | cons _ hV _ hn =>
      cases hn
      show _ = _
      rw [hV]; exact fV₂_at

/-- **The transcript realized**: at every end `fix_args`'s own steps
leave (`ApplyEnd`), the other thread's release is a step of theirs in
the caller's frame (`OtherStep.releaseLive`: the call no longer holds
`fC`, its caller's frame and the other thread one reference each). -/
theorem fEnv : ApplyEnvSteps A [] rQ rQ rhf B₂ fs 0x40 [box 0] fObs := by
  refine ⟨.inl ⟨by decide, rfl⟩, fs, .nil _, fun _ u hu => ?_⟩
  obtain ⟨hd, hl, ht, hi, hV, hrd, hm, -, hh, ⟨K, hK, hL⟩, -, -, -, -, hmk, hpd, -⟩ := hu
  have hm0 : u.mine 0x40 = 0 := by
    have := hm 0x40; rw [argRefs_cons_obj (by decide)] at this
    simp [fs, rmine, heldOf, List.lookup, single, resultRefs, argRefs_box0_zero] at this; omega
  have hh2 : u.g.held 0x40 = 2 := by
    have := hh 0x40; rw [argRefs_cons_obj (by decide)] at this
    simp [fs, rheld, heldOf, List.lookup, single, resultRefs, argRefs_box0_zero] at this; omega
  have hK0 : u.g.L.count (.incPending 0x40) = 0 := by
    rw [hL]
    obtain ⟨o, ho, -, hK⟩ := hK
    rw [show fs.g.V.heap 0x40 = some fC from rfl] at ho
    cases ho
    obtain ⟨L₂, rfl, hD⟩ := hK (by decide)
    rcases hD with ⟨o, o', -, -, rfl⟩ | ⟨F, -, hs, -⟩
    · split <;> simp [fs]
    · simp only [fs, List.nil_append, List.count_eq_zero]
      intro hx
      obtain ⟨c, hc⟩ := hs _ hx
      cases hc
  have hmk' : u.g.marks = [] := hmk
  have hpd' : u.g.pend = [] := hpd
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hd hl ht (a := 0x40) (o := fC₁) (rc' := -1)
    (by
      rw [hm0, hh2, GState.markHeld_nil hmk', GState.pendHeld_nil hpd', hK0]; decide)
    (GState.not_reserved_nil hmk' _) (by rw [hV]; exact fV₁_at) (by decide) (by decide)
    (.inl (by rw [hm0]; decide)) (by rw [hV, hrd]; exact frel)
  exact ⟨.inr ⟨rfl, rfl⟩, _, .cons hst rfl rfl (.nil _), trivial⟩

/-- **The application as one run of the caller's**
(`ApplyAuxI.nestRun`): from `fs`, the result `fP` returned with `fC`
at `-1`, the continuation holding there. -/
theorem fApplyI_run (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, fs.mine q - argRefs (0x40 :: [box 0]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p fs u ∧
      u.g.V = fV₂ ∧ u.g.rd = frd₂ ∧ u.g.CallIdle ∧ u.g.V.heap 0x40 = some fC₂ := by
  obtain ⟨c, p, u, hr, hV, hrd, -, -, hi, hK⟩ :=
    ApplyAuxI.nestRun (fun _ h => h) (fun _ h h' => absurd h h') (fApplyI E hE).2 fs rfl rfl (fDom E)
      fEnv fdisc flaid ftoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), argRefs_box0_zero]
        simp only [fs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hi, hK⟩

/-! ## The release at the dispatch and entry boundaries

The same release before the dispatch, and before the code's entry, the
code's execution sequential: the dispatch reads `rC` at the view the
steps before it leave (its header at `-2`), and the code runs at the
view the steps before its entry leave. -/

def rHdr₁ : ObjHdr := ⟨-2, 0, 0, Layout.tagClosure⟩

theorem rOverCall₁ : OverCall false 0x40 rHdr₁ 0x1000 1 [] 24 rV₁ rrd₁ rV₁ rrd₁ := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show rHdr₁.rc ≠ 1 by decide), rRefs]
  exact ⟨nil_view rV₁, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩

theorem rOverReturn₁ : OverReturn false 0x40 rHdr₁ 24 rrd₁ rV₁ rrd₁ rV₃ rrd₃ := by
  unfold OverReturn
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show rHdr₁.rc ≠ 1 by decide)]
  exact rdrop

/-- The release before the dispatch. -/
def relObsD : ApplyObsI Unit :=
  .over ⟨[(rV₁, rrd₁)], (), (rV₁, rrd₁)⟩ ⟨0x1000, 1, []⟩ ⟨false, rHdr₁, 24, rrd₁⟩ [] ⟨[], none⟩ (box 0)
    (rV₁, rrd₁) ⟨[], (), (rV₃, rrd₃)⟩ (.scalar ⟨[], (), (rV₃, rrd₃)⟩ [])

theorem relApplyID (E : RuntimeEnv A) :
    ApplyI relSpecIs (ApplyPhaseB E) 0x40 [box 0, box 3] (rV, rrd) relObsD (.ok (box 0, rV₃, rrd₃)) :=
  ⟨by simp, .over (by decide) rV₁_at (by decide) ⟨(rV₁, rrd₁), rfl, rOverCall₁, rfl⟩
    ⟨relSpecI, by simp [relSpecIs], trivial, rfl, box_isScalar 0, .inl ⟨rfl, rfl, rfl⟩⟩
    ⟨(rV₃, rrd₃), rfl, rOverReturn₁⟩
    (.scalar (box_isScalar 0) ⟨(rV₃, rrd₃), rfl, by simp [DecEach, box_isScalar, ApplyGap.endAt]⟩)⟩

/-- **The dispatch reads the view after the steps before it**: with the
release before the dispatch, no transcript records `rC`'s header at
dispatch as it was before the release (`-3`). -/
theorem relD_not_pre (E : RuntimeEnv A) (b c : ApplyBlock Unit) (d : ApplyTarget) (n : Nat)
    (rd₀ : ByteReader) (enter : ApplyGap) (io : ICallObs) (g : Nat) (v : ApplySnap)
    (rest : ApplyObsI Unit) (out : Outcome (Nat × AllocView × ByteReader)) (hb : b.before = [(rV₁, rrd₁)]) :
    ¬ ApplyAuxI relSpecIs (ApplyPhaseB E) 3 0x40 [box 0, box 3] (rV, rrd)
      (.over b d ⟨false, rHdr, n, rd₀⟩ enter io g v c rest) out := by
  intro h
  cases h with
  | over _ ho =>
    rw [hb] at ho
    simp only [ApplyGap.endAt] at ho
    rw [rV₁_at] at ho
    cases ho

/-- The release before the code's entry: the code runs, and returns, at
`rC` at `-2`. -/
def relObsE : ApplyObsI Unit :=
  .over ⟨[], (), (rV, rrd)⟩ ⟨0x1000, 1, []⟩ ⟨false, rHdr, 24, rrd⟩ [(rV₁, rrd₁)] ⟨[], none⟩ (box 0)
    (rV₁, rrd₁) ⟨[], (), (rV₃, rrd₃)⟩ (.scalar ⟨[], (), (rV₃, rrd₃)⟩ [])

theorem relApplyIE (E : RuntimeEnv A) :
    ApplyI relSpecIs (ApplyPhaseB E) 0x40 [box 0, box 3] (rV, rrd) relObsE (.ok (box 0, rV₃, rrd₃)) :=
  ⟨by simp, .over (by decide) rfl (by decide) ⟨(rV, rrd), rfl, rOverCall, rfl⟩
    ⟨relSpecI, by simp [relSpecIs], trivial, rfl, box_isScalar 0, .inl ⟨rfl, rfl, rfl⟩⟩
    ⟨(rV₃, rrd₃), rfl, rOverReturn⟩
    (.scalar (box_isScalar 0) ⟨(rV₃, rrd₃), rfl, by simp [DecEach, box_isScalar, ApplyGap.endAt]⟩)⟩

/-- The boundary policies: the release before the dispatch alone, and
before the code's entry alone. -/
def B_D : ApplyBoundaryPolicy := fun j es => es = [] ∨ (j = .dispatch ∧ es = [(rV₁, rrd₁)])

def B_E : ApplyBoundaryPolicy := fun j es => es = [] ∨ (j = .enter ∧ es = [(rV₁, rrd₁)])

/-- **The release before the dispatch, realized**: a step of the other
thread's from `rs` (`OtherStep.releaseLive`), then no step at the other
boundaries. -/
theorem relEnvID : ApplyEnvSteps A [] rQ rQ rhf B_D rs 0x40 [box 0, box 3] relObsD := by
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) rdisc rlaid rtoks (a := 0x40)
    (o := rC) (rc' := -2) (by decide) (GState.not_reserved_nil rfl _) rfl (by decide) (by decide)
    (.inl (by decide)) rrel
  exact ⟨.inr ⟨rfl, rfl⟩, _, .cons hst rfl rfl (.nil _), fun _ u _ _ =>
    ⟨.inl rfl, u, .nil _, fun _ => ⟨_, .nil _ _, fun _ => ⟨.inl rfl, _, .nil _, fun _ u₃ _ =>
      ⟨.inl rfl, u₃, .nil _, fun _ u' _ => ⟨.inl rfl, u', .nil _, trivial⟩⟩⟩⟩⟩⟩

/-- **The release before the code's entry, realized**: at every entry
`apply_oversat` builds from `rs`, a step of the other thread's in the
caller's frame (`OtherStep.releaseLive`). -/
theorem relEnvIE : ApplyEnvSteps A [] rQ rQ rhf B_E rs 0x40 [box 0, box 3] relObsE := by
  refine ⟨.inl rfl, rs, .nil _, fun _ u hOE hu => ?_⟩
  obtain ⟨-, K, raw', mt, hK, hraw, rfl⟩ := hOE
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, rfl⟩ := hK
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  obtain ⟨-, rfl, rfl⟩ := hraw.resolve_right fun ⟨_, h, _⟩ => absurd h (by decide)
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hu.1 hu.2.1 hu.2.2.1 (a := 0x40)
    (o := rC) (rc' := -2) (by decide) (GState.not_reserved_nil rfl _) rfl (by decide) (by decide)
    (.inl (by decide)) rrel
  exact ⟨.inr ⟨rfl, rfl⟩, _, .cons hst rfl rfl (.nil _), fun _ => ⟨_, .nil _ _, fun _ =>
    ⟨.inl rfl, _, .nil _, fun _ u₃ _ =>
      ⟨.inl rfl, u₃, .nil _, fun _ u' _ => ⟨.inl rfl, u', .nil _, trivial⟩⟩⟩⟩⟩

def rC₃ : Obj := (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

theorem rV₃_at : rV₃.heap 0x40 = some rC₃ := by decide

/-- At `rC` at `-1`, the resumed drop of `rC` frees it alone, an
allocator-backed closure: its domain holds (`ResumeDropOK`). -/
theorem resume_rV₃ {Q : Nat → Prop} {g : GState} (hg : g.V = rV₃) : ResumeDropOK Q g 0x40 := by
  have ho : g.V.heap 0x40 = some rC₃ := by rw [hg]; exact rV₃_at
  refine ⟨fun c hc oc hoc => ?_, fun b ob hb hbe _ =>
    absurd (DropExhausts.eq_of_refs_nil ho rfl hbe) hb⟩
  obtain rfl := DropExhausts.eq_of_refs_nil ho rfl hc
  rw [ho] at hoc
  cases hoc
  refine ⟨?_, fun h => absurd rfl h⟩
  rw [hg]
  exact (show (0x40, rC₃.extent) ∈ rV₃.blocks by decide)

/-- **`relSpecI`'s contract among other threads at every entry at `rC`
at `-2`** (after the other thread's release before the entry): its
sequential execution ends at the entry; its other one, a further
release to `rC` at `-1`, is asked after every other threads' step
reaching that view (there need be none: the other thread has released
its reference). -/
theorem relLifts₁ (E : RuntimeEnv A) {Ψ' : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat}
    {κ : RunState} {P : Nat → RunState → Prop}
    (hP : ∀ τ : RunState, τ.g.CallIdle → (τ.g.V = rV₁ ∨ τ.g.V = rV₃) → P (box 0) τ) :
    ILiftsAt A Ψ' Q₀ Q hf E κ relSpecI [box 0] rV₁ rrd₁ P := by
  intro _ _ _ hidle hV _ _ _ _
  refine ⟨relLegalI E rV₁ rrd₁, fun io g V₂ rd₂ hex => ?_⟩
  obtain ⟨hg, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, hrel⟩⟩ := hex
  all_goals simp only [List.cons.injEq, and_true] at hg
  all_goals subst hg
  · exact ⟨hidle, hP _ hidle (.inl hV)⟩
  · obtain ⟨o₂, rc₂, ho₂, hdec₂, o₃, ho₃, hV₂, -, -⟩ := hrel
    rw [rV₁_at] at ho₂ ho₃
    cases ho₂; cases ho₃
    rw [show decRef rC₁.1.rc = some (-1) by decide] at hdec₂
    cases hdec₂
    subst hV₂
    intro c p σ' hO hV' _ _ _ _
    have hidle' : σ'.g.CallIdle := GState.callIdle_of_filter (by
      rw [hO.callMarks]
      exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hidle r hr])
    exact ⟨hidle', hP _ hidle' (.inr hV')⟩

/-- **Its domain under `B_E`**: `rDom`'s, the code's contract at the
entry both with no step before it (`relLifts`) and after the other
thread's release (`relLifts₁`), and the resumed drop's at each lifted
end (`rC` at `-3`, `-2` or `-1`, the last freeing it). -/
theorem rDomE (E : RuntimeEnv A) :
    ApplyDomI A [] rQ rQ rhf relSpecIs E B_E (fun _ _ => True) 3 rs 0x40 [box 0, box 3] := by
  have gapE : ∀ {j : ApplyBoundary}, j ≠ .enter → ∀ {s u : RunState} {es : ApplyGap},
      B_E j es → ApplyGapTrace A [] rQ rhf s es u → u = s := by
    intro j hj s u es hB hg
    rcases hB with rfl | ⟨rfl, -⟩
    · cases hg; rfl
    · exact absurd rfl hj
  simp only [ApplyDomI]
  intro es s hB hg
  obtain rfl := gapE (by decide) hB hg
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
  · intro _ w hw; rw [rRefs] at hw; cases hw
  · intro h; cases h
  · intro _ _ _; decide
  intro spec hS n V₀ rd₀ hoc s₁ hOE es e hB hg
  simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨rfl, rfl⟩ : V₀ = rV ∧ rd₀ = rrd := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
    exact ⟨hoc.1.trans (nil_view rV).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
  have hrest : ∀ σ₃ : RunState,
      ApplyDomI A [] rQ rQ rhf relSpecIs E B_E (fun _ _ => True) 2 σ₃ (box 0)
        ([box 0, box 3].drop (1 - ([] : List Nat).length)) := fun σ₃ => by
    simp only [ApplyDomI]
    intro es s hB hg
    obtain rfl := gapE (by decide) hB hg
    rw [iteT (box_isScalar 0)]
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => trivial⟩
    show DecEachDom A rQ rhf _ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial
  have hno : ∀ g : GState, (∀ c, ¬ DropExhausts g.V.heap 0x40 c) → ResumeDropOK rQ g 0x40 :=
    fun _ hne => ⟨fun c hc => absurd hc (hne c), fun b _ _ hb => absurd hb (hne b)⟩
  rcases hB with rfl | ⟨-, rfl⟩
  · cases hg
    have hV₁ : s₁.g.V = rV ∧ s₁.g.rd = rrd := by
      obtain ⟨-, _, _, _, _, _, rfl⟩ := hOE; exact ⟨rfl, rfl⟩
    rw [hV₁.1, hV₁.2]
    refine relLifts E hOE fun τ _ hne => ?_
    intro es x hB hg
    obtain rfl := gapE (by decide) hB hg
    exact ⟨fun _ _ => hno _ hne, fun _ _ _ σ₃ _ => hrest σ₃⟩
  · cases hg with
    | cons _ hV hrd hn =>
      cases hn
      rw [hV, hrd]
      refine relLifts₁ E fun τ _ hτ => ?_
      intro es x hB hg
      obtain rfl := gapE (by decide) hB hg
      refine ⟨fun _ _ => ?_, fun _ _ _ σ₃ _ => hrest σ₃⟩
      rcases hτ with h | h
      · exact hno _ fun c => no_exhaust (by simp only [RunState.resume]; rw [h]; exact rV₁_at) (by decide) c
      · exact resume_rV₃ h

/-- **The release before the code's entry as one run of the caller's**
(`ApplyAuxI.nestRun`): from `rs`, to `rC` at `-1`. -/
theorem relApplyIE_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧ u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, -, -, hi, -⟩ :=
    ApplyAuxI.nestRun (fun _ h => h) (fun _ h h' => absurd h h') (relApplyIE E).2 rs rfl rfl (rDomE E)
      relEnvIE rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hi⟩

/-- **Its domain under `B_D`**: at every state the release before the
dispatch reaches, `rC` at `-2`, the over arm's (`apply_oversat`'s
increments of nothing), the code's contract at every entry it builds
(`relLifts₁`), and the resumed drop's at each lifted end (`-2` or `-1`,
the last freeing `rC`). -/
theorem rDomD (E : RuntimeEnv A) :
    ApplyDomI A [] rQ rQ rhf relSpecIs E B_D (fun _ _ => True) 3 rs 0x40 [box 0, box 3] := by
  have gapD : ∀ {j : ApplyBoundary}, j ≠ .dispatch → ∀ {s u : RunState} {es : ApplyGap},
      B_D j es → ApplyGapTrace A [] rQ rhf s es u → u = s := by
    intro j hj s u es hB hg
    rcases hB with rfl | ⟨rfl, -⟩
    · cases hg; rfl
    · exact absurd rfl hj
  have hrest : ∀ σ₃ : RunState,
      ApplyDomI A [] rQ rQ rhf relSpecIs E B_D (fun _ _ => True) 2 σ₃ (box 0)
        ([box 0, box 3].drop (1 - ([] : List Nat).length)) := fun σ₃ => by
    simp only [ApplyDomI]
    intro _ _ _ _
    rw [iteT (box_isScalar 0)]
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => trivial⟩
    show DecEachDom A rQ rhf _ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial
  have hno : ∀ g : GState, (∀ c, ¬ DropExhausts g.V.heap 0x40 c) → ResumeDropOK rQ g 0x40 :=
    fun _ hne => ⟨fun c hc => absurd hc (hne c), fun b _ _ hb => absurd hb (hne b)⟩
  simp only [ApplyDomI]
  intro es s hB hg
  rcases hB with rfl | ⟨-, rfl⟩
  · cases hg
    rw [iteF (show ¬ IsScalar 0x40 by decide)]
    intro hdr fn ar fixed ho
    rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho
    cases ho
    simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
    · intro _ w hw; rw [rRefs] at hw; cases hw
    · intro h; cases h
    · intro _ _ _; decide
    intro spec hS n V₀ rd₀ hoc s₁ hOE es e hB hg
    obtain rfl := gapD (by decide) hB hg
    simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    obtain ⟨rfl, rfl⟩ : V₀ = rV ∧ rd₀ = rrd := by
      unfold OverCall at hoc
      simp only [Bool.false_eq_true, ↓reduceIte] at hoc
      rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
      exact ⟨hoc.1.trans (nil_view rV).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
    have hV₁ : e.g.V = rV ∧ e.g.rd = rrd := by
      obtain ⟨-, _, _, _, _, _, rfl⟩ := hOE; exact ⟨rfl, rfl⟩
    rw [hV₁.1, hV₁.2]
    refine relLifts E hOE fun τ _ hne => ?_
    intro es x hB hg
    obtain rfl := gapD (by decide) hB hg
    exact ⟨fun _ _ => hno _ hne, fun _ _ _ σ₃ _ => hrest σ₃⟩
  · cases hg with
    | cons _ hV hrd hn =>
      cases hn
      rw [iteF (show ¬ IsScalar 0x40 by decide)]
      intro hdr fn ar fixed ho
      rw [hV, rV₁_at] at ho
      cases ho
      simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      · intro _ w hw; rw [rRefs] at hw; cases hw
      · intro h; cases h
      · intro _ _ _; decide
      intro spec hS n V₀ rd₀ hoc s₁ hOE es e hB hg
      obtain rfl := gapD (by decide) hB hg
      simp only [relSpecIs, ↓reduceIte, Option.some.injEq] at hS
      subst hS
      rw [hV, hrd] at hoc
      obtain ⟨rfl, rfl⟩ : V₀ = rV₁ ∧ rd₀ = rrd₁ := by
        unfold OverCall at hoc
        simp only [Bool.false_eq_true, ↓reduceIte] at hoc
        rw [iteF (show (-2 : Int) ≠ 1 by decide), rRefs] at hoc
        exact ⟨hoc.1.trans (nil_view rV₁).symm, funext fun x => hoc.2.1 x fun _ _ _ h => absurd rfl h⟩
      have hV₁ : e.g.V = rV₁ ∧ e.g.rd = rrd₁ := by
        obtain ⟨-, _, _, _, _, _, rfl⟩ := hOE; exact ⟨rfl, rfl⟩
      rw [hV₁.1, hV₁.2]
      refine relLifts₁ E fun τ _ hτ => ?_
      intro es x hB hg
      obtain rfl := gapD (by decide) hB hg
      refine ⟨fun _ _ => ?_, fun _ _ _ σ₃ _ => hrest σ₃⟩
      rcases hτ with h | h
      · exact hno _ fun c => no_exhaust (by simp only [RunState.resume]; rw [h]; exact rV₁_at) (by decide) c
      · exact resume_rV₃ h

/-- **The release before the dispatch as one run of the caller's**
(`ApplyAuxI.nestRun`): from `rs`, to `rC` at `-1`. -/
theorem relApplyID_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧ u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, -, -, hi, -⟩ :=
    ApplyAuxI.nestRun (fun _ h => h) (fun _ h h' => absurd h h') (relApplyID E).2 rs rfl rfl (rDomD E)
      relEnvID rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hi⟩

/-! ## The exclusive `apply_oversat` across the boundaries

`lean_apply_2(eC, gC, box 3)` from `ks` (`OwnApply.lean`):
`apply_oversat` of the exclusive `eC` retires its block, the call's
token, which `OverReturn` frees after the code. Every other threads'
step keeps a token of the call's, as a pending block with its bytes
(`OtherStep.tokens`), so the retired block survives every boundary's
steps (`ApplyGapTrace.tokKept`), and a step freeing it is no step of
theirs. -/

/-- **At every entry `apply_oversat` of `eC` builds from `ks`**, the
retired block is the call's token, pending, with the bytes it was
retired with. -/
theorem eEntry_retired {s₁ : RunState} (h : OverEntry ks false 0x40 OwnNest.eHdr [] 24 (kV.retire 0x40 24) krd s₁) :
    s₁.mineTok (0x40, 24) ∧ (0x40, 24) ∈ s₁.g.V.pending ∧ ∀ i, i < 24 → s₁.g.rd (0x40 + i) = krd (0x40 + i) := by
  obtain ⟨-, K, raw', mt, -, hraw, rfl⟩ := h
  rcases hraw with ⟨hn, -⟩ | ⟨-, -, rfl, rfl⟩
  · exact absurd ⟨rfl, show OwnNest.eHdr.rc = 1 from rfl⟩ hn
  · exact ⟨⟨.inr (by simp [ks]), by simp⟩, by simp [AllocView.retire], fun _ _ => rfl⟩

/-- **The retired block survives every boundary**: from a state at which
the call holds it, pending with the retired bytes, after every
realization of any boundary's steps it is still pending with those
bytes, so `OverReturn`'s free of it (`FreeRetired`) runs there. -/
theorem eRetired_gap {Q : Nat → Prop} {hf : Nat → Nat} {w x : RunState} {es : ApplyGap} {rd₀ : ByteReader}
    (hw : w.mineTok (0x40, 24)) (hp : (0x40, 24) ∈ w.g.V.pending)
    (hb : ∀ i, i < 24 → w.g.rd (0x40 + i) = rd₀ (0x40 + i)) (hg : ApplyGapTrace A [] Q hf w es x) :
    ∃ V' rd', FreeRetired 0x40 24 rd₀ x.g.V x.g.rd V' rd' := by
  obtain ⟨-, h2, h3⟩ := hg.tokKept (.inl hw)
  refine ⟨_, x.g.rd, List.count_pos_iff.mp (h2 ▸ List.count_pos_iff.mpr hp),
    fun i hi => (h3 (0x40 + i) (by simp) (by simp; omega)).trans (hb i hi), rfl, fun _ _ => rfl⟩

/-- So at every entry `apply_oversat` of `eC` builds from `ks`, after
every realization of the steps before the code's entry, the retired
block can still be freed. -/
theorem eEnter_retired {Q : Nat → Prop} {hf : Nat → Nat} {s₁ x : RunState} {es : ApplyGap}
    (h : OverEntry ks false 0x40 OwnNest.eHdr [] 24 (kV.retire 0x40 24) krd s₁)
    (hg : ApplyGapTrace A [] Q hf s₁ es x) :
    ∃ V' rd', FreeRetired 0x40 24 krd x.g.V x.g.rd V' rd' :=
  let ⟨hw, hp, hb⟩ := eEntry_retired h
  eRetired_gap hw hp hb hg

/-! ### A concrete step of the other thread's while the block is retired

`xs`: `eC` at `0x40`, held by the call alone, and `sO`, a shared
constructor at `0x80`, protected, held by the caller's frame and
another thread. `apply_oversat` of `eC` retires its block; at the entry
it builds, the other thread releases `sO` (a step of theirs,
`OtherStep.releaseLive`), and the retired block can still be freed
there. -/

def sO : Obj := (⟨-2, 8, 0, 0⟩, .ctor [] [])

def xl : List (Nat × Obj) := [(0x40, OwnNest.eC), (0x80, sO)]

def xV : AllocView := ⟨.ofList xl, [], [(0x40, 24), (0x80, 8)]⟩

def xrd : ByteReader := readerOf xl

def xheldL : List (Nat × Nat) := [(0x40, 1), (0x80, 2)]

def xmineL : List (Nat × Nat) := [(0x40, 1)]

def xhf : Nat → Nat := heldOf [(0x80, 1)]

def xQ : Nat → Prop := fun q => q = 0x80

def xs : RunState :=
  ⟨⟨xV, xrd, heldOf xheldL, [], [], [], [], [], [], []⟩, heldOf xmineL, fun _ => False, fun _ => False, none⟩

theorem xwf : xV.WF A xrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ xV.blocks, ((LeanHeap.ofList xl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ xl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList xl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [xV] at hq

theorem xheldOf_keys {l : List (Nat × Nat)} {q : Nat} (hl : ∀ p ∈ l, p.1 ∈ [0x40, 0x80])
    (hq : q ∉ [0x40, 0x80]) : heldOf l q = 0 := by
  unfold heldOf
  cases e : l.lookup q with
  | none => rfl
  | some v => exact absurd (hl _ (mem_of_lookup e)) hq

theorem xle (q : Nat) : xs.mine q + xhf q ≤ xs.g.held q := by
  by_cases h : q ∈ [0x40, 0x80]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · show heldOf xmineL q + heldOf [(0x80, 1)] q ≤ heldOf xheldL q
    rw [xheldOf_keys (by decide) h, xheldOf_keys (by decide) h]; exact Nat.zero_le _

theorem xdisc : Discipline xQ xhf xs where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv xV (heldOf xheldL) [] [] from
    ⟨globalCount_of_check (l := xl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl xle
  committed := RunState.committed_of_nil rfl xle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList xl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha; exact .root (by decide)
  owned a o ha ho h := by
    subst ha; rw [show xs.g.V.heap 0x80 = some sO from rfl] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [xs])
  pendingEdge := .of_nil (by simp [xs]) fun _ _ => by simp [xs]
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

theorem xlaid : xs.Laid A xhf := xwf.laid.laidOff

theorem xtoks : xs.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [xs, xV] at hb

theorem xOverCall : OverCall false 0x40 OwnNest.eHdr 0x1000 1 [] 24 xs.g.V xs.g.rd (xV.retire 0x40 24) xrd := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteT (show OwnNest.eHdr.rc = 1 from rfl)]
  exact ⟨by decide, by decide, rfl, rfl⟩

/-- After the other thread's release of `sO`, the block still retired. -/
def xV₂ : AllocView := { xV.retire 0x40 24 with heap := (xV.retire 0x40 24).heap.setRc 0x80 (-1) }

def xrd₂ : ByteReader := writeBytes xrd 0x80 (rcBytes (-1))

theorem xret_at : (xV.retire 0x40 24).heap 0x80 = some sO := by decide

theorem xrel : DecRefLive 0x80 (xV.retire 0x40 24) xrd (.ok (xV₂, xrd₂)) :=
  ⟨sO, -1, xret_at, by decide, sO, xret_at, rfl,
    fun x hx => writeBytes_writesOnly xrd 0x80 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

/-- **A boundary step of the other thread's while `eC`'s block is
retired, and the free after it**: from `xs` (of the discipline, laid
out), `apply_oversat`'s own steps reach an entry (`OverCall.nestRun`),
from which the other thread's release of `sO` is a step of theirs, and
`OverReturn`'s free of the retired block runs after it
(`eRetired_gap`). The arguments over-apply `eC` (arity 1, nothing
captured, two arguments: `apply_oversat`, `.over false`). -/
theorem xGap : applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false ∧
    ∃ s₁ x : RunState, OverEntry xs false 0x40 OwnNest.eHdr [] 24 (xV.retire 0x40 24) xrd s₁ ∧
    ApplyGapTrace A [] xQ xhf s₁ [(xV₂, xrd₂)] x ∧ ∃ V' rd', FreeRetired 0x40 24 xrd x.g.V x.g.rd V' rd' := by
  obtain ⟨s₁, hOE, -, -, -, -, -, -, -, -, hd, hl, ht, -⟩ :=
    OverCall.nestRun (A := A) (Ψ := []) (Q₀ := xQ) (args := [box 0, box 3]) (k := 1) xs xOverCall rfl
      xdisc (fun _ h => h) (fun _ h h' => absurd h h') xlaid xtoks (GState.callIdle_nil rfl)
      (fun q => by
        rw [OwnNest.argRefs_scalars]
        by_cases e : q = 0x40
        · subst e; decide
        · simp [single, e])
      (fun _ h => absurd (show (0x40 : Nat) = 0x80 from h) (by decide)) (fun _ => ⟨StaleOnly.nil _, fun h => absurd h (by decide)⟩)
      (fun h => absurd (show OwnNest.eHdr.rc = 1 from rfl) h) (fun h => absurd h (by decide))
  refine ⟨by decide, ?_⟩
  have hOE₀ := hOE
  obtain ⟨-, K, raw', mt, hK, hraw, rfl⟩ := hOE
  rcases hraw with ⟨hn, -⟩ | ⟨-, -, rfl, rfl⟩
  · exact absurd ⟨rfl, show OwnNest.eHdr.rc = 1 from rfl⟩ hn
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, rfl⟩ := hK
  rw [show xs.g.V.heap 0x40 = some OwnNest.eC from rfl] at ho
  cases ho
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hd hl ht (a := 0x80) (o := sO) (rc' := -1)
    (by decide) (GState.not_reserved_nil rfl _) xret_at (by decide) (by decide) (.inl (by decide)) xrel
  have hg : ApplyGapTrace A [] xQ xhf _ [(xV₂, xrd₂)] _ := .cons hst rfl rfl (.nil _)
  refine ⟨_, _, hOE₀, hg, eRetired_gap ?_ ?_ (fun _ _ => rfl) hg⟩
  · exact ⟨.inr (by simp [xs]), by simp⟩
  · simp [AllocView.retire, xV]

/-- **Another thread's free of the retired block is no step of
theirs**: from a state at which the call holds it as a pending token,
no other threads' step removes its pending record. -/
theorem eFree_not_other {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hw : s.mineTok (0x40, 24)) (hp : (0x40, 24) ∈ s.g.V.pending)
    (he : s'.g.V.pending = s.g.V.pending.erase (0x40, 24)) : ¬ OtherStep A [] Q hf c p s s' := fun h => by
  have h1 := (h.tokens (0x40, 24) (.inl hw)).2.1
  have h2 := List.count_pos_iff.mpr hp
  rw [he, List.count_erase_self] at h1
  omega

/-! ## A boundary step at a write permission `Pw ≠ ⊥`

The `P` forms thread `Pw` into the boundary's steps: another thread's
opening of a get window on the protected ref `g` (`0x100`, in `Q₂ ∩ P₂`,
`EnvStepP.lean`'s `NonVacuousWindow`) is a realizable boundary at `P₂`
(`ApplyGapTraceP`, `ApplyGapTakeP`) whose end is in the discipline at
`P₂`, the discipline component of `ApplyReadyP` there; at `Pw = ⊥` the
step has no realization to `τD` (`ApplyGapTrace`), and `τD` fails
`ApplyReady`'s discipline. -/

section WindowGap

open LeanObjectModelTests.GlobalInv LeanObjectModelTests.GetWindow
  LeanObjectModelTests.EnvStepP.NonVacuousWindow

/-- The window's opening as a boundary's listed step. -/
abbrev wGap : ApplyGap := [(τD.g.V, τD.g.rd)]

/-- `σD` is also a state of the discipline at `⊥` (no window open yet). -/
theorem discD : Discipline Q₂ hf σD where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  winNotQ _ _ _ _ h := by simp [σD, sD, sC, s] at h
  inv := discDP.inv
  markHeld_le := discDP.markHeld_le
  committed := discDP.committed
  pendWF := discDP.pendWF
  pendPublic := discDP.pendPublic
  ledgerWF := discDP.ledgerWF
  sharedClosed := discDP.sharedClosed
  present := discDP.present
  notDeleting := discDP.notDeleting
  retained := discDP.retained
  owned := discDP.owned
  staleSource := discDP.staleSource
  deletions := discDP.deletions
  tokens := discDP.tokens
  reserved := discDP.reserved
  marked := discDP.marked
  reservedLive := discDP.reservedLive
  disjoint := discDP.disjoint
  reservedPrivate := discDP.reservedPrivate
  markedShared := discDP.markedShared
  pendingEdge := discDP.pendingEdge
  markedHidden := discDP.markedHidden
  callParked := discDP.callParked
  callMark := discDP.callMark
  callOne := discDP.callOne

/-- At `P₂`, the boundary is realized from `σD` to `τD`. -/
theorem wTraceP : ApplyGapTraceP .aarch64_va48 [] Q₂ P₂ hf σD wGap τD :=
  .cons otherDP rfl rfl (.nil _)

/-- At `P₂`, an admitted boundary taken, its end in the discipline at `P₂`. -/
example : ApplyGapTakeP .aarch64_va48 [] Q₂ P₂ hf (fun _ _ => True) .dispatch wGap σD
    (DisciplineP Q₂ P₂ hf) :=
  ⟨trivial, τD, wTraceP, discDP'⟩

/-- At `Pw = ⊥`, no realization of the boundary: its one step would keep
the discipline at `⊥` (`OtherStep.discipline`), which fails at `τD`. -/
theorem not_wTrace : ¬ ApplyGapTrace .aarch64_va48 [] Q₂ hf σD wGap τD := by
  intro h
  cases h with
  | cons hs _ _ hr =>
    cases hr with
    | nil =>
      have hs : OtherStep .aarch64_va48 [] Q₂ hf _ _ σD τD := hs
      exact LeanObjectModelTests.EnvStepP.NonVacuousWindow.not_disc (hs.discipline discD).2.1

/-- And `ApplyReady`'s discipline fails at the boundary's end. -/
example : ¬ ApplyReady .aarch64_va48 Q₂ hf τD := fun h =>
  LeanObjectModelTests.EnvStepP.NonVacuousWindow.not_disc h.1

end WindowGap

/-! ## The re-indexed trusted definitions at `Pw = ⊥` are main's (SC-2)

Each of `ApplyI.lean`'s trusted definitions mentioning the discipline,
the other threads' steps or the code's lift is `P`-indexed at a write
permission `Pw` (`ApplyGapTraceP`, `ApplyGapTakeP`, `ApplyGapCloseP`,
`ApplyCodePathP`, `ApplyReadyP`, `ApplyEnvStepsP`, `ApplyDomIP`), the
merged name the instance at `Pw = ⊥`: its type main's, its body main's
(`rfl` for the non-recursive ones; the two recursive ones equal to a
verbatim copy of main's text). -/

section MainText

set_option linter.unusedVariables false

open LeanObjectModel

example : type_of% @ApplyGapTrace =
    ∀ (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat),
      RunState → ApplyGap → RunState → Prop := rfl

example : type_of% @ApplyGapTrace.nil =
    ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} (s : RunState),
      ApplyGapTrace A Ψ Q hf s [] s := rfl

example : type_of% @ApplyGapTrace.cons =
    ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {s t u : RunState}
      {v : ApplySnap} {es : ApplyGap} {c p : Nat → Nat},
      OtherStep A Ψ Q hf c p s t → t.g.V = v.1 → t.g.rd = v.2 →
      ApplyGapTrace A Ψ Q hf t es u → ApplyGapTrace A Ψ Q hf s (v :: es) u := rfl

example : type_of% @ApplyGapTake =
    ∀ (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat)
      (B : ApplyBoundaryPolicy) (j : ApplyBoundary) (es : ApplyGap) (s : RunState)
      (K : RunState → Prop), Prop := rfl

example : @ApplyGapTake = fun A Ψ Q hf B j es s K =>
    B j es ∧ ∃ u, ApplyGapTrace A Ψ Q hf s es u ∧ K u := rfl

example : type_of% @ApplyGapClose =
    ∀ (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat)
      (B : ApplyBoundaryPolicy) (j : ApplyBoundary) (s : RunState) (K : RunState → Prop), Prop := rfl

example : @ApplyGapClose = fun A Ψ Q hf B j s K =>
    ∀ es u, B j es → ApplyGapTrace A Ψ Q hf s es u → K u := rfl

example : type_of% @ApplyCodePath =
    ∀ (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat)
      (b : RunState) (xs : List Nat) (io : ICallObs) (K : RunState → Prop), Prop := rfl

example : @ApplyCodePath = fun A Ψ Q₀ Q hf b xs io K =>
    ∃ t, ILiftTrace A ((Q, hf) :: Ψ) Q₀ Q (b.calleeHf hf (argRefs xs)) (b.callee (argRefs xs))
        (CallState.entry xs b.g.V b.g.rd) io.events t ∧
      K (b.resume (argRefs xs) t) := rfl

example : type_of% @ApplyReady =
    ∀ (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (u : RunState), Prop := rfl

example : @ApplyReady = fun A Q hf u =>
    Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle := rfl

example : type_of% @ApplyEnvSteps =
    ∀ (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat)
      (B : ApplyBoundaryPolicy), RunState → Nat → List Nat → ApplyObsI Unit → Prop := rfl

example : type_of% @ApplyDomI =
    ∀ (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
      (E : RuntimeEnv A) (B : ApplyBoundaryPolicy) (P : Nat → RunState → Prop),
      Nat → RunState → Nat → List Nat → Prop := rfl

/-- Main's `ApplyEnvSteps`, verbatim but for its name. -/
def mainApplyEnvSteps (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat)
    (B : ApplyBoundaryPolicy) : RunState → Nat → List Nat → ApplyObsI Unit → Prop
  | σ, f, args, .scalar b after => ApplyGapTake A Ψ Q hf B .dispatch b.before σ fun s =>
      ApplyReady A Q hf s →
      ∀ u, ApplyEnd A Q hf s f args f b.stop.1 b.stop.2
          (DecEachSkips args s.g.V s.g.rd b.stop.1 b.stop.2) u →
        ApplyGapTake A Ψ Q hf B .finish after u fun _ => True
  | σ, f, args, .under b r after => ApplyGapTake A Ψ Q hf B .dispatch b.before σ fun s =>
      ApplyReady A Q hf s →
      ∀ u, ApplyEnd A Q hf s f args r b.stop.1 b.stop.2
          (ReleaseSkips s.g.V.heap (b.stop.1.heap.erase r) f) u →
        ApplyGapTake A Ψ Q hf B .finish after u fun _ => True
  | σ, f, args, .exact b d enter io _ _ after => ApplyGapTake A Ψ Q hf B .dispatch b.before σ fun s =>
      ApplyReady A Q hf s →
      ∀ u, ReleaseEntry s f d.fixed b.stop.1 b.stop.2 u → ApplyReady A Q hf u →
        ApplyGapTake A Ψ Q hf B .enter enter u fun e => ApplyReady A Q hf e →
          ApplyCodePath A Ψ Q₀ Q hf e (d.fixed ++ args) io fun w => ApplyReady A Q hf w →
            ApplyGapTake A Ψ Q hf B .finish after w fun _ => True
  | σ, f, args, .over b d m enter io g _ c rest =>
      ApplyGapTake A Ψ Q hf B .dispatch b.before σ fun s =>
      ApplyReady A Q hf s →
      ∀ u, OverEntry s m.rf f m.hdr d.fixed m.n b.stop.1 b.stop.2 u → ApplyReady A Q hf u →
        ApplyGapTake A Ψ Q hf B .enter enter u fun e => ApplyReady A Q hf e →
          ApplyCodePath A Ψ Q₀ Q hf e (d.fixed ++ args.take (d.ar - d.fixed.length)) io fun w =>
            ApplyReady A Q hf w →
            ApplyGapTake A Ψ Q hf B .cleanup c.before w fun x => ApplyReady A Q hf x →
              ∀ u₃, OverExit m.rf f m.hdr m.n x c.stop.1 c.stop.2 u₃ →
                mainApplyEnvSteps A Ψ Q₀ Q hf B u₃ g (args.drop (d.ar - d.fixed.length)) rest
  | _, _, _, .underAbort _ _ => False
  | _, _, _, .exactAbort _ _ _ _ => False
  | _, _, _, .overAbort _ _ _ _ _ => False

/-- Main's `ApplyDomI`, verbatim but for its name. -/
def mainApplyDomI (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (B : ApplyBoundaryPolicy) (P : Nat → RunState → Prop) :
    Nat → RunState → Nat → List Nat → Prop
  | 0, _, _, _ => True
  | fuel + 1, σ, f, args => ApplyGapClose A Ψ Q hf B .dispatch σ fun s =>
    if IsScalar f then DecEachDom A Q₀ hf s args ∧
      ∀ V' rd', DecEach args s.g.V s.g.rd V' rd' →
        ∀ u, ApplyEnd A Q hf s f args f V' rd' (DecEachSkips args s.g.V s.g.rd V' rd') u →
          ApplyGapClose A Ψ Q hf B .finish u (P f)
    else ∀ hdr fn ar fixed, s.g.V.heap f = some (hdr, .closure fn ar fixed) →
      match applyCase fixed.length ar args.length with
      | .under => (∀ r V' rd', FixArgs E f args s.g.V s.g.rd (.ok (r, V', rd')) → Packable r) ∧
          ReleaseDom Q₀ s.g f hdr fn ar fixed ∧
          ∀ r V' rd', FixArgs E f args s.g.V s.g.rd (.ok (r, V', rd')) →
            ∀ u, ApplyEnd A Q hf s f args r V' rd' (ReleaseSkips s.g.V.heap (V'.heap.erase r) f) u →
              ApplyGapClose A Ψ Q hf B .finish u (P r)
      | .exact =>
        ReleaseDom Q₀ s.g f hdr fn ar fixed ∧
        ∀ spec, S fn = some spec → ∀ V₁ rd₁, ReleaseClosure f s.g.V s.g.rd V₁ rd₁ →
          ∀ s₁, ReleaseEntry s f fixed V₁ rd₁ s₁ →
          ApplyGapClose A Ψ Q hf B .enter s₁ fun e =>
          ILiftsAt A ((Q, hf) :: Ψ) Q₀ Q (e.calleeHf hf (argRefs (fixed ++ args))) E
            (e.callee (argRefs (fixed ++ args))) spec (fixed ++ args) e.g.V e.g.rd fun g t =>
              ApplyGapClose A Ψ Q hf B .finish (e.resume (argRefs (fixed ++ args)) t) (P g)
      | .over rf =>
        (hdr.rc = 1 → ¬ Q₀ f) ∧
        (hdr.rc = 1 → StaleOnly s.g.L f ∧
          (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed))) ∧
        (hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
          Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
        (rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
          (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
            AllocBacked s.g.V f (hdr, .closure fn ar fixed))) ∧
        (rf = false → hdr.rc ≠ 1 → Q₀ f → hdr.rc ≤ 0) ∧
        ∀ spec, S fn = some spec → ∀ n V₀ rd₀,
          OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀ →
          ∀ s₁, OverEntry s rf f hdr fixed n V₀ rd₀ s₁ →
          ApplyGapClose A Ψ Q hf B .enter s₁ fun e =>
          ILiftsAt A ((Q, hf) :: Ψ) Q₀ Q (e.calleeHf hf (argRefs (fixed ++ args.take (ar - fixed.length)))) E
            (e.callee (argRefs (fixed ++ args.take (ar - fixed.length))))
            spec (fixed ++ args.take (ar - fixed.length)) e.g.V e.g.rd fun g t =>
              ApplyGapClose A Ψ Q hf B .cleanup
                (e.resume (argRefs (fixed ++ args.take (ar - fixed.length))) t) fun w =>
                (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q₀ w.g f) ∧
                ∀ V₃ rd₃, OverReturn rf f hdr n rd₀ w.g.V w.g.rd V₃ rd₃ →
                  ∀ σ₃, OverExit rf f hdr n w V₃ rd₃ σ₃ →
                    mainApplyDomI A Ψ Q₀ Q hf S E B P fuel σ₃ g (args.drop (ar - fixed.length))

example {A : AddrProfile} {Ψ : RetPolicy} (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (B : ApplyBoundaryPolicy) :
    ∀ σ f args o, ApplyEnvSteps A Ψ Q₀ Q hf B σ f args o = mainApplyEnvSteps A Ψ Q₀ Q hf B σ f args o := by
  intro σ f args o
  induction o generalizing σ f args with
  | over b d m enter io g h c rest ih =>
    simp only [ApplyEnvSteps, ApplyEnvStepsP, mainApplyEnvSteps, ih]
  | _ => rfl

example {A : AddrProfile} {Ψ : RetPolicy} (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (B : ApplyBoundaryPolicy) (P : Nat → RunState → Prop) :
    ∀ fuel σ f args, ApplyDomI A Ψ Q₀ Q hf S E B P fuel σ f args =
      mainApplyDomI A Ψ Q₀ Q hf S E B P fuel σ f args := by
  intro fuel
  induction fuel with
  | zero => intro σ f args; rfl
  | succ fuel ih =>
    intro σ f args
    have h : ApplyDomI A Ψ Q₀ Q hf S E B P fuel = mainApplyDomI A Ψ Q₀ Q hf S E B P fuel :=
      funext fun σ => funext fun f => funext fun args => ih σ f args
    rw [ApplyDomI, ApplyDomIP.eq_2, mainApplyDomI.eq_2]
    rw [ApplyDomI] at h
    rw [h]
    rfl

end MainText

end LeanObjectModelTests.ApplyI
