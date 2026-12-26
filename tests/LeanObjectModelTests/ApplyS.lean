/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyI
import LeanObjectModelTests.Closure

/-!
# Other threads' steps inside an application's phases (`ApplyS.lean`)

Non-vacuity of A3d-3b's stepped phases (`ApplyPhaseS`, `ApplyEnvStepsS`,
`ApplyDomS`) and of their embedding of A3d-3a's batch ones:

- **the embedding**: `ApplyAuxI.nestRunS_batch` has `ApplyAuxI.nestRun`'s
  statement (`nestRunS_batch_type`), and A3d-3a's nested runs
  (`relApplyI_run`, `fApplyI_run`) follow from it (`relApplyS_run`,
  `fApplyS_run`); their domains as stepped ones (`rDomS`, `fDomS`);
- **the arguments' guard** (`gDom`): a scalar application's domain at
  any state of `rV`, its continuation the call's exact accounting
  (`u.mine 0x40 + 1 = σ.mine 0x40`), discharged through `ApplyDomS`'s
  guard that the call holds `f` and the arguments at the dispatch; where
  the call does not hold them the guard fails and so does the
  continuation (`gGuard_needed`);
- **phases of no operation**: a scalar round of scalar arguments
  (`noOps`), and `fix_args`'s abort (`abortS`, `abortS_iff`); a gap
  before a phase's first operation is no `ApplyPhaseS` log
  (`leading_gap_not`);
- **another thread's release inside the scalar arm's drops**
  (`tApplyS`): `lean_apply_2(box 0, 0x40, 0x80)` from `ts` (two shared
  constructors at `-2`), the other thread's release of `0x80` between
  the call's drops, so the call's drop of `0x80` frees it; no batch round
  with the same (empty) boundary gaps frees it (`t_not_batch`); its
  domain under a policy admitting that step alone, with a continuation
  that holds only after it (`tDom`, `0x80` freed), the step realized as
  `OtherStep.releaseLive` at the state the first drop leaves (`tEnv`),
  and the nested run (`tApplyS_run`, `ApplyAuxI.nestRunS₁`);
- **a release record open across the call's drop** (`cApplyS`): the
  inner step a stutter, the other thread's `PendStep.relCheck` of `0x80`
  (`relCheck_other`, `cEnv`), the call's drop then `-2` to `-1` with the
  record open (`cDom`, `cApplyS_run`); after it the commit's count
  premise fails and the abort closes the record (`cAfter`), at the
  state the realized stutter leaves (`cRecord`: the run's statement
  does not expose the record);
- **another thread's release inside a saturated shared release**
  (`kApplyS`): `lean_apply_1(kF, box 0)`, `kF` the shared closure of
  `constSpec` capturing `w`; the other thread's release of `kF` between
  the release's `lean_inc` of `w` and its `lean_dec_ref(kF)`, so the
  call's drop frees `kF`, and the code returns `w`; no batch round with
  the same boundary steps frees it (`k_not_batch`); its domain, the
  code's contract at the release's actual end (`kDom`), realization
  (`kEnv`) and nested run (`kApplyS_run`);
- **an exclusive decision stays exclusive** (`xDecision`): from
  `ApplyI.lean`'s `xs`, after any realized other threads' steps the
  saturated arm's operations are still `eC`'s free;
- **another thread's allocation while `fix_args`'s block is pending**
  (`allocS`): one operation per C statement, the grant zeroing only
  `m_cs_sz` and each store writing its bytes; the other allocation after
  the header's stores, before `lean_dec_ref(fC)` and the new argument's
  store; the block is still adopted with the closure's bytes, and the
  other allocation is still pending; the gap is another thread's step
  (`aOther`, `AllocStep.otherStep`) from the call's state with its block
  pending; realized along the walk from `fs` (`aEnv`, through
  `aOther_at` at the state the grant and the header's stores leave),
  with its domain (`aDom`: the release's `DropDom` after the
  allocation), and the phase as one run of the caller's (`aRun`,
  `ApplyPhaseS.underRun`): the block adopted, the other allocation
  pending, the call holding the new closure; and the application
  `lean_apply_1(fC, box 0)` with that step inside `fix_args` (`aApplyS`),
  its domain (`aDomS`: the grant's block packable on every realized
  successful `fix_args`), realization (`aEnvS`) and nested run
  (`aApplyS_run`, `ApplyAuxI.nestRunS`);
- **another thread's release between the increments of a duplicate
  capture** (`dPhase`): `apply_oversat` with a shared closure `dF`
  capturing the protected `0x40` twice, the other thread's release of
  `0x40` between the two `lean_inc`s, so the second runs at the count
  the release leaves; realized (`dEnv`, `OtherStep.releaseLive`), its
  domain (`dDom`: each increment of the protected capture at a count at
  most 0 at the state it starts from), and the phase as one run of the
  caller's (`dOverRun`, `ApplyPhaseS.overRun`): `0x40` at `-5`, not the
  `-6` of the two increments alone, still at a count at most 0, the
  call holding both of `dF`'s references to it.
-/

namespace LeanObjectModelTests.ApplyS

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLiftI.Release LeanObjectModelTests.ApplyI

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The embedding -/

/-- The stepped corollary has the batch theorem's statement exactly. -/
theorem nestRunS_batch_type :
    type_of% @ApplyAuxI.nestRunS_batch = type_of% @ApplyAuxI.nestRun := rfl

/-- `relApplyI_run` through the stepped phases. -/
theorem relApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x40 :: [box 0, box 3]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p rs u ∧
      u.g.V = rV₃ ∧ u.g.rd = rrd₃ ∧
      (∀ q, u.mine q + argRefs (0x40 :: [box 0, box 3]) q = rs.mine q + resultRefs (box 0) q) ∧
      u.g.CallIdle := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, -⟩ :=
    ApplyAuxI.nestRunS_batch (fun _ h => h) (fun _ h h' => absurd h h') (relApplyI E) rs rfl rfl (rDomI E)
      relEnvI rdisc rlaid rtoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), OwnNest.argRefs_scalars]
        simp only [rs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hm, hi⟩

/-- `fApplyI_run` through the stepped phases. -/
theorem fApplyS_run (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, fs.mine q - argRefs (0x40 :: [box 0]) q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p fs u ∧
      u.g.V = fV₂ ∧ u.g.rd = frd₂ ∧ u.g.CallIdle ∧ u.g.V.heap 0x40 = some fC₂ := by
  obtain ⟨c, p, u, hr, hV, hrd, -, -, hi, hK⟩ :=
    ApplyAuxI.nestRunS_batch (fun _ h => h) (fun _ h h' => absurd h h') (fApplyI E hE).2 fs rfl rfl (fDom E)
      fEnv fdisc flaid ftoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), argRefs_box0_zero]
        simp only [fs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hi, hK⟩

/-- `rDomI` as a stepped domain, no step inside a phase. -/
theorem rDomS (E : RuntimeEnv A) :
    ApplyDomS A [] rQ rQ rhf relSpecIs E (fun _ es => es = []) ApplyNoInner (fun _ _ => True) 3 rs 0x40
      [box 0, box 3] :=
  ApplyDomI.toS _ _ _ _ (rDomI E)

/-- `fDom` as a stepped domain: its continuation `fK` (`fC` at `-1`)
at every end, the packable base asked of `fix_args` as a whole. -/
theorem fDomS (E : RuntimeEnv A) :
    ApplyDomS A [] rQ rQ rhf relSpecIs E B₂ ApplyNoInner fK 2 fs 0x40 [box 0] :=
  ApplyDomI.toS _ _ _ _ (fDom E)

/-! ## The arguments' guard -/

/-- `rC` (at `-3`) dropped once exhausts nothing, and touches no
protected object of a positive count. -/
theorem rDropDom {g : GState} (hV : g.V = rV) : DropDom rQ g 0x40 := by
  rw [DropDom, hV]
  refine ⟨fun c hc => absurd hc (no_exhaust (o := rC) rfl (by decide) c), fun x ox hx ho hpos => ?_⟩
  subst hx
  rw [show rV.heap 0x40 = some rC from rfl] at ho
  cases ho
  exact absurd hpos (by decide)

/-- **The guard discharges the continuation**: `lean_apply_1(box 0, rC)`
from any state of `rV`, no other threads' step anywhere, its
continuation the call's exact accounting of its drop of `rC`, which
holds because the call holds `rC` at the dispatch (`ApplyDomS`'s guard).
-/
theorem gDom (E : RuntimeEnv A) (σ : RunState) (hV : σ.g.V = rV) :
    ApplyDomS A [] rQ rQ rhf relSpecIs E (fun _ es => es = []) ApplyNoInner
      (fun _ u => u.mine 0x40 + 1 = σ.mine 0x40) 1 σ (box 0) [0x40] := by
  intro es s hB htr hw
  subst hB; cases htr
  rw [iteT (box_isScalar 0)]
  intro ps hps
  have hps' : ps = [.dec 0x40] := by
    simp only [ApplyPhaseProg, Option.some.injEq] at hps
    rw [← hps]; rfl
  subst hps'
  intro g e hg htr _ t _
  simp only at hg
  subst hg; cases htr
  refine ⟨rDropDom hV, fun u' hpost _ _ es u hB htr => ?_⟩
  subst hB; cases htr
  obtain ⟨L₂, -, rfl⟩ := hpost
  have h1 := hw 0x40
  rw [show argRefs [box 0, 0x40] 0x40 = 1 by decide] at h1
  show σ.mine 0x40 - single 0x40 0x40 + 1 = σ.mine 0x40
  rw [show single 0x40 0x40 = 1 by decide]
  omega

/-- A state of `rV` at which the call does not hold `rC`. -/
def σ₀ : RunState := { rs with mine := fun _ => 0 }

/-- **Where the call does not hold the arguments**, the guard fails, and
so does the continuation at every end of the call's drop. -/
theorem gGuard_needed :
    ¬ (∀ q, argRefs [box 0, 0x40] q ≤ σ₀.mine q) ∧
      ∀ t u, ApplyPrimPost (.dec 0x40) σ₀ t u → ¬ u.mine 0x40 + 1 = σ₀.mine 0x40 := by
  refine ⟨fun h => absurd (h 0x40) (by decide), fun t u hpost => ?_⟩
  obtain ⟨L₂, -, rfl⟩ := hpost
  simp [σ₀]

/-! ## Phases of no operation -/

/-- A scalar round of scalar arguments has no operation: its phase is
its start, with an empty log. -/
theorem noOps (E : RuntimeEnv A) (s : ApplySnap) :
    ApplyPhaseS A E (.scalar [box 0, box 3]) s [] (.ok s) :=
  ⟨[], s, by simp [ApplyPhaseProg, box_isScalar], rfl, by simp, .nil s, fun _ _ _ h => by cases h⟩

/-- `fix_args`'s abort: no operation and no log. -/
theorem abortS (E : RuntimeEnv A) (s : ApplySnap) :
    ApplyPhaseS A E (.underAbort 0x40 [box 0]) s [] .abort := ⟨rfl, rfl⟩

/-- Its only outcome. -/
theorem abortS_iff (E : RuntimeEnv A) (s : ApplySnap) (log : ApplyPhaseLog)
    (out : Outcome ApplySnap) :
    ApplyPhaseS A E (.underAbort 0x40 [box 0]) s log out ↔ out = .abort ∧ log = [] := Iff.rfl

/-- **No gap before a phase's first operation**: those steps are the
boundary's. -/
theorem leading_gap_not (E : RuntimeEnv A) (v t : ApplySnap) (log : ApplyPhaseLog)
    (out : Outcome ApplySnap) :
    ¬ ApplyPhaseS A E (.scalar [0x40]) (rV, rrd) (([v], t) :: log) out := by
  rintro ⟨_, _, -, -, h, -⟩
  exact absurd (h _ rfl) (by simp)

/-! ## Inside the scalar arm's drops

`lean_apply_2(box 0, 0x40, 0x80)` from `ts`: two shared constructors
(`sO`, at `-2`), each held by the call and another thread. Another
thread releases `0x80` between the call's two drops, so the call's drop
of `0x80` frees it. -/

def tl : List (Nat × Obj) := [(0x40, sO), (0x80, sO)]

def tV : AllocView := ⟨.ofList tl, [], [(0x40, 8), (0x80, 8)]⟩

def trd : ByteReader := readerOf tl

def theldL : List (Nat × Nat) := [(0x40, 2), (0x80, 2)]

def tmineL : List (Nat × Nat) := [(0x40, 1), (0x80, 1)]

def thf : Nat → Nat := fun _ => 0

def tQ : Nat → Prop := fun _ => False

def ts : RunState :=
  ⟨⟨tV, trd, heldOf theldL, [], [], [], [], [], [], []⟩, heldOf tmineL, fun _ => False, fun _ => False, none⟩

theorem twf : tV.WF A trd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ tV.blocks, ((LeanHeap.ofList tl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ tl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList tl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [tV] at hq

theorem tle (q : Nat) : ts.mine q + thf q ≤ ts.g.held q := by
  by_cases h : q ∈ [0x40, 0x80]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · show heldOf tmineL q + 0 ≤ heldOf theldL q
    rw [xheldOf_keys (by decide) h]; exact Nat.zero_le _

theorem tdisc : Discipline tQ thf ts where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv tV (heldOf theldL) [] [] from
    ⟨globalCount_of_check (l := tl) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_allShared tl
  markHeld_le := RunState.markHeld_le_of_nil rfl tle
  committed := RunState.committed_of_nil rfl tle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList tl
  present _ ha := ha.elim
  notDeleting _ _ h := by cases h
  retained _ _ ha _ _ := ha.elim
  owned _ _ ha _ _ := ha.elim
  staleSource _ _ h := absurd h (by simp [ts])
  pendingEdge := .of_nil (by simp [ts]) fun _ _ => by simp [ts]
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

theorem tlaid : ts.Laid A thf := twf.laid.laidOff

theorem ttoks : ts.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ts, tV] at hb

/-- `sO` with one reference. -/
def sO₁ : Obj := (⟨-1, 8, 0, 0⟩, .ctor [] [])

/-- After the call's drop of `0x40`. -/
def tV₁ : AllocView := { tV with heap := tV.heap.setRc 0x40 (-1) }

def trd₁ : ByteReader := writeBytes trd 0x40 (rcBytes (-1))

/-- After the other thread's release of `0x80`. -/
def tVo : AllocView := { tV₁ with heap := tV₁.heap.setRc 0x80 (-1) }

def trdo : ByteReader := writeBytes trd₁ 0x80 (rcBytes (-1))

/-- After the call's drop of `0x80`, which frees it. -/
def tH₂ : LeanHeap := fun c => if c = 0x80 then none else tVo.heap c

def tV₂ : AllocView := { tVo with heap := tH₂, blocks := tVo.blocks.filter fun b => b.1 ∉ [0x80] }

/-- After the call's drop of `0x80` with no step of the other thread's. -/
def tV₂' : AllocView := { tV₁ with heap := tV₁.heap.setRc 0x80 (-1) }

def trd₂' : ByteReader := writeBytes trd₁ 0x80 (rcBytes (-1))

theorem tVo_heap {c : Nat} {o : Obj} (h : tVo.heap c = some o) : (c = 0x40 ∨ c = 0x80) ∧ o = sO₁ := by
  by_cases e1 : c = 0x40
  · subst e1
    rw [show tVo.heap 0x40 = some sO₁ from rfl] at h
    cases h; exact ⟨.inl rfl, rfl⟩
  by_cases e2 : c = 0x80
  · subst e2
    rw [show tVo.heap 0x80 = some sO₁ from rfl] at h
    cases h; exact ⟨.inr rfl, rfl⟩
  have b1 : (c == 0x40) = false := beq_false_of_ne e1
  have b2 : (c == 0x80) = false := beq_false_of_ne e2
  simp [tVo, tV₁, tV, LeanHeap.setRc, LeanHeap.ofList, tl, e1, e2, List.lookup, b1, b2] at h

/-- The call's drop of `0x40`, `-2` to `-1`. -/
theorem tdec₁ : DecRef 0x40 tV trd (.ok (tV₁, trd₁)) :=
  ⟨sO, rfl, by
    rw [show decRef sO.1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨sO, rfl, rfl, fun x hx => writeBytes_writesOnly trd 0x40 (rcBytes (-1)) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩

/-- The other thread's release of `0x80`, `-2` to `-1`. -/
theorem trel : DecRefLive 0x80 tV₁ trd₁ (.ok (tVo, trdo)) :=
  ⟨sO, -1, rfl, by decide, sO, rfl, rfl,
    fun x hx => writeBytes_writesOnly trd₁ 0x80 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

/-- `0x80`'s deletion, at `-1`: nothing else changes. -/
theorem tdel : Deletion tVo.heap 0x80 [0x80] tH₂ where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨sO₁, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    obtain ⟨hc', rfl⟩ := tVo_heap hc
    rcases hc' with rfl | rfl
    · exact ⟨-1, by decide, by decide⟩
    · exact absurd (List.mem_singleton_self _) hcF
  absent c hc := by
    show (if c = 0x80 then none else tVo.heap c) = none
    split
    · rfl
    · exact hc

/-- The call's drop of `0x80` at `-1` frees it. -/
theorem tdec₂ : DecRef 0x80 tVo trdo (.ok (tV₂, trdo)) :=
  ⟨sO₁, rfl, by
    rw [show decRef sO₁.1.rc = none by decide]
    refine ⟨[0x80], tH₂, tdel, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    obtain ⟨hc'', rfl⟩ := tVo_heap hc
    rcases hc'' with rfl | rfl
    · rw [show tH₂ 0x40 = some sO₁ from rfl] at hc'
      cases hc'; exact absurd rfl hne
    · cases hc'⟩

/-- The call's drop of `0x80` at `-2`, with no step of the other thread's: `-1`. -/
theorem tdec₂' : DecRef 0x80 tV₁ trd₁ (.ok (tV₂', trd₂')) :=
  ⟨sO, rfl, by
    rw [show decRef sO.1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨sO, rfl, rfl, fun x hx => writeBytes_writesOnly trd₁ 0x80 (rcBytes (-1)) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩

/-- The transcript: no step at the boundaries, the other thread's
release of `0x80` between the call's two drops. -/
def tlog : ApplyPhaseLog := [([], (tV₁, trd₁)), ([(tVo, trdo)], (tV₂, trdo))]

def tObs : ApplyObsI ApplyPhaseLog := .scalar ⟨[], tlog, (tV₂, trdo)⟩ []

/-- **`lean_apply_2(box 0, 0x40, 0x80)` with the other thread's release
inside the scalar arm**: the call's drop of `0x80` runs at `-1` and frees
it. -/
theorem tApplyS (E : RuntimeEnv A) :
    ApplyAuxI relSpecIs (ApplyPhaseS A E) 1 (box 0) [0x40, 0x80] (tV, trd) tObs (.ok (box 0, tV₂, trdo)) :=
  .scalar (box_isScalar 0) ⟨[.dec 0x40, .dec 0x80], (tV₂, trdo), rfl, rfl, by simp [tlog],
    .cons tdec₁ (.cons tdec₂ (.nil _)), fun _ _ _ h => by cases h⟩

/-- **No batch scalar round ends there**: with no step at the
boundaries, the batch drops leave `0x80` at `-1`, not freed. -/
theorem t_not_batch (E : RuntimeEnv A) (st : ApplySnap) {V : AllocView} {rd : ByteReader}
    (h : ApplyAuxI relSpecIs (ApplyPhaseB E) 1 (box 0) [0x40, 0x80] (tV, trd) (.scalar ⟨[], (), st⟩ [])
      (.ok (box 0, V, rd))) : V.heap 0x80 ≠ none := by
  cases h with
  | scalar _ hph =>
    obtain ⟨t, ht, hdec⟩ := hph
    cases ht
    simp only [DecEach, ApplyGap.endAt, show ¬ IsScalar 0x40 by decide, show ¬ IsScalar 0x80 by decide,
      ↓reduceIte] at hdec
    obtain ⟨V₁, rd₁, h1, V₂, rd₂, h2, rfl, rfl⟩ := hdec
    have hk : V₁.heap 0x80 = some sO := (dec_keep h1 rfl (by decide) (by decide)).trans rfl
    obtain ⟨o, ho, h2⟩ := h2
    rw [hk] at ho; cases ho
    rw [show decRef sO.1.rc = some (-1) by decide] at h2
    dsimp only at h2
    rw [iteF (by decide)] at h2
    obtain ⟨o, ho, hst, -⟩ := h2
    show st.1.heap 0x80 ≠ none
    rw [hst]
    simp [LeanHeap.setRc, ho]

/-- The inner policy: the other thread's release of `0x80` before the
scalar arm's second drop, and nothing else. -/
def tBi : ApplyStepPolicy := fun op k g => op = .scalar [0x40, 0x80] ∧ k = 1 ∧ g = [(tVo, trdo)]

/-- The continuation: `0x80` freed, which holds only after the inner step. -/
def tP : Nat → RunState → Prop := fun _ u => u.g.V.heap 0x80 = none

/-- `0x80` at `-1`, dropped, is freed. -/
theorem tdec₂_free {t : ApplySnap} (h : DecRef 0x80 tVo trdo (.ok t)) : t.1.heap 0x80 = none := by
  obtain ⟨o, ho, h⟩ := h
  rw [show tVo.heap 0x80 = some sO₁ from rfl] at ho
  cases ho
  rw [show decRef sO₁.1.rc = none by decide] at h
  obtain ⟨F, H', hD, hV, -⟩ := h
  rw [hV]
  exact hD.freed _ hD.root_mem

/-- **Its domain**: each drop's `DropDom` at the state it starts from,
the second after the admitted inner step, and the continuation (`0x80`
freed) at the end. -/
theorem tDom (E : RuntimeEnv A) :
    ApplyDomS A [] tQ tQ thf relSpecIs E (fun _ es => es = []) tBi tP 1 ts (box 0) [0x40, 0x80] := by
  intro es s hB htr _
  subst hB; cases htr
  rw [iteT (box_isScalar 0)]
  intro ps hps
  have hps' : ps = [.dec 0x40, .dec 0x80] := by
    simp only [ApplyPhaseProg, Option.some.injEq] at hps
    rw [← hps]; rfl
  subst hps'
  intro g e hg htr _ t _
  simp only at hg
  subst hg; cases htr
  refine ⟨⟨fun c hc => absurd hc (no_exhaust (o := sO) rfl (by decide) c), fun _ _ hx => hx.elim⟩,
    fun u' _ _ g e hg htr _ t ht => ?_⟩
  obtain ⟨-, -, rfl⟩ := hg
  cases htr with
  | cons _ hV hrd hn =>
    cases hn
    rw [ApplyPrimI, hV, hrd] at ht
    refine ⟨⟨fun c hc oc hoc => ?_, fun _ _ hx => hx.elim⟩, fun u'' hpost _ _ es u hB htr => ?_⟩
    · rw [hV] at hc hoc
      obtain rfl := DropExhausts.eq_of_refs_nil (oa := sO₁) rfl rfl hc
      rw [show tVo.heap 0x80 = some sO₁ from rfl] at hoc
      cases hoc
      exact ⟨⟨8, by rw [hV]; decide⟩, fun h => absurd rfl h, fun _ _ h => by cases h⟩
    · subst hB; cases htr
      obtain ⟨L₂, -, rfl⟩ := hpost
      exact tdec₂_free ht

/-- **The transcript realized**: no step at the boundaries, and between
the drops the other thread's release of `0x80`, a step of theirs at the
state the call's drop of `0x40` leaves (`OtherStep.releaseLive`). -/
theorem tEnv : ApplyEnvStepsS A [] tQ tQ thf (fun _ es => es = []) tBi ts (box 0) [0x40, 0x80] tObs := by
  refine ⟨rfl, ts, .nil _, fun _ _ ps hps => ?_⟩
  have hps' : ps = [.dec 0x40, .dec 0x80] := by
    simp only [ApplyPhaseProg, Option.some.injEq] at hps
    rw [← hps]; rfl
  subst hps'
  refine ⟨rfl, fun _ u' hpost hr => ?_⟩
  obtain ⟨hd, hl, ht, -⟩ := hr
  obtain ⟨L₂, hL₂, rfl⟩ := hpost
  have hK : ([] ++ L₂).count (InFlight.incPending 0x80) = 0 := by
    rw [List.nil_append, List.count_eq_zero]
    intro hx
    rcases hL₂ with ⟨o, o', -, -, rfl⟩ | ⟨F, -, hs, -⟩
    · split at hx <;> simp at hx
    · obtain ⟨c, hc⟩ := hs _ hx
      cases hc
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hd hl ht (a := 0x80) (o := sO) (rc' := -1)
    (by
      show heldOf tmineL 0x80 - single 0x40 0x80 + 0 + _ + _ + ([] ++ L₂).count _ <
        heldOf theldL 0x80 - single 0x40 0x80
      rw [GState.markHeld_nil rfl, GState.pendHeld_nil rfl, hK]; decide)
    (GState.not_reserved_nil rfl _) rfl (by decide) (by decide)
    (.inl (show 0 < heldOf tmineL 0x80 - single 0x40 0x80 + 0 by decide)) trel
  exact ⟨⟨rfl, rfl, rfl⟩, _, .cons hst rfl rfl (.nil _), fun _ u'' _ _ => ⟨rfl, u'', .nil _, trivial⟩⟩

/-- **The application as one run of the caller's**
(`ApplyAuxI.nestRunS₁`): from `ts`, to `0x80` freed, the call holding
neither argument, idle. -/
theorem tApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] tQ tQ thf c₀ p₀ u₀ u₁ ∧
        ∀ q, ts.mine q - argRefs [box 0, 0x40, 0x80] q ≤ u₁.mine q) (OtherStep A [] tQ thf) c p ts u ∧
      u.g.V = tV₂ ∧ u.g.rd = trdo ∧
      (∀ q, u.mine q + argRefs [box 0, 0x40, 0x80] q = ts.mine q + resultRefs (box 0) q) ∧
      u.g.CallIdle ∧ u.g.V.heap 0x80 = none := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, hP⟩ :=
    ApplyAuxI.nestRunS₁ (Ψ := []) (fun _ h => h) (fun _ h _ => h.elim) (fun _ _ _ _ _ h => nomatch h.1)
      (fun _ _ _ _ _ h => nomatch h.1) (tApplyS E) ts rfl rfl (tDom E) tEnv tdisc tlaid ttoks
      (GState.callIdle_nil rfl) fun q => by
        by_cases e1 : q = 0x40
        · subst e1; decide
        by_cases e2 : q = 0x80
        · subst e2; decide
        unfold argRefs
        split
        · exact Nat.zero_le _
        · rename_i hq
          have h0 : q ≠ box 0 := fun h => hq (h ▸ box_isScalar 0)
          rw [List.count_eq_zero.mpr (by simp [h0, e1, e2])]
          exact Nat.zero_le _
  exact ⟨c, p, u, hr, hV, hrd, hm, hi, hP⟩

/-! ## A release record open across the call's drop (`relCheck`)

The same application, the other thread's step between the call's drops
now its `lean_dec_ref` of `0x80` testing the count (`PendStep.relCheck`):
the view and bytes stutter, the record stays open. The call's drop of
`0x80` runs with it open, `-2` to `-1`; after it the commit's count
premise fails and only the abort closes the record. -/

/-- Another thread's `relCheck` of `a` from a state with no marking and
no operation in flight, as a step of theirs: it parks one reference to
`a` beside the call's and the caller's. -/
theorem relCheck_other {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} {t a : Nat} {o : Obj}
    (hm : s.g.marks = []) (hp : s.g.pend = []) (hdl : s.g.dels = []) (ht : t < threadBound)
    (haD : a ∉ s.g.D) (ho : s.g.V.heap a = some o) (hcw : CountWordAt A s.g.V s.g.rd a)
    (h1 : Layout.rcStickyDrop < o.1.rc) (h2 : o.1.rc < 0)
    (hheld : ∀ q, s.mine q + hf q + single a q + s.g.L.count (.incPending q) ≤ s.g.held q) :
    OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) s
      ⟨{ s.g with pend := [.release t a] }, s.mine, s.mineTok, s.hfTok, s.callWin⟩ := by
  have hst : PendStep A (fun _ => 0) (fun _ => 0) s.g { s.g with pend := [.release t a] } :=
    .relCheck ht (by simp [GState.releasers, hp, hdl, hm]) haD ho hcw h1 h2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [hp])
  have hnc : ∀ x, ¬ s.g.Changed { s.g with pend := [.release t a] } x := fun x h => by
    rcases h with h | ⟨o, -, h⟩
    · exact h rfl
    · exact h fun _ _ _ => rfl
  exact {
    step := .pending hst fun _ _ _ _ h => by simp [hp] at h
    noCallLoan := fun op hl => by cases op <;> simp [PendingOp.callLent, hp] at hl ⊢
    notCall := RunState.notCall_of_nil hm hm fun q => by have := hheld q; omega
    notPending q := by
      have hph : GState.pendHeld { s.g with pend := [.release t a] } q = single a q := by
        simp [GState.pendHeld, PendingOp.parked, Lender.parkedAt, single]
      show 0 + s.mine q + hf q + GState.markHeld { s.g with pend := [.release t a] } q +
        GState.pendHeld { s.g with pend := [.release t a] } q + s.g.L.count (.incPending q) ≤ s.g.held q + _
      rw [GState.markHeld_nil (g := { s.g with pend := [.release t a] }) hm, hph]
      have := hheld q
      omega
    mine_eq := rfl
    access := fun x h => by
      rcases h with h | h
      · exact absurd h (hnc x)
      · exact absurd h (Nat.lt_irrefl 0)
    stores := fun x o' y hx' hlt => by
      rw [show s.g.V.heap x = some o' from hx'] at hlt
      simp only [Option.map_some, Option.getD_some] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    notHeld := fun x _ _ _ h => absurd h (hnc x)
    visibleGain := fun x o o' y ho ho' hlt _ _ => by
      rw [show s.g.V.heap x = some o' from ho'] at ho
      cases ho
      exact absurd hlt (Nat.lt_irrefl _)
    mineTok_eq := rfl
    hfTok_eq := rfl
    tokens := fun _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
    staleRule := OtherStep.staleRule_of fun _ _ _ _ => rfl
    reserved := fun x h => absurd h (GState.not_reserved_nil hm x)
    newReserved := fun x h => absurd h (GState.not_reserved_nil hm x)
    writerFrame := fun w hw _ => by simp [GState.writers, hp] at hw
    callMarks := rfl
    pend_eq := .inr (.inl hst)
    pendFrame := fun op hop => by rw [hp] at hop; cases hop }

/-- The transcript: the inner step a stutter (`(tV₁, trd₁)`), the
call's drop of `0x80` then `-2` to `-1`. -/
def clog : ApplyPhaseLog := [([], (tV₁, trd₁)), ([(tV₁, trd₁)], (tV₂', trd₂'))]

def cObs : ApplyObsI ApplyPhaseLog := .scalar ⟨[], clog, (tV₂', trd₂')⟩ []

theorem cApplyS (E : RuntimeEnv A) :
    ApplyAuxI relSpecIs (ApplyPhaseS A E) 1 (box 0) [0x40, 0x80] (tV, trd) cObs (.ok (box 0, tV₂', trd₂')) :=
  .scalar (box_isScalar 0) ⟨[.dec 0x40, .dec 0x80], (tV₂', trd₂'), rfl, rfl, by simp [clog],
    .cons tdec₁ (.cons tdec₂' (.nil _)), fun _ _ _ h => by cases h⟩

/-- The inner policy: a stutter before the second drop. -/
def cBi : ApplyStepPolicy := fun op k g => op = .scalar [0x40, 0x80] ∧ k = 1 ∧ g = [(tV₁, trd₁)]

/-- The continuation: `0x80` at `-1`. -/
def cP : Nat → RunState → Prop := fun _ u => u.g.V.heap 0x80 = some sO₁

/-- `0x80` at `-2`, dropped, is at `-1`. -/
theorem tdec₂'_at {t : ApplySnap} (h : DecRef 0x80 tV₁ trd₁ (.ok t)) : t.1.heap 0x80 = some sO₁ := by
  obtain ⟨o, ho, h⟩ := h
  rw [show tV₁.heap 0x80 = some sO from rfl] at ho
  cases ho
  rw [show decRef sO.1.rc = some (-1) by decide] at h
  dsimp only at h
  rw [iteF (by decide)] at h
  obtain ⟨o, ho, hst, -⟩ := h
  rw [hst]
  rw [show tV₁.heap 0x80 = some sO from rfl] at ho
  cases ho
  rfl

/-- **Its domain**: the second drop's `DropDom` at every state the
stutter can leave, whatever records it opens. -/
theorem cDom (E : RuntimeEnv A) :
    ApplyDomS A [] tQ tQ thf relSpecIs E (fun _ es => es = []) cBi cP 1 ts (box 0) [0x40, 0x80] := by
  intro es s hB htr _
  subst hB; cases htr
  rw [iteT (box_isScalar 0)]
  intro ps hps
  have hps' : ps = [.dec 0x40, .dec 0x80] := by
    simp only [ApplyPhaseProg, Option.some.injEq] at hps
    rw [← hps]; rfl
  subst hps'
  intro g e hg htr _ t _
  simp only at hg
  subst hg; cases htr
  refine ⟨⟨fun c hc => absurd hc (no_exhaust (o := sO) rfl (by decide) c), fun _ _ hx => hx.elim⟩,
    fun u' _ _ g e hg htr _ t ht => ?_⟩
  obtain ⟨-, -, rfl⟩ := hg
  cases htr with
  | cons _ hV hrd hn =>
    cases hn
    rw [ApplyPrimI, hV, hrd] at ht
    refine ⟨⟨fun c hc => ?_, fun _ _ hx => hx.elim⟩, fun u'' hpost _ _ es u hB htr => ?_⟩
    · rw [hV] at hc
      exact absurd hc (no_exhaust (o := sO) rfl (by decide) c)
    · subst hB; cases htr
      obtain ⟨L₂, -, rfl⟩ := hpost
      exact tdec₂'_at ht

/-- The ledger after the call's drop of `0x40` has no pending increment. -/
theorem skips_noInc {L₂ : List InFlight} (h : DropSkips tV.heap tV₁.heap 0x40 L₂) (q : Nat) :
    ([] ++ L₂).count (InFlight.incPending q) = 0 := by
  rw [List.nil_append, List.count_eq_zero]
  intro hx
  rcases h with ⟨o, o', -, -, rfl⟩ | ⟨F, -, hs, -⟩
  · split at hx <;> simp at hx
  · obtain ⟨c, hc⟩ := hs _ hx
    cases hc

/-- **The transcript realized**: the stutter is the other thread's
`relCheck` of `0x80` at the state the call's drop of `0x40` leaves, the
record left open. -/
theorem cEnv : ApplyEnvStepsS A [] tQ tQ thf (fun _ es => es = []) cBi ts (box 0) [0x40, 0x80] cObs := by
  refine ⟨rfl, ts, .nil _, fun _ _ ps hps => ?_⟩
  have hps' : ps = [.dec 0x40, .dec 0x80] := by
    simp only [ApplyPhaseProg, Option.some.injEq] at hps
    rw [← hps]; rfl
  subst hps'
  refine ⟨rfl, fun _ u' hpost hr => ?_⟩
  obtain ⟨-, hl, -, -⟩ := hr
  obtain ⟨L₂, hL₂, rfl⟩ := hpost
  have hst := relCheck_other (Q := tQ) (hf := thf) (t := 1) (a := 0x80) (o := sO) rfl rfl rfl
    (by decide) (by simp [ts]) rfl
    (hl.countWordAt rfl (by
      rintro (h | h)
      · simp [ts] at h
      · exact h (.root (.inl (show 0 < heldOf tmineL 0x80 - single 0x40 0x80 + 0 by decide)))))
    (by decide) (by decide) fun q => by
      show heldOf tmineL q - single 0x40 q + 0 + single 0x80 q + ([] ++ L₂).count (InFlight.incPending q) ≤
        heldOf theldL q - single 0x40 q
      rw [skips_noInc hL₂ q]
      by_cases e1 : q = 0x40
      · subst e1; decide
      by_cases e2 : q = 0x80
      · subst e2; decide
      · rw [xheldOf_keys (by decide) (by simp [e1, e2]), xheldOf_keys (by decide) (by simp [e1, e2])]
        simp [single, e2]
  exact ⟨⟨rfl, rfl, rfl⟩, _, .cons hst rfl rfl (.nil _), fun _ u'' _ _ => ⟨rfl, u'', .nil _, trivial⟩⟩

/-- **The application as one run of the caller's** (`ApplyAuxI.nestRunS₁`):
its end view, bytes and call idleness. The run's statement does not
expose the record; that it stays open across the call's drop is
`cRecord`'s, at the walk. -/
theorem cApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] tQ tQ thf c₀ p₀ u₀ u₁ ∧
        ∀ q, ts.mine q - argRefs [box 0, 0x40, 0x80] q ≤ u₁.mine q) (OtherStep A [] tQ thf) c p ts u ∧
      u.g.V = tV₂' ∧ u.g.rd = trd₂' ∧ u.g.CallIdle ∧ u.g.V.heap 0x80 = some sO₁ := by
  obtain ⟨c, p, u, hr, hV, hrd, -, -, hi, hP⟩ :=
    ApplyAuxI.nestRunS₁ (Ψ := []) (fun _ h => h) (fun _ h _ => h.elim) (fun _ _ _ _ _ h => nomatch h.1)
      (fun _ _ _ _ _ h => nomatch h.1) (cApplyS E) ts rfl rfl (cDom E) cEnv tdisc tlaid ttoks
      (GState.callIdle_nil rfl) fun q => by
        by_cases e1 : q = 0x40
        · subst e1; decide
        by_cases e2 : q = 0x80
        · subst e2; decide
        unfold argRefs
        split
        · exact Nat.zero_le _
        · rename_i hq
          have h0 : q ≠ box 0 := fun h => hq (h ▸ box_isScalar 0)
          rw [List.count_eq_zero.mpr (by simp [h0, e1, e2])]
          exact Nat.zero_le _
  exact ⟨c, p, u, hr, hV, hrd, hi, hP⟩

/-- **After the call's drop, the record still open**: the call's drop
keeps the operations in flight (`ApplyPrimPost`), and at `-1` the
commit's count premise fails while the abort closes the record. -/
theorem cAfter {e u : RunState} {t : ApplySnap} (hp : e.g.pend = [.release 1 0x80])
    (hpost : ApplyPrimPost (.dec 0x80) e t u) (hV : t.1 = tV₂') :
    u.g.pend = [.release 1 0x80] ∧
      (¬ ∃ o, u.g.V.heap 0x80 = some o ∧ Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1) ∧
      PendStep A (fun _ => 0) (fun _ => 0) u.g { u.g with pend := [] } := by
  obtain ⟨L₂, -, rfl⟩ := hpost
  have hu : t.1.heap 0x80 = some sO₁ := by rw [hV]; rfl
  refine ⟨hp, fun ⟨o, ho, _, h⟩ => ?_, .relAbort (t := 1) (a := 0x80) (by simp [hp])
    (fun o ho h => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp [hp])⟩
  · change t.1.heap 0x80 = some o at ho
    rw [hu] at ho; cases ho; exact absurd h (by decide)
  · change t.1.heap 0x80 = some o at ho
    rw [hu] at ho; cases ho; exact absurd h.2 (by decide)

/-- **The record survives the call's drop, at the walk**: at the state
`cEnv`'s realized stutter leaves (`relCheck_other`'s, from any state
`u'` the first drop leaves: `u'` with the record of thread 1's release
of `0x80` open), every state the call's drop of `0x80` can leave
(`ApplyPrimPost`) still holds the record, where the commit's count
premise fails and the abort closes it. -/
theorem cRecord {u' u : RunState} {t : ApplySnap}
    (hpost : ApplyPrimPost (.dec 0x80) ⟨{ u'.g with pend := [.release 1 0x80] }, u'.mine, u'.mineTok,
      u'.hfTok, u'.callWin⟩ t u) (hV : t.1 = tV₂') :
    u.g.pend = [.release 1 0x80] ∧
      (¬ ∃ o, u.g.V.heap 0x80 = some o ∧ Layout.rcStuckSt < o.1.rc ∧ o.1.rc < -1) ∧
      PendStep A (fun _ => 0) (fun _ => 0) u.g { u.g with pend := [] } :=
  cAfter rfl hpost hV

/-! ## An exclusive decision stays exclusive

From `xs` (`ApplyI.lean`: the exclusive closure `eC` held by the call),
every realization of other threads' steps keeps `eC` exclusive, so the
saturated arm's operations decided at the phase's start (`eC` freed)
are the runtime's at its read (`ApplyPhaseProg.decision_stable`). -/

theorem xDecision {g : ApplyGap} {e : RunState} (h : ApplyGapTrace A [] ApplyI.xQ ApplyI.xhf ApplyI.xs g e) :
    ApplyPhaseProg (.exact 0x40) (e.g.V, e.g.rd) = some [.free 0x40] := by
  obtain ⟨⟨c, p, hr⟩, -⟩ := h.facts ApplyI.xdisc ApplyI.xlaid ApplyI.xtoks (GState.callIdle_nil rfl)
  obtain ⟨hdr', ho', hiff⟩ := ApplyPhaseProg.decision_stable hr (fun _ _ _ _ h => h.elim) ApplyI.xdisc
    (by decide) (show ApplyI.xs.g.V.heap 0x40 = some (OwnNest.eHdr, .closure 0x1000 1 []) from rfl)
  simp only [ApplyPhaseProg, ho', ApplyReleaseProg]
  rw [iteT (hiff.mpr rfl)]

/-! ## Another thread's allocation while `fix_args`'s block is pending

`fix_args` of `fC` (`ApplyI.lean`'s `fs`, shared at `-3`) to `box 0`,
its block at `0x100`, one operation per C statement: the grant, the
header's six stores, the release of `fC` (no capture, then
`lean_dec_ref`), the new argument's store, the adoption. Another
thread's allocation of `(0x200, 16)` lands before the release (a view
with both blocks pending): the block is still adopted with the
closure's bytes, and the other allocation is still there. -/

theorem fFresh (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) : fV.FreshBlock E fP.extent 0x100 := by
  have ho : fV.heap 0x40 = some (rHdr, .closure 0x1000 2 []) := rfl
  rw [show fP.extent = 32 by decide]
  refine ⟨by decide, hE, by decide, ?_, by simp [fV], ?_⟩
  · intro a o h
    by_cases ha : a = 0x40
    · subst ha; rw [ho] at h; cases h; decide
    · simp only [fV, fl, LeanHeap.ofList, List.lookup] at h
      split at h
      · simp_all
      · cases h
  · intro b hb; simp only [fV, List.mem_singleton] at hb; subst hb; decide

/-- The block's bytes after the grant: `m_cs_sz` zeroed, the rest
`frd`'s. -/
def ra₀ : ByteReader := writeBytes frd (0x100 + Layout.offCsSz) (leBytes 2 objectCsSz)

/-- After each of the header's six stores, in `fix_args`'s order. -/
def ra₁ : ByteReader := writeBytes ra₀ (0x100 + Layout.offRc) (rcBytes 1)
def ra₂ : ByteReader := writeBytes ra₁ (0x100 + Layout.offTag) [UInt8.ofNat Layout.tagClosure]
def ra₃ : ByteReader := writeBytes ra₂ (0x100 + Layout.offOther) [UInt8.ofNat 0]
def ra₄ : ByteReader := writeBytes ra₃ (0x100 + Layout.offFun) (leBytes 8 0x1000)
def ra₅ : ByteReader := writeBytes ra₄ (0x100 + Layout.offArity) (leBytes 2 2)
def ra₆ : ByteReader := writeBytes ra₅ (0x100 + Layout.offNumFixed) (leBytes 2 1)

/-- After the release of `fC` (`-3` to `-2`). -/
def ra₇ : ByteReader := writeBytes ra₆ 0x40 (rcBytes (-2))

/-- After the store of the new argument `box 0` into its slot. -/
def ra₈ : ByteReader := writeBytes ra₇ (0x100 + Layout.closureObjsOff + 8 * 0) (leBytes 8 (box 0))

/-- After the grant. -/
def aV₁ : AllocView := { fV with pending := (0x100, fP.extent) :: fV.pending }

/-- After the other thread's allocation. -/
def aVg : AllocView := { aV₁ with pending := (0x200, 16) :: aV₁.pending }

/-- After the release of `fC` (`-2`). -/
def aV₃ : AllocView := { aVg with heap := aVg.heap.setRc 0x40 (-2) }

/-- After the adoption. -/
def aV₅ : AllocView := aV₃.publish 0x100 fP

/-- The phase's log: the grant, the header's six stores, the release
(`fC` shared: no capture to increment, then `lean_dec_ref`) after the
other thread's allocation, the new argument's store, the adoption. -/
def alog : ApplyPhaseLog :=
  [([], (aV₁, ra₀)), ([], (aV₁, ra₁)), ([], (aV₁, ra₂)), ([], (aV₁, ra₃)), ([], (aV₁, ra₄)),
    ([], (aV₁, ra₅)), ([], (aV₁, ra₆)), ([(aVg, ra₆)], (aV₃, ra₇)), ([], (aV₃, ra₈)),
    ([], (aV₅, ra₈))]

/-- **`fix_args` with another thread's allocation inside it**, one
operation per C statement: the grant zeroes only `m_cs_sz`, each store
writes its bytes (none stutters), the other thread's allocation lands
after the header's stores and before `lean_dec_ref(fC)`, when the new
argument's slot is not yet written; the block is adopted with the
closure's bytes, and the other allocation is still pending. -/
theorem allocS (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) :
    ApplyPhaseS A E (.under 0x40 [box 0] 0x100) (fV, frd) alog (.ok (aV₅, ra₈)) ∧
      ra₀ 0x100 = none ∧ ra₆ (0x100 + Layout.closureObjsOff) = none ∧
      aV₅.heap 0x100 = some fP ∧ (0x200, 16) ∈ aV₅.pending := by
  have he : fP.extent = 32 := by decide
  have hobj : ObjAt A ra₈ 0x100 fP := by decide
  have hdec : DecRef 0x40 aVg ra₆ (.ok (aV₃, ra₇)) :=
    ⟨fC, rfl, by
      rw [show decRef fC.1.rc = some (-2) by decide]
      exact (iteF (by decide)).mpr ⟨fC, rfl, rfl, fun x hx => writeBytes_writesOnly ra₆ 0x40 (rcBytes (-2)) x
          (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩
  refine ⟨⟨_, _, rfl, rfl, by simp [alog], ?_, fun _ _ _ h => by cases h⟩, by decide, by decide, by decide,
    by decide⟩
  refine .cons (g := []) ⟨fFresh E hE, by decide, rfl, ?_, writeBytes_bytesAt _ _ _⟩ ?_
  · show WritesOnly frd ra₀ 0x100 fP.extent
    rw [he]; exact fun x hx => writeBytes_writesOnly frd _ _ x (by
      simp only [leBytes_length, Layout.offCsSz] at hx ⊢; omega)
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl⟩ ?_
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl⟩ ?_
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl⟩ ?_
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl⟩ ?_
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl⟩ ?_
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl⟩ ?_
  refine .cons (g := [(aVg, ra₆)]) hdec ?_
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl⟩ ?_
  refine .cons (g := []) ⟨by decide, by decide, hobj, ZeroPadded.of_not_ctor fun _ _ h => by
    simp [fixArgsObj] at h, rfl⟩ (.nil _)

/-- The call's state at the other thread's allocation: the block granted
and its header stored, pending as the call's raw block (its token). -/
def aS₁ : RunState :=
  ⟨⟨aV₁, ra₆, rheld, [], [], [], [(0x100, 32)], [], [], []⟩, rmine, fun b => b = (0x100, 32),
    fun _ => False, none⟩

/-- After the other thread's `mi_malloc` of `(0x200, 16)`. -/
def aS₂ : RunState :=
  ⟨⟨aVg, ra₆, rheld, [], [], [], [(0x200, 16), (0x100, 32)], [], [], []⟩, rmine,
    fun b => b = (0x100, 32), fun _ => False, none⟩

/-- **The gap is another thread's step** (`AllocStep.otherStep`): from
the state with the call's block pending and its header stored, the
other thread's allocation, its block apart from the call's, the call's
block and bytes untouched; the gap's snapshot is `aS₂`'s. -/
theorem aOther : OtherStep A [] rQ rhf (fun _ => 0) (fun _ => 0) aS₁ aS₂ ∧
    (aS₁.g.V, aS₁.g.rd) = (aV₁, ra₆) ∧ (aS₂.g.V, aS₂.g.rd) = (aVg, ra₆) := by
  have ho : fV.heap 0x40 = some (rHdr, .closure 0x1000 2 []) := rfl
  have hal : AllocStep A (fun _ => 0) (fun _ => 0) aS₁.g aS₂.g := by
    refine .alloc (p := 0x200) (n := 16) (by decide) (by decide) ⟨fun a o h => ?_, by decide, by decide⟩
      rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
    change fV.heap a = some o at h
    by_cases ha : a = 0x40
    · subst ha; rw [ho] at h; cases h; decide
    · simp only [fV, fl, LeanHeap.ofList, List.lookup] at h
      split at h
      · simp_all
      · cases h
  have hb : ∀ q, aS₁.mine q + rhf q ≤ aS₁.g.held q := fun q => by
    by_cases e : q = 0x40
    · subst e; decide
    · show heldOf [(0x40, 1)] q + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, 3)] q
      rw [heldOf_one 1 e, heldOf_one 3 e] <;> omega
  refine ⟨hal.otherStep fdisc.inv (GState.not_byteChanged rfl) (fun q => ?_) (fun q => ?_) rfl rfl rfl
    (fun b hb' => ?_) rfl (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (.of_nil rfl fun _ _ => rfl), rfl, rfl⟩
  · rw [GState.markHeld_nil rfl]; have := hb q; omega
  · rw [GState.markHeld_nil rfl, GState.pendHeld_nil rfl]
    have := hb q
    have hL : aS₁.g.L.count (.incPending q) = 0 := rfl
    omega
  · rcases hb' with rfl | h
    · exact ⟨by decide, by decide, fun _ _ _ => rfl⟩
    · exact h.elim

/-- `aOther` from any state with `aS₁`'s global state, references and
held-for-frame tokens, whose own tokens are at most the call's block:
the same step, the token sets kept. -/
theorem aOther_at {u : RunState} (hg : u.g = aS₁.g) (hm : u.mine = aS₁.mine)
    (ht : ∀ b, u.mineTok b → b = (0x100, 32)) (hh : u.hfTok = aS₁.hfTok) :
    OtherStep A [] rQ rhf (fun _ => 0) (fun _ => 0) u ⟨aS₂.g, u.mine, u.mineTok, u.hfTok, u.callWin⟩ := by
  obtain ⟨g, m, t, h, cw⟩ := u
  simp only at hg hm hh ht ⊢
  subst hg hm hh
  have ho : fV.heap 0x40 = some (rHdr, .closure 0x1000 2 []) := rfl
  have hal : AllocStep A (fun _ => 0) (fun _ => 0) aS₁.g aS₂.g := by
    refine .alloc (p := 0x200) (n := 16) (by decide) (by decide) ⟨fun a o h => ?_, by decide, by decide⟩
      rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
    change fV.heap a = some o at h
    by_cases ha : a = 0x40
    · subst ha; rw [ho] at h; cases h; decide
    · simp only [fV, fl, LeanHeap.ofList, List.lookup] at h
      split at h
      · simp_all
      · cases h
  have hb : ∀ q, aS₁.mine q + rhf q ≤ aS₁.g.held q := fun q => by
    by_cases e : q = 0x40
    · subst e; decide
    · show heldOf [(0x40, 1)] q + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, 3)] q
      rw [heldOf_one 1 e, heldOf_one 3 e] <;> omega
  refine hal.otherStep (s := ⟨aS₁.g, aS₁.mine, t, aS₁.hfTok, cw⟩) (s' := ⟨aS₂.g, aS₁.mine, t, aS₁.hfTok, cw⟩)
    fdisc.inv (GState.not_byteChanged rfl) (fun q => ?_) (fun q => ?_) rfl rfl rfl
    (fun b hb' => ?_) rfl (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) (.of_nil rfl fun _ _ => rfl)
  · dsimp only; rw [GState.markHeld_nil rfl]; have := hb q; omega
  · dsimp only; rw [GState.markHeld_nil rfl, GState.pendHeld_nil rfl]
    have := hb q
    have hL : aS₁.g.L.count (.incPending q) = 0 := rfl
    omega
  · rcases hb' with hb' | h
    · obtain rfl := ht b hb'
      dsimp only
      exact ⟨by decide, by decide, fun _ _ _ => rfl⟩
    · exact h.elim

theorem aProg (r : Nat) : ApplyPhaseProg (.under 0x40 [box 0] r) (fV, frd) =
    some (fixArgsProg 0x40 r false 0x1000 2 [] [box 0]) := rfl

/-- The inner policy: the other thread's allocation before `fix_args`'s
release of `fC` (operation 7), and nothing else. -/
def aBi : ApplyStepPolicy := fun op k g =>
  op = .under 0x40 [box 0] 0x100 ∧ g = if k = 7 then [(aVg, ra₆)] else []

/-- **The allocation realized along the walk**: the grant and the
header's stores from `fs`, the other thread's allocation from the state
they leave (`aOther_at`), then the release, the new argument's store and
the adoption. -/
theorem aEnv {K : RunState → Prop} (hK : ∀ u, K u) :
    ∀ ps, ApplyPhaseProg (.under 0x40 [box 0] 0x100) (fs.g.V, fs.g.rd) = some ps →
    ApplyPhaseEnv A [] rQ rhf aBi (.under 0x40 [box 0] 0x100) 0 ps alog fs K := by
  intro ps hps
  obtain rfl := Option.some.inj ((aProg 0x100).symm.trans hps)
  refine ⟨rfl, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .cons (aOther_at rfl rfl (fun b h => ?_) rfl) rfl rfl (.nil _),
    fun _ _ h _ => ?_⟩
  · exact (List.mem_singleton.mp
      (show b ∈ [((0x100 : Nat), (fixArgsObj 0x1000 2 ([] ++ [box 0])).extent)] from h.2)).trans
      (by decide)
  obtain ⟨_, -, rfl⟩ := h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  refine ⟨⟨rfl, rfl⟩, _, .nil _, fun _ _ h _ => ?_⟩
  subst h
  exact hK _

/-- **Its domain**, at any block `r`: at another block than `0x100` the
policy admits no gap after the grant, not even an empty one, so the
obligations after the grant are vacuous there; at `0x100`, the
release's `DropDom` after
the other thread's allocation (`fC` at `-3`: nothing exhausted, no
protected object of a positive count touched), nothing at the grant,
the stores and the adoption. -/
theorem aDom (E : RuntimeEnv A) (r : Nat) {K : RunState → Prop} (hK : ∀ u, K u) :
    ∀ ps, ApplyPhaseProg (.under 0x40 [box 0] r) (fs.g.V, fs.g.rd) = some ps →
    ApplyPhaseDom A [] rQ rQ rhf E aBi (.under 0x40 [box 0] r) 0 ps fs K := by
  intro ps hps
  obtain rfl := Option.some.inj ((aProg r).symm.trans hps)
  intro g e hg htr _ t _
  simp only at hg; subst hg; cases htr
  refine ⟨trivial, fun _ _ _ => ?_⟩
  intro g e hg htr _ t _
  simp only [aBi, ApplyPhaseOp.policyView] at hg
  obtain ⟨hr, rfl⟩ := hg
  cases hr
  cases htr
  refine ⟨trivial, fun _ _ _ => ?_⟩
  iterate 5
    intro g e hg htr _ t _
    simp only [aBi, ApplyPhaseOp.policyView] at hg
    obtain ⟨-, rfl⟩ := hg
    cases htr
    refine ⟨trivial, fun _ _ _ => ?_⟩
  intro g e hg htr _ t _
  simp only [aBi, ApplyPhaseOp.policyView, ↓reduceIte] at hg
  obtain ⟨-, rfl⟩ := hg
  cases htr with
  | cons _ hV _ hn =>
    cases hn
    refine ⟨?_, fun _ _ _ => ?_⟩
    · show DropDom rQ _ 0x40
      rw [DropDom, hV]
      refine ⟨fun c hc => absurd hc (no_exhaust (o := fC) rfl (by decide) c), fun x ox hx ho hpos => ?_⟩
      subst hx
      rw [show aVg.heap 0x40 = some fC from rfl] at ho
      cases ho
      exact absurd hpos (by decide)
    iterate 2
      intro g e hg htr _ t _
      simp only [aBi, ApplyPhaseOp.policyView] at hg
      obtain ⟨-, rfl⟩ := hg
      cases htr
      refine ⟨trivial, fun _ _ _ => ?_⟩
    exact fun _ => hK _

/-- **`fix_args` with the other thread's allocation inside it, as one
run of the caller's** (`ApplyPhaseS.underRun`): from `fs`, to `allocS`'s
end, the block adopted with the closure's bytes and the other allocation
still pending, the call holding the new closure for `fC`. -/
theorem aRun (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) : ∃ (c c' : Nat → Nat) (w : RunState),
    GRun (fun c p s s' => OwnStepM A [] rQ rQ rhf c p s s' ∧ ∀ q, 0 ≤ s'.mine q)
      (OtherStep A [] rQ rhf) c c' fs w ∧
    w.g.V = aV₅ ∧ w.g.rd = ra₈ ∧ w.g.V.heap 0x100 = some fP ∧ (0x200, 16) ∈ w.g.V.pending ∧
    ∀ q, w.mine q = fs.mine q + single 0x100 q - single 0x40 q - argRefs [box 0] q := by
  obtain ⟨hph, -, -, hP, hpend⟩ := allocS E hE
  obtain ⟨c, c', w, hrun, hw, -, hm, -, -, -, -⟩ :=
    ApplyPhaseS.underRun (A := A) (Ψ := []) (Q₀ := rQ) (B := fun _ => 0) (fun _ h => h)
      (fun _ h h' => absurd h h') (s := fs) ⟨fdisc, flaid, ftoks, GState.callIdle_nil rfl⟩
      (show fs.g.V.heap 0x40 = some (rHdr, .closure 0x1000 2 []) from rfl) hph (aEnv (K := fun _ => True)
        fun _ => trivial) (aDom E 0x100 (K := fun _ => True) fun _ => trivial)
      (fun q => by
        rw [argRefs_box0_zero]
        simp only [fs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e])
      (fun _ => Nat.zero_le _) (by unfold Packable; decide)
  have hV : w.g.V = aV₅ := congrArg Prod.fst hw
  exact ⟨c, c', w, hrun, hV, congrArg Prod.snd hw, by rw [hV]; exact hP, by rw [hV]; exact hpend, hm⟩

/-- No code is called: `fix_args` returns the closure. -/
def aSpecs : CodeSpecs := fun _ => none

def aObs : ApplyObsI ApplyPhaseLog := .under ⟨[], alog, (aV₅, ra₈)⟩ 0x100 []

/-- **`lean_apply_1(fC, box 0)` with the other thread's allocation inside
`fix_args`**: the application returns the closure at `0x100`. -/
theorem aApplyS (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) :
    ApplyAuxI aSpecs (ApplyPhaseS A E) 1 0x40 [box 0] (fV, frd) aObs (.ok (0x100, aV₅, ra₈)) :=
  .under (d := ⟨0x1000, 2, []⟩) (by decide) rfl (by decide) (allocS E hE).1

theorem aSteps_len {E : RuntimeEnv A} {p₁ p₂ : ApplyPrim} {ps : List ApplyPrim} {s t : ApplySnap}
    {log : ApplyPhaseLog} (h : ApplyStepsI A E (p₁ :: p₂ :: ps) s log t) : 1 < log.length := by
  cases h with
  | cons _ h => cases h with
    | cons _ _ => simp

/-- **Its domain**: the grant's block packable on every realized
successful `fix_args` (the policy admits a step inside it only at
`0x100`), the phase's domain (`aDom`) at every packable block, and no
continuation. -/
theorem aDomS (E : RuntimeEnv A) :
    ApplyDomS A [] rQ rQ rhf aSpecs E (fun _ es => es = []) aBi (fun _ _ => True) 1 fs 0x40 [box 0] := by
  intro es s hB htr _
  subst hB; cases htr
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show fs.g.V.heap 0x40 = some (rHdr, .closure 0x1000 2 []) from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 2 [box 0].length = .under by decide]
  refine ⟨fun r log t _ hph hBi _ => ?_, fun r _ => aDom E r fun _ _ _ _ _ => trivial⟩
  obtain ⟨ps, t', hp, -, -, hst, -⟩ := hph
  obtain rfl := Option.some.inj ((aProg r).symm.trans hp)
  have h1 := aSteps_len hst
  obtain ⟨hr, -⟩ := hBi 1 h1 Nat.one_pos
  cases hr
  unfold Packable; decide

/-- **The transcript realized**: no step at the boundaries, the policy
admitting the transcript's inner steps, and the phase realized along
the walk (`aEnv`). -/
theorem aEnvS : ApplyEnvStepsS A [] rQ rQ rhf (fun _ es => es = []) aBi fs 0x40 [box 0] aObs := by
  refine ⟨rfl, fs, .nil _, fun i hi h0 => ?_, fun _ _ => aEnv fun u => ⟨rfl, u, .nil _, trivial⟩⟩
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    simp only [alog, List.length_cons, List.length_nil] at hi; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **The application as one run of the caller's** (`ApplyAuxI.nestRunS`,
with a step inside `fix_args`): from `fs`, to `allocS`'s end, the closure
at `0x100` returned with the other allocation still pending. -/
theorem aApplyS_run (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] rQ rQ rhf c₀ p₀ u₀ u₁ ∧
        ∀ q, fs.mine q - argRefs [0x40, box 0] q ≤ u₁.mine q) (OtherStep A [] rQ rhf) c p fs u ∧
      u.g.V = aV₅ ∧ u.g.rd = ra₈ ∧
      (∀ q, u.mine q + argRefs [0x40, box 0] q = fs.mine q + resultRefs 0x100 q) ∧
      u.g.CallIdle ∧ u.g.V.heap 0x100 = some fP ∧ (0x200, 16) ∈ u.g.V.pending := by
  obtain ⟨-, -, -, hP, hpend⟩ := allocS E hE
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, -⟩ :=
    ApplyAuxI.nestRunS (Ψ := []) (fun _ h => h) (fun _ h h' => absurd h h') (aApplyS E hE) fs rfl rfl
      (aDomS E) aEnvS fdisc flaid ftoks (GState.callIdle_nil rfl) fun q => by
        rw [argRefs_cons_obj (by decide), argRefs_box0_zero]
        simp only [fs, rmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e]
  exact ⟨c, p, u, hr, hV, hrd, hm, hi, by rw [hV]; exact hP, by rw [hV]; exact hpend⟩

/-! ## Inside a saturated shared release

`lean_apply_1(kF, box 0)` from `ks`: `kF` (`0x80`, at `-2`, held by the
call and another thread) the closure of `constSpec` (`Closure.lean`:
`fun () => w`) capturing `w` (`0x40`, at `-1`, its one reference `kF`'s
edge). The saturated arm's release of the shared `kF` is `lean_inc` of
`w`, then `lean_dec_ref(kF)`; another thread releases `kF` between them,
so the call's drop frees `kF` (its edge to `w` dropped), and the code
returns `w`. -/

def kSpecs : CodeSpecs := fun fn => if fn = 0x4000 then some constSpec else none

def kF : Obj := (⟨-2, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40])

def kF₁ : Obj := (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40])

def kl : List (Nat × Obj) := [(0x40, sO₁), (0x80, kF)]

def kV : AllocView := ⟨.ofList kl, [], [(0x40, 8), (0x80, 32)]⟩

def krd : ByteReader := readerOf kl

def kheldL : List (Nat × Nat) := [(0x80, 2)]

def kmineL : List (Nat × Nat) := [(0x80, 1)]

def ks : RunState :=
  ⟨⟨kV, krd, heldOf kheldL, [], [], [], [], [], [], []⟩, heldOf kmineL, fun _ => False, fun _ => False, none⟩

theorem kwf : kV.WF A krd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ kV.blocks, ((LeanHeap.ofList kl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ kl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList kl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [kV] at hq

theorem kle (q : Nat) : ks.mine q + thf q ≤ ks.g.held q := by
  by_cases h : q ∈ [0x40, 0x80]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · show heldOf kmineL q + 0 ≤ heldOf kheldL q
    rw [xheldOf_keys (by decide) h]; exact Nat.zero_le _

theorem kdisc : Discipline tQ thf ks where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv kV (heldOf kheldL) [] [] from
    ⟨globalCount_of_check (l := kl) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_allShared kl
  markHeld_le := RunState.markHeld_le_of_nil rfl kle
  committed := RunState.committed_of_nil rfl kle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList kl
  present _ ha := ha.elim
  notDeleting _ _ h := by cases h
  retained _ _ ha _ _ := ha.elim
  owned _ _ ha _ _ := ha.elim
  staleSource _ _ h := absurd h (by simp [ks])
  pendingEdge := .of_nil (by simp [ks]) fun _ _ => by simp [ks]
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

theorem klaid : ks.Laid A thf := kwf.laid.laidOff

theorem ktoks : ks.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ks, kV] at hb

/-- After the call's `lean_inc` of `w` (`-2`). -/
def kV₁ : AllocView := { kV with heap := kV.heap.setRc 0x40 (-2) }

def krd₁ : ByteReader := writeBytes krd 0x40 (rcBytes (-2))

/-- After the other thread's release of `kF` (`-1`). -/
def kVo : AllocView := { kV₁ with heap := kV₁.heap.setRc 0x80 (-1) }

def krdo : ByteReader := writeBytes krd₁ 0x80 (rcBytes (-1))

/-- After the call's drop of `kF`, which frees it, `w` back at `-1`. -/
def kH₂ : LeanHeap := fun c => if c = 0x80 then none else (kVo.heap.setRc 0x40 (-1)) c

def kV₂ : AllocView := { kVo with heap := kH₂, blocks := kVo.blocks.filter fun b => b.1 ∉ [0x80] }

def krd₂ : ByteReader := writeBytes krdo 0x40 (rcBytes (-1))

theorem kVo_heap {c : Nat} {o : Obj} (h : kVo.heap c = some o) :
    c = 0x40 ∧ o = sO ∨ c = 0x80 ∧ o = kF₁ := by
  by_cases e1 : c = 0x40
  · subst e1
    rw [show kVo.heap 0x40 = some sO from rfl] at h
    cases h; exact .inl ⟨rfl, rfl⟩
  by_cases e2 : c = 0x80
  · subst e2
    rw [show kVo.heap 0x80 = some kF₁ from rfl] at h
    cases h; exact .inr ⟨rfl, rfl⟩
  have b1 : (c == 0x40) = false := beq_false_of_ne e1
  have b2 : (c == 0x80) = false := beq_false_of_ne e2
  simp [kVo, kV₁, kV, LeanHeap.setRc, LeanHeap.ofList, kl, e1, e2, List.lookup, b1, b2] at h

theorem kinc : IncRefN 0x40 1 kV krd (.ok (kV₁, krd₁)) :=
  ⟨sO₁, rfl, rfl, fun x hx => writeBytes_writesOnly krd 0x40 (rcBytes (-2)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem krel : DecRefLive 0x80 kV₁ krd₁ (.ok (kVo, krdo)) :=
  ⟨kF, -1, rfl, by decide, kF, rfl, rfl,
    fun x hx => writeBytes_writesOnly krd₁ 0x80 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

/-- `kF`'s deletion at `-1`: `w`'s count loses `kF`'s edge. -/
theorem kdel : Deletion kVo.heap 0x80 [0x80] kH₂ where
  nodup := by decide
  head := rfl
  lifo := ⟨2, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨kF₁, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    rcases kVo_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨-1, by decide, by decide⟩
    · exact absurd (List.mem_singleton_self _) hcF
  absent c hc := by
    show (if c = 0x80 then none else (kVo.heap.setRc 0x40 (-1)) c) = none
    split
    · rfl
    · unfold LeanHeap.setRc
      split
      · rename_i h; subst h; rw [hc]; rfl
      · exact hc

theorem kdec : DecRef 0x80 kVo krdo (.ok (kV₂, krd₂)) :=
  ⟨kF₁, rfl, by
    rw [show decRef kF₁.1.rc = none by decide]
    refine ⟨[0x80], kH₂, kdel, rfl, fun x _ _ h3 => ?_, fun c o o' hc hc' hne => ?_⟩
    · refine writeBytes_writesOnly krdo 0x40 (rcBytes (-1)) x ?_
      have := h3 0x40 sO sO₁ rfl rfl (by decide)
      simpa [rcBytes] using this
    · rcases kVo_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show kH₂ 0x40 = some sO₁ from rfl] at hc'
        cases hc'
        exact writeBytes_bytesAt _ _ _
      · cases hc'⟩

/-- `kF` at `-1`, dropped, is freed. -/
theorem kdec_free {t : ApplySnap} (h : DecRef 0x80 kVo krdo (.ok t)) : t.1.heap 0x80 = none := by
  obtain ⟨o, ho, h⟩ := h
  rw [show kVo.heap 0x80 = some kF₁ from rfl] at ho
  cases ho
  rw [show decRef kF₁.1.rc = none by decide] at h
  obtain ⟨F, H', hD, hV, -⟩ := h
  rw [hV]
  exact hD.freed _ hD.root_mem

def klog : ApplyPhaseLog := [([], (kV₁, krd₁)), ([(kVo, krdo)], (kV₂, krd₂))]

def kObs : ApplyObsI ApplyPhaseLog :=
  .exact ⟨[], klog, (kV₂, krd₂)⟩ ⟨0x4000, 2, [0x40]⟩ [] (CallObs.toI ⟨[], none⟩) 0x40 (kV₂, krd₂) []

theorem kProg : ApplyPhaseProg (.exact 0x80) (kV, krd) = some [.inc 0x40, .dec 0x80] := rfl

/-- **`lean_apply_1(kF, box 0)` with the other thread's release inside
the shared release**: `kF` freed by the call's drop, `w` returned. -/
theorem kApplyS (E : RuntimeEnv A) :
    ApplyAuxI kSpecs (ApplyPhaseS A E) 1 0x80 [box 0] (kV, krd) kObs (.ok (0x40, kV₂, krd₂)) :=
  .exact (hdr := kF.1) (by decide) rfl (by decide)
    ⟨[.inc 0x40, .dec 0x80], (kV₂, krd₂), kProg, rfl, by simp [klog],
      .cons kinc (.cons kdec (.nil _)), fun _ _ _ h => by cases h⟩
    ⟨constSpec, rfl, trivial, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **No batch saturated round ends there**: with no step at the
boundaries, the batch release leaves `kF` at `-1`, not freed. -/
theorem k_not_batch (E : RuntimeEnv A) (st v : ApplySnap) (d : ApplyTarget) (io : ICallObs) (r r' : Nat)
    {V : AllocView} {rd : ByteReader}
    (h : ApplyAuxI kSpecs (ApplyPhaseB E) 1 0x80 [box 0] (kV, krd) (.exact ⟨[], (), st⟩ d [] io r v [])
      (.ok (r', V, rd))) : V.heap 0x80 ≠ none := by
  obtain ⟨fn, ar, fixed⟩ := d
  cases h with
  | exact _ ho _ hph hcode =>
    rw [show (ApplyGap.endAt [] (kV, krd)).1.heap 0x80 = some kF from rfl] at ho
    cases ho
    obtain ⟨t, ht, hrel⟩ := hph
    cases ht
    obtain ⟨spec, hS, -, hx⟩ := hcode
    simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    obtain ⟨-, -, hv, -⟩ := hx
    show v.1.heap 0x80 ≠ none
    rw [hv]
    obtain ⟨hdr, fn, ar, fixed, ho, hrel⟩ := hrel
    rw [show (ApplyGap.endAt [] (kV, krd)).1.heap 0x80 = some kF from rfl] at ho
    cases ho
    rw [iteF (by decide)] at hrel
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrel
    have h2 : V₂.heap 0x80 = some kF := by rw [hinc.1]; rfl
    obtain ⟨o, ho, hdec⟩ := hdec
    rw [h2] at ho; cases ho
    rw [show decRef kF.1.rc = some (-1) by decide] at hdec
    dsimp only at hdec
    rw [iteF (by decide)] at hdec
    obtain ⟨o, ho, hst, -⟩ := hdec
    show (ApplyGap.endAt [] st).1.heap 0x80 ≠ none
    rw [show ApplyGap.endAt [] st = st from rfl, hst]
    simp [LeanHeap.setRc, ho]

/-- The inner policy: the other thread's release of `kF` before the
release's drop, and nothing else. -/
def kBi : ApplyStepPolicy := fun op k g => op = .exact 0x80 ∧ k = 1 ∧ g = [(kVo, krdo)]

/-- The continuation: `kF` freed, which holds only after the inner step. -/
def kP : Nat → RunState → Prop := fun _ u => u.g.V.heap 0x80 = none

theorem kLegal (E : RuntimeEnv A) (V : AllocView) (rd : ByteReader) :
    constSpec.Legal E [0x40, box 0] V rd := fun obs out hx =>
  match out, hx with
  | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ => by
    obtain ⟨rfl, -⟩ := List.cons.inj h1
    subst h0 h2 h3
    exact ⟨(returnFixed_callPost _ _ _ (box_isScalar 0) (by decide) _ _).sCallPost (obs := ⟨[], none⟩),
      Nat.le_refl 0⟩

/-- **Its domain**: the increment's (nothing: no protected object), the
drop's `DropDom` after the admitted inner step (`kF` alone exhausted),
the code's contract at the release's actual end, and the continuation
(`kF` freed) at every end. -/
theorem kDom (E : RuntimeEnv A) :
    ApplyDomS A [] tQ tQ thf kSpecs E (fun _ es => es = []) kBi kP 1 ks 0x80 [box 0] := by
  intro es s hB htr _
  subst hB; cases htr
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show ks.g.V.heap 0x80 = some kF from rfl] at ho
  cases ho
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  intro ps hps
  obtain rfl := Option.some.inj (kProg.symm.trans hps)
  intro g e hg htr _ t _
  simp only at hg
  subst hg; cases htr
  refine ⟨fun h => h.elim, fun u' _ _ g e hg htr _ t ht => ?_⟩
  obtain ⟨-, -, rfl⟩ := hg
  cases htr with
  | cons _ hV hrd hn =>
    cases hn
    rw [ApplyPrimI, hV, hrd] at ht
    refine ⟨⟨fun c hc oc hoc => ?_, fun _ _ hx => hx.elim⟩, fun u'' hpost _ _ spec hS es e' hB htr' => ?_⟩
    · rw [hV] at hc hoc
      obtain rfl := DropExhausts.eq_root (fun c hc o n ho hn => by
        rcases kVo_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [show (rcKind sO.1.rc).logical = some 2 by decide] at hn
          cases hn; decide
        · exact absurd rfl hc) hc
      rw [show kVo.heap 0x80 = some kF₁ from rfl] at hoc
      cases hoc
      exact ⟨by rw [hV]; show (0x80, kF₁.extent) ∈ kVo.blocks; decide, fun h => absurd rfl h,
        fun _ _ h => by cases h⟩
    · subst hB; cases htr'
      simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
      subst hS
      refine CodeLiftsAt.iLiftsAt (fun _ _ _ _ _ => Iff.rfl) (fun _ h => h) ?_
      intro _ _ _ _ _ _ _ _ _
      refine ⟨kLegal E _ _, fun obs g V₂ rd₂ hx => ?_⟩
      obtain ⟨rfl, -, rfl, rfl⟩ := hx
      refine ⟨⟨[], none⟩, rfl, fun h => absurd rfl h, fun K _ es u hB htr => ?_⟩
      subst hB; cases htr
      obtain ⟨L₂, -, rfl⟩ := hpost
      exact kdec_free ht

/-- **The transcript realized**: no step at the boundaries, the other
thread's release of `kF` a step of theirs at the state the call's
increment of `w` leaves, and the code's observation (no event) a lifted
run with no step. -/
theorem kEnv : ApplyEnvStepsS A [] tQ tQ thf (fun _ es => es = []) kBi ks 0x80 [box 0] kObs := by
  refine ⟨rfl, ks, .nil _, fun _ _ ps hps => ?_⟩
  obtain rfl := Option.some.inj (kProg.symm.trans hps)
  refine ⟨rfl, fun _ u' hpost hr => ?_⟩
  obtain ⟨hd, hl, ht, -⟩ := hr
  subst hpost
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hd hl ht (a := 0x80) (o := kF) (rc' := -1)
    (by rw [GState.markHeld_nil rfl, GState.pendHeld_nil rfl]; decide)
    (GState.not_reserved_nil rfl _) rfl (by decide) (by decide) (.inl (by decide)) krel
  exact ⟨⟨rfl, rfl, rfl⟩, _, .cons hst rfl rfl (.nil _), fun _ u'' _ _ =>
    ⟨rfl, u'', .nil _, fun _ => ⟨_, ILiftTraceP.nil _ _, fun _ => ⟨rfl, _, .nil _, trivial⟩⟩⟩⟩

/-- **The application as one run of the caller's**
(`ApplyAuxI.nestRunS₁`): from `ks`, to `kF` freed, `w` returned. -/
theorem kApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] tQ tQ thf c₀ p₀ u₀ u₁ ∧
        ∀ q, ks.mine q - argRefs [0x80, box 0] q ≤ u₁.mine q) (OtherStep A [] tQ thf) c p ks u ∧
      u.g.V = kV₂ ∧ u.g.rd = krd₂ ∧
      (∀ q, u.mine q + argRefs [0x80, box 0] q = ks.mine q + resultRefs 0x40 q) ∧
      u.g.CallIdle ∧ u.g.V.heap 0x80 = none := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, -, hi, hP⟩ :=
    ApplyAuxI.nestRunS₁ (Ψ := []) (fun _ h => h) (fun _ h _ => h.elim) (fun _ _ _ _ _ h => nomatch h.1)
      (fun _ _ _ _ _ h => nomatch h.1) (kApplyS E) ks rfl rfl (kDom E) kEnv kdisc klaid ktoks
      (GState.callIdle_nil rfl) fun q => by
        by_cases e2 : q = 0x80
        · subst e2; decide
        unfold argRefs
        split
        · exact Nat.zero_le _
        · rename_i hq
          have h0 : q ≠ box 0 := fun h => hq (h ▸ box_isScalar 0)
          rw [List.count_eq_zero.mpr (by simp [h0, e2])]
          exact Nat.zero_le _
  exact ⟨c, p, u, hr, hV, hrd, hm, hi, hP⟩

/-! ## Between the increments of a duplicate capture

`apply_oversat` with a shared closure `dF` (at `-2`, held by the call and
another thread) capturing `0x40` twice: its captures incremented in slot
order, a duplicate twice. `0x40` is protected (`rQ`), held for the
caller's frame and by another thread. That thread releases its reference
to `0x40` between the two increments, so the second increment runs at
the count that release leaves (`-4` to `-5`), and the phase ends with
`0x40` at `-5`, not the `-6` of the two increments alone, each
increment's domain (a protected object's count at most 0) asked at the
state it actually starts from (`dOverRun`, through
`ApplyPhaseS.overRun`). -/

def dX : Obj := (⟨-4, 8, 0, 0⟩, .ctor [] [])

def dF : Obj := (⟨-2, 0, 0, Layout.tagClosure⟩, .closure 0x4000 3 [0x40, 0x40])

def dl : List (Nat × Obj) := [(0x40, dX), (0x80, dF)]

def dV : AllocView := ⟨.ofList dl, [], [(0x40, 8), (0x80, dF.extent)]⟩

def drd : ByteReader := readerOf dl

def dheldL : List (Nat × Nat) := [(0x40, 2), (0x80, 2)]

def dmineL : List (Nat × Nat) := [(0x80, 1)]

/-- `0x40` held for the caller's frame. -/
def dhf : Nat → Nat := heldOf [(0x40, 1)]

def ds : RunState :=
  ⟨⟨dV, drd, heldOf dheldL, [], [], [], [], [], [], []⟩, heldOf dmineL, fun _ => False, fun _ => False, none⟩

theorem dwf : dV.WF A drd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ dV.blocks, ((LeanHeap.ofList dl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ dl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList dl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [dV] at hq

theorem dle (q : Nat) : ds.mine q + dhf q ≤ ds.g.held q := by
  by_cases h : q ∈ [0x40, 0x80]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · show heldOf dmineL q + heldOf [(0x40, 1)] q ≤ heldOf dheldL q
    rw [xheldOf_keys (by decide) h, xheldOf_keys (by decide) h]; exact Nat.zero_le _

theorem ddisc : Discipline rQ dhf ds where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv dV (heldOf dheldL) [] [] from
    ⟨globalCount_of_check (l := dl) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_allShared dl
  markHeld_le := RunState.markHeld_le_of_nil rfl dle
  committed := RunState.committed_of_nil rfl dle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList dl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha; exact .root (by decide)
  owned a o ha ho h := by
    subst ha; rw [show ds.g.V.heap 0x40 = some dX from rfl] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [ds])
  pendingEdge := .of_nil (by simp [ds]) fun _ _ => by simp [ds]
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

theorem dtoks : ds.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ds, dV] at hb

theorem dready : ApplyReady A rQ dhf ds :=
  ⟨ddisc, dwf.laid.laidOff, dtoks, GState.callIdle_nil rfl⟩

/-- After the call's first `lean_inc` of `0x40` (`-5`). -/
def dV₁ : AllocView := { dV with heap := dV.heap.setRc 0x40 (-5) }

def drd₁ : ByteReader := writeBytes drd 0x40 (rcBytes (-5))

/-- After the other thread's release of `0x40` (`-4`). -/
def dVo : AllocView := { dV₁ with heap := dV₁.heap.setRc 0x40 (-4) }

def drdo : ByteReader := writeBytes drd₁ 0x40 (rcBytes (-4))

/-- After the call's second `lean_inc` of `0x40`, at the count the
release leaves (`-5`). -/
def dV₂ : AllocView := { dVo with heap := dVo.heap.setRc 0x40 (-5) }

def drd₂ : ByteReader := writeBytes drdo 0x40 (rcBytes (-5))

theorem dinc₁ : IncRefN 0x40 1 dV drd (.ok (dV₁, drd₁)) :=
  ⟨dX, rfl, rfl, fun x hx => writeBytes_writesOnly drd 0x40 (rcBytes (-5)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem drel : DecRefLive 0x40 dV₁ drd₁ (.ok (dVo, drdo)) :=
  ⟨(⟨-5, 8, 0, 0⟩, .ctor [] []), -4, rfl, by decide, (⟨-5, 8, 0, 0⟩, .ctor [] []), rfl, rfl,
    fun x hx => writeBytes_writesOnly drd₁ 0x40 (rcBytes (-4)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem dinc₂ : IncRefN 0x40 1 dVo drdo (.ok (dV₂, drd₂)) :=
  ⟨dX, rfl, rfl, fun x hx => writeBytes_writesOnly drdo 0x40 (rcBytes (-5)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

def dT : ApplyTarget := ⟨0x4000, 3, [0x40, 0x40]⟩

/-- The saved record: not through `lean_apply_m`, `dF`'s header, the
bytes at the phase's actual end. -/
def dM : ApplySaved := ⟨false, dF.1, 0, drd₂⟩

def dlog : ApplyPhaseLog := [([], (dV₁, drd₁)), ([(dVo, drdo)], (dV₂, drd₂))]

theorem dProg : ApplyPhaseProg (.over 0x80 dT dM) (dV, drd) = some [.inc 0x40, .inc 0x40] := rfl

/-- **`OverCall`'s increments with the other thread's release between
them**: a transcript of the stepped phase. -/
theorem dPhase (E : RuntimeEnv A) : ApplyPhaseS A E (.over 0x80 dT dM) (dV, drd) dlog (.ok (dV₂, drd₂)) :=
  ⟨_, _, dProg, rfl, by simp [dlog], .cons dinc₁ (.cons dinc₂ (.nil _)),
    fun _ _ _ h => by cases h; rfl⟩

/-- The inner policy: the other thread's release before the second
increment, and nothing else. -/
def dBi : ApplyStepPolicy := fun op k g =>
  op = (ApplyPhaseOp.over 0x80 dT dM).policyView ∧ k = 1 ∧ g = [(dVo, drdo)]

/-- **The release realized** at the state the first increment leaves. -/
theorem dEnv : ∀ ps, ApplyPhaseProg (.over 0x80 dT dM) (ds.g.V, ds.g.rd) = some ps →
    ApplyPhaseEnv A [] rQ dhf dBi (.over 0x80 dT dM) 0 ps dlog ds (fun _ => True) := by
  intro ps hps
  obtain rfl := Option.some.inj (dProg.symm.trans hps)
  refine ⟨rfl, fun _ u' hpost hr => ?_⟩
  obtain ⟨hd, hl, ht, -⟩ := hr
  subst hpost
  have hst := OtherStep.releaseLive (A := A) (Ψ := []) hd hl ht (a := 0x40)
    (o := (⟨-5, 8, 0, 0⟩, .ctor [] [])) (rc' := -4)
    (by rw [GState.markHeld_nil rfl, GState.pendHeld_nil rfl]; decide)
    (GState.not_reserved_nil rfl _) rfl (by decide) (by decide) (.inl (by decide)) drel
  exact ⟨⟨rfl, rfl, rfl⟩, _, .cons hst rfl rfl (.nil _), fun _ _ _ _ => trivial⟩

/-- **Its domain**: each increment of the protected `0x40` at a count at
most 0 at the state it starts from: `-4` at the phase's start, and `-4`
after the admitted release. -/
theorem dDom (E : RuntimeEnv A) : ∀ ps, ApplyPhaseProg (.over 0x80 dT dM) (ds.g.V, ds.g.rd) = some ps →
    ApplyPhaseDom A [] rQ rQ dhf E dBi (.over 0x80 dT dM) 0 ps ds (fun _ => True) := by
  intro ps hps
  obtain rfl := Option.some.inj (dProg.symm.trans hps)
  intro g e hg htr _ t _
  simp only at hg; subst hg; cases htr
  refine ⟨fun _ o ho => ?_, fun _ _ _ g e hg htr _ t _ => ?_⟩
  · rw [show ds.g.V.heap 0x40 = some dX from rfl] at ho
    cases ho; decide
  obtain ⟨-, -, rfl⟩ := hg
  cases htr with
  | cons _ hV _ hn =>
    cases hn
    refine ⟨fun _ o ho => ?_, fun _ _ _ _ => trivial⟩
    rw [hV, show dVo.heap 0x40 = some dX from rfl] at ho
    cases ho; decide

/-- **The phase as one run of the caller's** (`ApplyPhaseS.overRun`):
from `ds`, with the other thread's release inside it, to `0x40` at
`-5` (the two increments alone would leave `-6`), the protected capture
at a count at most 0 at the end, the call holding both of `dF`'s
references to it and `dF` still the closure. -/
theorem dOverRun (E : RuntimeEnv A) : ∃ (c c' : Nat → Nat) (w : RunState),
    GRun (fun c p s s' => OwnStepM A [] rQ rQ dhf c p s s' ∧ ∀ q, 0 ≤ s'.mine q)
      (OtherStep A [] rQ dhf) c c' ds w ∧
    w.g.V = dV₂ ∧ w.g.V.heap 0x40 = some (⟨-5, 8, 0, 0⟩, .ctor [] []) ∧ w.mine 0x40 = 2 ∧
    (∃ h', w.g.V.heap 0x80 = some (h', .closure 0x4000 3 [0x40, 0x40])) ∧
    ∀ o, w.g.V.heap 0x40 = some o → o.1.rc ≤ 0 := by
  obtain ⟨c, c', w, hrun, hw, -, -, hm, -, hcl, -, -, -⟩ :=
    ApplyPhaseS.overRun (A := A) (Ψ := []) (Q₀ := rQ) (B := fun _ => 0) (fun _ h => h)
      (fun _ h h' => absurd h h') dready (f := 0x80) (d := dT) (m := dM) rfl (dPhase E) dEnv (dDom E)
      (by decide) (fun _ => Nat.zero_le _)
  obtain ⟨hof, hQ⟩ := hcl rfl (by decide)
  have hV : w.g.V = dV₂ := congrArg Prod.fst hw
  exact ⟨c, c', w, hrun, hV, by rw [hV]; rfl, by rw [hm]; decide, hof, hQ 0x40 (by decide) rfl⟩

end LeanObjectModelTests.ApplyS
