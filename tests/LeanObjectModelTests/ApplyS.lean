/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyI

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
  premise fails and the abort closes the record (`cAfter`);
- **an exclusive decision stays exclusive** (`xDecision`): from
  `ApplyI.lean`'s `xs`, after any realized other threads' steps the
  saturated arm's operations are still `eC`'s free;
- **another thread's allocation while `fix_args`'s block is pending**
  (`allocS`): the block is still adopted with the closure's bytes, and
  the other allocation is still pending.

The realization of inner steps inside `fix_args` and `OverCall` (and
their nested runs) is A3d-3b-2's.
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
  ⟨⟨tV, trd, heldOf theldL, [], [], [], [], [], [], []⟩, heldOf tmineL, fun _ => False, fun _ => False⟩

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
  inv := show GlobalInv tV (heldOf theldL) [] [] from
    ⟨globalCount_of_check (l := tl) (by decide), fun _ h => by cases h⟩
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
      ⟨{ s.g with pend := [.release t a] }, s.mine, s.mineTok, s.hfTok⟩ := by
  have hst : PendStep A (fun _ => 0) (fun _ => 0) s.g { s.g with pend := [.release t a] } :=
    .relCheck ht (by simp [GState.releasers, hp, hdl]) haD ho hcw h1 h2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [hp])
  have hnc : ∀ x, ¬ s.g.Changed { s.g with pend := [.release t a] } x := fun x h => by
    rcases h with h | ⟨o, -, h⟩
    · exact h rfl
    · exact h fun _ _ _ => rfl
  exact {
    step := .pending hst fun _ _ _ _ h => by simp [hp] at h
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
    pend_eq := .inr hst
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

/-- **The application as one run of the caller's**, the record open
across the call's drop. -/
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

`fix_args` of `fC` (`ApplyI.lean`'s `fs`) to `box 0`, its block at
`0x100`, another thread's allocation of `(0x200, 16)` before the
release of `fC` (a view with both blocks pending): the block is still
adopted with the closure's bytes, and the other allocation is still
there. -/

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

/-- After the grant (the closure's bytes written into the block). -/
def aV₁ : AllocView := { fV with pending := (0x100, fP.extent) :: fV.pending }

/-- After the other thread's allocation. -/
def aVg : AllocView := { aV₁ with pending := (0x200, 16) :: aV₁.pending }

/-- After the release of `fC` (`-2`). -/
def aV₃ : AllocView := { aVg with heap := aVg.heap.setRc 0x40 (-2) }

/-- After the adoption. -/
def aV₅ : AllocView := aV₃.publish 0x100 fP

def alog : ApplyPhaseLog :=
  [([], (aV₁, frd₀)), ([], (aV₁, frd₀)), ([(aVg, frd₀)], (aV₃, frd₁)), ([], (aV₃, frd₁)),
    ([], (aV₅, frd₁))]

/-- **`fix_args` with another thread's allocation inside it.** -/
theorem allocS (E : RuntimeEnv A) (hE : E.Fresh 0x100 32) :
    ApplyPhaseS A E (.under 0x40 [box 0] 0x100) (fV, frd) alog (.ok (aV₅, frd₁)) ∧
      aV₅.heap 0x100 = some fP ∧ (0x200, 16) ∈ aV₅.pending := by
  have he : fP.extent = 32 := by decide
  have hobj : ObjAt A frd₀ 0x100 fP :=
    ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt _ _ _)
  have hobj₁ : ObjAt A frd₁ 0x100 fP := ObjAt.frame (fun x h1 h2 =>
    writeBytes_writesOnly _ 0x40 (rcBytes (-2)) x (by simp [rcBytes]; omega)) hobj
  have hdec : DecRef 0x40 aVg frd₀ (.ok (aV₃, frd₁)) :=
    ⟨fC, rfl, by
      rw [show decRef fC.1.rc = some (-2) by decide]
      exact (iteF (by decide)).mpr ⟨fC, rfl, rfl, fun x hx => writeBytes_writesOnly frd₀ 0x40 (rcBytes (-2)) x
          (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩
  refine ⟨⟨_, _, rfl, rfl, by simp [alog], ?_, fun _ _ _ h => by cases h⟩, by decide, by decide⟩
  refine .cons (g := []) ⟨fFresh E hE, by decide, rfl, ?_⟩ ?_
  · show WritesOnly frd frd₀ 0x100 fP.extent
    rw [he]; exact fun x hx => writeBytes_writesOnly frd 0x100 fP.encode x (by
      have := Obj.encode_length_le (o := fP) (by decide); rw [he] at this; omega)
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl, fun _ _ => rfl⟩ ?_
  refine .cons (g := [(aVg, frd₀)]) hdec ?_
  refine .cons (g := []) ⟨by decide, by decide, by decide, rfl, fun _ _ => rfl⟩ ?_
  refine .cons (g := []) ⟨by decide, by decide, hobj₁, ZeroPadded.of_not_ctor fun _ _ h => by
    simp [fixArgsObj] at h, rfl⟩ (.nil _)

end LeanObjectModelTests.ApplyS
