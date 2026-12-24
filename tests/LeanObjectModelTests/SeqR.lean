/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnRelDisc

/-!
# Tests for the call's sequenced release (OPSPLIT 3, OP3-5 S1b′)

On `OwnRel`'s and `OwnRelDisc`'s fixtures (`tests/LeanObjectModelTests/OwnRel.lean`,
`OwnRelDisc.lean`; no protected object, `Q₀ = Q = P = ⊥`, thread `0`):
- **The sole-park final, sequenced** (`final_run`, `final_run_disc`): a
  leaf at `-1` whose one reference is the call's; the call's check opens
  its release at `-1` (`SeqR.open_progress`), the one-step stretch is the
  opening certificate (`cert_open`), and the final landing frees the leaf
  (`SeqR.final_progress`): a two-step `SeqR` run from `idle` to `idle`,
  the discipline kept along it (`SeqR.disc`).
- **The window ties the call's own steps** (test 7): in an open release
  the only own edges are its landings (`rel_lands`); the whole drop,
  an own edge at `idle` (`whole_idle`), is none in the window
  (`whole_in_window`); a landing on a target other than the phase's is
  none (`wrong_target`); no check while a writer of the call's is in
  flight (`no_open_writer`); the release check beside the call's open
  increment check has no `SeqR` step (`open_stale_rejected`,
  `seqCheck`).
- **Multiplicity and provenance** (test 8): two records of the call's on
  the box admit no certificate (`two_records`); the `+2` leaf with one
  record and the discipline (`OwnRelDisc.unpark_unshared`) is no endpoint
  of a discipline-seeded opening stretch (`sU_no_open`, `SeqR.open_shared`).
- **The embedding** (test 13): the whole drop's one-step `GRunS.Seq` run
  is a `SeqR` one at `idle` (`whole_seqR`, `SeqR.of_seq`); an edge
  opening the call's record has no `SeqR` step (`env_open_rejected`:
  `EnvE_R`'s `RelFrame`).
- **The whole drop at `LEAN_RC_STUCK_ST`** (D2, `wholeU_ownStep`,
  `wholeU_counts`): a `PrimX.decRefLive` step, the count where it was,
  the call's reference consumed and `held` one lower, no ledger entry
  (`rawCount` is `none` there); the split check is none there
  (`no_check_U`).
-/

namespace LeanObjectModelTests.SeqR

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw setRc_Vw gx gx_extent lw)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.OwnRel (st m₀ m₁ SD gR g check_stale stale_rejected commitR)
open LeanObjectModelTests.OwnRel.Final (lF VF heldF wfF preF VF' coldF sF)
open LeanObjectModelTests.OwnRelDisc (gW' whole_ownStep sU discU unpark_unshared)

private abbrev A : AddrProfile := .aarch64_va48

abbrev hf : Nat → Nat := OwnRel.hf

/-- No protected object. -/
abbrev Q0 : Nat → Prop := fun _ => False

/-! ## The sole-park final, sequenced -/

/-- The leaf at `-1`, its one reference the call's, nothing in flight. -/
def sO (rd : ByteReader) : RunState := ⟨(sF rd []).g, heldF, fun _ => False, fun _ => False⟩

/-- After the check: the record in flight, the call holding nothing. -/
def sO₁ (rd : ByteReader) : RunState :=
  ⟨{ (sO rd).g with pend := .release 0 0x40 :: (sO rd).g.pend },
    fun q => (sO rd).mine q - single 0x40 q, fun _ => False, fun _ => False⟩

theorem heldF_ne {q : Nat} (h : q ≠ 0x40) : heldF q = 0 := by
  have hb : (q == 0x40) = false := beq_false_of_ne h
  simp [heldF, heldOf, List.lookup, hb]

/-- The leaf's state, the call holding its reference, is the
discipline's. -/
theorem discO {rd : ByteReader} (hV : VF.WF A rd) : Discipline Q0 hf (sO rd) where
  inv := (preF hV).1
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show heldF q + 0 ≤ heldF q; omega
  committed := RunState.committed_of_nil rfl (fun q => by
    show heldF q + 0 ≤ heldF q; omega) rfl (fun q => by simp [sO, sF])
  pendWF := GState.PendingWF.nil rfl (fun a => by simp [sO, sF])
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lF
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sO, sF])
  pendingEdge := .of_nil rfl fun _ _ => by simp [sO, sF]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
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

/-- **The check opens the call's release at `-1`** (`SeqR.open_progress`). -/
theorem open_O {rd : ByteReader} (hV : VF.WF A rd) (t : Bool) :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (sO rd) [⟨true, fun _ => 0, fun _ => 0, sO₁ rd⟩]
      (.rel 0x40 (-1) t) :=
  SeqR.open_progress (A := A) (Ψ := []) (Q₀ := Q0) (Q := Q0) (P := Q0)
    (hf := hf) (W := []) (s := sO rd) (a := 0x40) (rcT := -1) (o := RelySteps.box (-1)) t
    (by decide) (by simp [GState.releasers, sO, sF]) List.not_mem_nil rfl rfl
    (hV.countWordAt rfl) (by decide) (by decide) (show 1 ≤ heldF 0x40 by decide)
    (GState.callIdle_nil rfl)
    (fun _ _ => List.not_mem_nil) (fun b => by simp [sO, sF])

/-- **The one-step stretch is the opening certificate.** -/
theorem cert_open {rd : ByteReader} (hV : VF.WF A rd) (t : Bool) :
    OpenCert A [] Q0 Q0 Q0 0 hf ((sO rd).g.callW [] (sO₁ rd).g) (sO₁ rd) (.rel 0x40 (-1) t) := by
  refine ⟨sO rd, sO₁ rd, [], [], ?_, open_O hV t, ?_, rfl, rfl⟩
  · simp [ClosedEntry, GState.releasers, sO, sF]
  · intro _ h; cases h

/-- **The sole-park final, sequenced**: the check, then the final landing
freeing the leaf: a two-step `SeqR` run from `idle` to `idle`. -/
theorem final_run : ∃ rd, VF.WF A rd ∧ ∃ s₂ : RunState, s₂.g.V = VF' ∧
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (sO rd)
      [⟨true, fun _ => 0, fun _ => 0, sO₁ rd⟩, ⟨true, single 0x40, fun _ => 0, s₂⟩] .idle := by
  obtain ⟨rd, hV⟩ := wfF
  obtain ⟨s₂, _, hV', -, -, -, h₂⟩ := SeqR.final_progress (cert_open hV false) (o := RelySteps.box (-1))
    rfl rfl (preF hV) (coldF rd)
  refine ⟨rd, hV, s₂, hV', ?_⟩
  exact GRunS.SeqOn.append_iff (tr₁ := [_]) (tr₂ := [_]) |>.mpr ⟨_, open_O hV false, h₂⟩

/-- **The discipline along it**: kept at the end (`SeqR.disc`), from the
leaf's state. -/
theorem final_run_disc : ∃ rd, VF.WF A rd ∧ ∃ (s₂ : RunState) (W' : List Nat), s₂.g.V = VF' ∧
    DisciplineS Q0 Q0 hf W' s₂ := by
  obtain ⟨rd, hV, s₂, hV', h⟩ := final_run
  exact ⟨rd, hV, s₂, _, hV',
    h.disc (DisciplineS.iff_nil.mpr (discO hV)) (fun _ h => h) (fun _ h => h.elim)⟩

/-! ## Test 7: the window ties the call's own steps -/

/-- **In an open release the call's only own edges are its landings on the
phase's target, closing it.** -/
theorem rel_lands {W : List Nat} {a : Nat} {rcT : Int} {t : Bool} {c p : Nat → Nat}
    {s s₁ : RunState} {φ₁ : PhaseR} (h : OwnE_R A [] Q0 Q0 0 hf W (.rel a rcT t) c p s s₁ φ₁) :
    φ₁ = .idle ∧ (OwnRel A 0 hf W (.commit a) c p s s₁ ∨ OwnRel A 0 hf W (.final a) c p s s₁) := by
  rcases h with ⟨h0, -⟩ | ⟨_, _, _, h0, -⟩ | ⟨_, _, _, h0, h1, hr⟩
  · cases h0
  · cases h0
  · cases h0; exact ⟨h1, hr⟩

/-- The whole drop at `LEAN_RC_STICKY_DROP` (`OwnRelDisc.whole_ownStep`)
is an own edge at `idle`. -/
theorem whole_idle :
    OwnE_R A [] Q0 Q0 0 hf [] .idle (single 0x40) (fun _ => 0) (st (gR SD 2 []) m₀)
      ⟨gW', m₁, fun _ => False, fun _ => False⟩ .idle :=
  Or.inl ⟨rfl, rfl, whole_ownStep⟩

/-- **...but none in an open release's window**: the window's own edges
land the call's record, which the drop's source does not hold. -/
theorem whole_in_window {t : Bool} {φ₁ : PhaseR} :
    ¬ OwnE_R A [] Q0 Q0 0 hf [] (.rel 0x40 (SD + 1) t) (single 0x40) (fun _ => 0)
      (st (gR SD 2 []) m₀) ⟨gW', m₁, fun _ => False, fun _ => False⟩ φ₁ := fun h => by
  rcases (rel_lands h).2 with hr | hr
  · have := hr.commit_rec; simp [st, gR] at this
  · have := hr.final_rec; simp [st, gR] at this

/-- The landing at `LEAN_RC_STICKY_DROP` (`OwnRel.commitR`) is an own edge
closing the release on the box. -/
theorem commit_edge {t : Bool} :
    OwnE_R A [] Q0 Q0 0 hf [] (.rel 0x40 (SD + 1) t) (single 0x40) (fun _ => 0)
      (st (gR SD 2 [.release 0 0x40]) m₁)
      ⟨{ gR SD 2 [.release 0 0x40] with V := Vw (SD + 1) gx, rd := setRcBytes (rdR SD) (SD + 1),
                                        held := (fun q => heldOf [(0x40, 2)] q - single 0x40 q),
                                        pend := [] },
        m₁, fun _ => False, fun _ => False⟩ .idle :=
  Or.inr (Or.inr ⟨_, _, _, rfl, rfl, Or.inl commitR⟩)

/-- **No landing on a target other than the phase's**: with the release
open on `0x100`, the call's record on the box lands no edge. -/
theorem wrong_target {t : Bool} {c p : Nat → Nat} {s₁ : RunState} {φ₁ : PhaseR} :
    ¬ OwnE_R A [] Q0 Q0 0 hf [] (.rel 0x100 (SD + 1) t) c p (st (gR SD 2 [.release 0 0x40]) m₁)
      s₁ φ₁ := fun h => by
  rcases (rel_lands h).2 with hr | hr
  · have := hr.commit_rec; simp [st, gR] at this
  · have := hr.final_rec; simp [st, gR] at this

/-- **No check while a writer of the call's is in flight.** -/
theorem no_open_writer {W : List Nat} {a : Nat} {rcT : Int} {t : Bool} {c p : Nat → Nat}
    {s s₁ : RunState} (hw : ∃ w ∈ s.g.writers, w.dst ∈ W) :
    ¬ OwnE_R A [] Q0 Q0 0 hf W .idle c p s s₁ (.rel a rcT t) := fun h => by
  obtain ⟨w, hw, hW⟩ := hw
  rcases h with ⟨-, h0, -⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, h0, -⟩
  · cases h0
  · exact hr.check_noWriter w hw hW
  · cases h0

/-- **The release check beside the call's open increment check has no
`SeqR` step** (`OwnRel.check_stale`, available as `OwnRel`, fails
`seqCheck`). -/
theorem open_stale_rejected {t : Bool} :
    ¬ SeqR A [] Q0 Q0 Q0 0 hf [] .idle (st (g (-4) [.staleCheck 0 0x40]) m₀)
      [⟨true, fun _ => 0, fun _ => 0,
        ⟨{ g (-4) [.staleCheck 0 0x40] with pend := [.release 0 0x40, .staleCheck 0 0x40] }, m₁,
          fun _ => False, fun _ => False⟩⟩] (.rel 0x40 (-4) t) := fun h => by
  cases h with
  | own _ seqCheck => exact stale_rejected seqCheck

/-! ## Test 8: multiplicity and provenance -/

/-- **Two records of the call's on the box admit no certificate**
(`OpenCert.count_release`). -/
theorem two_records {W : List Nat} {a : Nat} {rcT : Int} {t : Bool} :
    ¬ OpenCert A [] Q0 Q0 Q0 0 hf W (st (gR SD 3 [.release 0 0x40, .release 0 0x40]) m₁)
      (.rel a rcT t) := fun h => by
  have := h.count_release 0x40
  by_cases e : (0x40 : Nat) = a
  · simp [e, st, gR] at this
  · simp [e, st, gR] at this

/-- **The `+2` leaf with one record of the call's is no endpoint of a
discipline-seeded opening stretch** (`SeqR.open_shared`): there the
target stays shared. At the leaf itself the discipline holds and the
record is in flight (`OwnRelDisc.unpark_unshared`): the endpoint's
discipline alone does not exclude it. -/
theorem sU_no_open :
    DisciplineS Q0 Q0 hf [] sU ∧ .release 0 0x40 ∈ sU.g.pend ∧
      ¬ ∃ (s₀ s₁ : RunState) (W₀ : List Nat) (trE : List RunStep) (a : Nat) (rcT : Int) (t : Bool),
        DisciplineS Q0 Q0 hf W₀ s₀ ∧
        SeqR A [] Q0 Q0 Q0 0 hf W₀ .idle s₀ (⟨true, fun _ => 0, fun _ => 0, s₁⟩ :: trE)
          (.rel a rcT t) ∧
        (∀ st ∈ trE, st.own = false) ∧ RunStep.last s₁ trE = sU := by
  refine ⟨unpark_unshared.1, unpark_unshared.2.1, ?_⟩
  rintro ⟨s₀, s₁, W₀, trE, a, rcT, t, hd, h, henv, hlast⟩
  obtain ⟨o, ho, hu⟩ := SeqR.open_shared hd h henv
  rw [hlast] at ho
  by_cases e : a = 0x40
  · subst e
    have e' : some (RelySteps.box 2) = some o := ho
    cases e'
    revert hu; decide
  · have hn : sU.g.V.heap a = none := by
      simp [sU, OwnRelDisc.lU, LeanHeap.ofList, List.lookup, beq_false_of_ne e]
    rw [hn] at ho; cases ho

/-! ## Test 13: the embedding -/

/-- The whole drop's one-step `GRunS.Seq` run. -/
theorem whole_seq :
    GRunS.Seq A [] Q0 Q0 Q0 0 hf [] (st (gR SD 2 []) m₀)
      [⟨true, single 0x40, fun _ => 0, ⟨gW', m₁, fun _ => False, fun _ => False⟩⟩] :=
  .own whole_ownStep (fun b hb => by simp [st, gR] at hb) (fun ⟨_, hw, _⟩ => by
      simp [GState.writers, st, gR] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, st, gR] at hw) (.done _ _)

/-- **It is a `SeqR` run at `idle`** (`SeqR.of_seq`: no other thread's
step to frame). -/
theorem whole_seqR :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (st (gR SD 2 []) m₀)
      [⟨true, single 0x40, fun _ => 0, ⟨gW', m₁, fun _ => False, fun _ => False⟩⟩] .idle :=
  SeqR.of_seq whole_seq (by simp [RunStep.EnvFramed])

/-- **An edge of another thread's opening the call's record has no `SeqR`
step**: `EnvE_R`'s `RelFrame` fails (`RelFrame.not_open`), whatever the
phases. So a `GRunS.Seq` run whose other threads open a release for the
call's thread is no `SeqR` run. -/
theorem env_open_rejected {W : List Nat} {φ φₑ : PhaseR} {c p : Nat → Nat} {s s₁ : RunState}
    {tr : List RunStep} {a : Nat} (hp : s₁.g.pend = .release 0 a :: s.g.pend) :
    ¬ SeqR A [] Q0 Q0 Q0 0 hf W φ s (⟨false, c, p, s₁⟩ :: tr) φₑ := fun h => by
  cases h with
  | env _ frame =>
    obtain ⟨-, hfr⟩ := frame
    exact RelFrame.not_open hp hfr

/-- On the race's fixture: the call's record opened by another thread's
edge. -/
example {W : List Nat} {φ φₑ : PhaseR} {c p : Nat → Nat} {tr : List RunStep} :
    ¬ SeqR A [] Q0 Q0 Q0 0 hf W φ (st (gR (SD + 1) 1 []) m₀)
      (⟨false, c, p, ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₀, fun _ => False,
        fun _ => False⟩⟩ :: tr) φₑ :=
  env_open_rejected rfl

/-! ## D2: the whole drop at `LEAN_RC_STUCK_ST` -/

/-- `LEAN_RC_STUCK_ST`. -/
abbrev U : Int := Layout.rcStuckSt

/-- The box at `LEAN_RC_STUCK_ST`, `n` references held, `gx`'s slot an
edge to it. -/
def gU (n : Nat) : GState := ⟨Vw U gx, rdR U, heldOf [(0x40, n)], [], [], [], [], [], [], []⟩

theorem invU : (gU 1).Inv :=
  ⟨globalCount_of_check (l := lw U gx) (hl := [(0x40, 1)]) (L := []) (by decide),
    fun _ h => by cases h⟩

/-- `lean_dec_ref`'s drop at `LEAN_RC_STUCK_ST`: the count stays. -/
theorem decU : DecRefLive 0x40 (gU 1).V (gU 1).rd (.ok (Vw U gx, setRcBytes (rdR U) U)) :=
  ⟨RelySteps.box U, U, rfl, by decide, RelySteps.box U, rfl, by
      show Vw U gx = { Vw U gx with heap := (Vw U gx).heap.setRc 0x40 U }
      rw [setRc_Vw],
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

/-- **The whole drop at `LEAN_RC_STUCK_ST`**: a `PrimX.decRefLive` step,
the view unchanged, no ledger entry (`rawCount U = none`). -/
theorem wholeU : PrimX A (single 0x40) (fun _ => 0) (gU 1) (Vw U gx) (setRcBytes (rdR U) U)
    ((gU 1).L ++ []) := by
  have hp := PrimX.decRefLive (A := A) (s := gU 1) (a := 0x40) (o := RelySteps.box U)
    (by show 1 ≤ heldOf [(0x40, 1)] 0x40; decide) rfl
    (show decRef (RelySteps.box U).1.rc = some U by decide)
    (countWord_Vw (rd := fun _ => none) U gx gx_extent (by unfold RcRange; decide)) decU
  rwa [show (if (rawCount (RelySteps.box U).1.rc).isSome ∧ U = (RelySteps.box U).1.rc then
    [InFlight.skippedDrop 0x40] else []) = [] by decide] at hp

/-- After it: one reference fewer, the ledger as it was. -/
def gU' : GState :=
  { gU 1 with rd := setRcBytes (rdR U) U, held := fun q => heldOf [(0x40, 1)] q - single 0x40 q,
              L := [] ++ [] }

theorem inv_gU' : gU'.Inv := by
  obtain ⟨o, rc', ho, hdec, hG⟩ := GlobalInv.decRefLive invU
    (show 1 ≤ (gU 1).held 0x40 by decide) decU
  have e : some (RelySteps.box U) = some o := ho
  cases e
  rw [show decRef (RelySteps.box U).1.rc = some U by decide] at hdec
  cases hdec
  rw [show (if (rawCount (RelySteps.box U).1.rc).isSome ∧ U = (RelySteps.box U).1.rc then
    [InFlight.skippedDrop 0x40] else []) = [] by decide] at hG
  exact hG

/-- **The whole drop as the call's step** (`OwnStepS.prim`): the call's
one reference consumed. -/
theorem wholeU_ownStep : OwnStepS A [] Q0 Q0 0
    (fun d => d ∈ ([] : List Nat) ∨ d ∈ (st (gU 1) m₀).g.callW [] gU') hf (single 0x40)
    (fun _ => 0) (st (gU 1) m₀) ⟨gU', m₁, fun _ => False, fun _ => False⟩ :=
  .prim ⟨wholeU, rfl, rfl, inv_gU', rfl, rfl, rfl, rfl, rfl⟩
    (fun _ _ h => h.elim)
    (fun q => by
      show single 0x40 q ≤ m₀ q
      by_cases h : q = 0x40
      · subst h; decide
      · simp [single, h])
    rfl
    (fun x hx => by
      rcases hx with hx | hx
      · exact absurd rfl hx
      · exact absurd hx (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl)

/-- Its accounting: the count where it was, `held` and the call's
references one lower, the ledger unchanged. -/
theorem wholeU_counts :
    gU'.V.heap 0x40 = (gU 1).V.heap 0x40 ∧ gU'.held 0x40 + 1 = (gU 1).held 0x40 ∧
      m₁ 0x40 + 1 = m₀ 0x40 ∧ gU'.L = (gU 1).L := by
  refine ⟨rfl, by decide, by decide, rfl⟩

/-- **No split check at `LEAN_RC_STUCK_ST`**: below
`LEAN_RC_STICKY_DROP`, the never-freed test holds and the drop is
whole. -/
theorem no_check_U {rcT : Int} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.check 0x40 rcT) c p (st (gU 1) m₀) s₁ := fun h => by
  obtain ⟨o, ho, hr, lo, -⟩ := h.check_range
  have e : (st (gU 1) m₀).g.V.heap 0x40 = some (RelySteps.box U) := rfl
  rw [e] at ho
  cases ho
  have : (RelySteps.box U).1.rc = U := rfl
  have : U < Layout.rcStickyDrop := by decide
  omega

end LeanObjectModelTests.SeqR
