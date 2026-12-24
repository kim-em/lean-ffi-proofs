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
  `EnvE_R`'s `RelFrame`). That premise is a restriction: a legal
  `GRunS.Seq` run, another thread's test passed at the call's thread `0`
  and then its add landing, both `OtherStepT` steps, breaks `RelFrame`
  at its first step and is no `SeqR` run at any phases (`T13`).
- **A fresh check after a skipped retain** (D1): the call's retain skips
  stale at the tight cut, the count `LEAN_RC_STICKY_DROP - 1` with thread
  `1`'s release in flight (`OwnStepS.staleSkip`, `LedgerWF` holding),
  then that release lands at `LEAN_RC_STICKY_DROP`; a `SeqR` run at
  `idle` (`runD`, `boundsD`), after which the call's check is none
  (`no_check_D`); with a second release in flight the skip breaks
  `LedgerWF` (`two_rel_ledger`).
- **No final without the box's block** (test 5): with the leaf's block
  missing the check still opens the release (`open_N`: it reads the
  count word), but the drop has no domain (`no_pre_unbacked`,
  `AllocBacked`), so `OwnRel.final` lands nothing there
  (`no_final_unbacked`).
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
theorem env_open_rejected {hf' : Nat → Nat} {W : List Nat} {φ φₑ : PhaseR} {c p : Nat → Nat}
    {s s₁ : RunState} {tr : List RunStep} {a : Nat} (hp : s₁.g.pend = .release 0 a :: s.g.pend) :
    ¬ SeqR A [] Q0 Q0 Q0 0 hf' W φ s (⟨false, c, p, s₁⟩ :: tr) φₑ := fun h => by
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

namespace T13

/-- The caller's one reference to the box. -/
abbrev hfB : Nat → Nat := heldOf [(0x40, 1)]

/-- The box at `-3`, three references held: the call's, the caller's and
another thread's. -/
def e₀ : GState := g (-3) []

/-- Another thread's test passed, attributed to the call's thread: a
release record `.release 0 0x40` in flight. -/
def e₁ : GState := g (-3) [.release 0 0x40]

/-- Its add landed: the count `-2`, one reference fewer, the record
spent. -/
def e₂ : GState :=
  { g (-3) [] with V := Vw (-2) gx, rd := setRcBytes (rdR (-3)) (-2),
                   held := fun q => heldOf [(0x40, 3)] q - if q = 0x40 then 1 else 0 }

theorem heapx_none {rc : Int} {x : Nat} (h1 : x ≠ 0x40) (h2 : x ≠ 0x100) :
    (Vw rc gx).heap x = none := by
  simp [Vw, lw, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

theorem Vw_eq {rc : Int} {x : Nat} {o : Obj} (h : (Vw rc gx).heap x = some o) :
    (x = 0x40 ∧ o = RelySteps.box rc) ∨ (x = 0x100 ∧ o = gx) := by
  by_cases h1 : x = 0x40
  · subst h1
    have e : some (RelySteps.box rc) = some o := h
    cases e; exact .inl ⟨rfl, rfl⟩
  · by_cases h2 : x = 0x100
    · subst h2
      have e : some gx = some o := h
      cases e; exact .inr ⟨rfl, rfl⟩
    · rw [heapx_none h1 h2] at h; cases h

theorem unsh {rc : Int} {x : Nat} {o : Obj} (h : (Vw rc gx).heap x = some o) (h1 : rc < 0)
    (h2 : Layout.rcStuckSt < rc) : isUnshared o.1.rc = false := by
  rcases Vw_eq h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact isUnshared_eq_false_iff.mpr ⟨h2, by show rc ≤ 0; omega⟩
  · decide

theorem le3 (q : Nat) : m₀ q + hfB q + single 0x40 q ≤ heldOf [(0x40, 3)] q := by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [m₀, hfB, heldOf, List.lookup, single, beq_false_of_ne h, h]

theorem relC : PendStepX A (fun _ => 0) (fun _ => 0) e₀ e₁ :=
  .relCheck (t := 0) (a := 0x40) (o := RelySteps.box (-3)) (by decide)
    (by simp [GState.releasers, e₀, g]) List.not_mem_nil rfl
    (countWord_Vw (-3) gx gx_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem updC : RcUpdate (fun rc => rc + 1) 0x40 (Vw (-3) gx) (rdR (-3)) (Vw (-2) gx)
    (setRcBytes (rdR (-3)) (-2)) :=
  ⟨RelySteps.box (-3), rfl, by
      show Vw (-2) gx = { Vw (-3) gx with
        heap := (Vw (-3) gx).heap.setRc 0x40 ((RelySteps.box (-3)).1.rc + 1) }
      rw [show (RelySteps.box (-3)).1.rc + 1 = -2 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ _ (rcBytes ((RelySteps.box (-3)).1.rc + 1))
      rw [show (RelySteps.box (-3)).1.rc + 1 = -2 by decide]
      exact setRcBytes_at _ _⟩

theorem relCm : PendStepX A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) e₁ e₂ :=
  .relCommit (t := 0) (a := 0x40) (o := RelySteps.box (-3)) (List.mem_singleton_self _)
    (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw (-3) gx gx_extent (by unfold RcRange; decide))
    (LeanObjectModelTests.GetSplit.apart_Vw _ _ gx_extent) updC
    rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- **Another thread's test at the call's thread `0`** (`PendStepX.relCheck`
at `t = 0`): an `OtherStepT` step; `OtherStepT` does not exclude it. -/
theorem envR1 {cw : Nat → Prop} :
    OtherStepT A [] Q0 Q0 0 cw hfB (fun _ => 0) (fun _ => 0) (st e₀ m₀) (st e₁ m₀) where
  step := .pending relC fun _ _ _ _ _ hq => hq.elim
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    have := le3 q; show 0 + m₀ q + hfB q ≤ heldOf [(0x40, 3)] q; omega
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (st e₁ m₀).g.pendHeld q = single 0x40 q := by
      simp [GState.pendHeld, st, e₁, g, PendingOp.parked, Lender.parkedAt, single]
    have h2 : (st e₁ m₀).g.winHeld q = 0 := by
      simp [GState.winHeld, st, e₁, g, PendingOp.winParked]
    have h2' : (st e₀ m₀).g.winHeld q = 0 := by simp [GState.winHeld, st, e₀, g]
    have h3 : (st e₀ m₀).g.L.count (.incPending q) = 0 := by simp [st, e₀, g]
    have h3' : (st e₁ m₀).g.L.count (.incPending q) = 0 := by simp [st, e₁, g]
    rw [h1, h2, h2', h3, h3']
    have := le3 q
    show 0 + m₀ q + hfB q + 0 + single 0x40 q + 0 ≤ heldOf [(0x40, 3)] q + min (0 + (0 - 0)) (0 - 0)
    omega
  mine_eq := rfl
  access x hx := by
    rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    change (st e₀ m₀).g.V.heap x = some o' at hx
    rw [hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ hne := absurd hne (GState.not_changed rfl rfl x)
  visibleGain x o o' y ho ho' hlt _ _ := by
    change (st e₀ m₀).g.V.heap x = some o' at ho'
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, st, e₀, g] at hw
  callMarks := rfl
  pend_eq := .inr (.inl (.inl relC))
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := by simp [st, e₀, e₁, g]
  callWriters _ _ := by simp [st, e₀, e₁, g]
  checkAccess _ _ h := by simp [st, e₀, e₁, g] at h

/-- **Its landing** (`PendStepX.relCommit` at `t = 0`): an `OtherStepT`
step, the box reached through `gx`'s persistent slot. -/
theorem envR2 {cw : Nat → Prop} :
    OtherStepT A [] Q0 Q0 0 cw hfB (fun q => if q = 0x40 then 1 else 0) (fun _ => 0)
      (st e₁ m₀) (st e₂ m₀) where
  step := .pending relCm fun _ _ _ _ _ hq => hq.elim
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    have := le3 q
    show (if q = 0x40 then 1 else 0) + m₀ q + hfB q ≤ heldOf [(0x40, 3)] q
    have : (if q = 0x40 then 1 else 0) = single 0x40 q := by
      by_cases h : q = 0x40 <;> simp [single, h]
    omega
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (st e₂ m₀).g.pendHeld q = 0 := by simp [GState.pendHeld, st, e₂, g]
    have h2 : (st e₂ m₀).g.winHeld q = 0 := by simp [GState.winHeld, st, e₂, g]
    have h2' : (st e₁ m₀).g.winHeld q = 0 := by
      simp [GState.winHeld, st, e₁, g, PendingOp.winParked]
    have h3 : (st e₁ m₀).g.L.count (.incPending q) = 0 := by simp [st, e₁, g]
    have h3' : (st e₂ m₀).g.L.count (.incPending q) = 0 := by simp [st, e₂, g]
    rw [h1, h2, h2', h3, h3']
    have := le3 q
    have : (if q = 0x40 then 1 else 0) = single 0x40 q := by
      by_cases h : q = 0x40 <;> simp [single, h]
    show (if q = 0x40 then 1 else 0) + m₀ q + hfB q + 0 + 0 + 0 ≤
      heldOf [(0x40, 3)] q + min (0 + (0 - 0)) (0 - 0)
    omega
  mine_eq := rfl
  access x _ := by
    by_cases e : x = 0x40
    · subst e
      exact .inr (.inl (.edge (y := 0x100) (o := gx) (.root (.inr ⟨⟨gx, rfl, rfl⟩, List.not_mem_nil⟩))
        rfl (by decide) trivial))
    · by_cases e' : x = 0x100
      · subst e'; exact .inr (.inl (.root (.inr ⟨⟨gx, rfl, rfl⟩, List.not_mem_nil⟩)))
      · exact .inl (heapx_none e e')
  stores x o' y hx hlt := by
    change (Vw (-2) gx).heap x = some o' at hx
    rcases Vw_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (Nat.lt_irrefl _)
  notHeld x o ho hun _ := by
    rw [unsh (rc := -3) ho (by decide) (by decide)] at hun; cases hun
  visibleGain x o o' y ho _ _ hun _ := by
    rw [unsh (rc := -3) ho (by decide) (by decide)] at hun; cases hun
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, st, e₁, g, PendingOp.writer?] at hw
  callMarks := rfl
  pend_eq := .inr (.inl (.inl relCm))
  pendFrame op hop y hy := by
    have : op = .release 0 0x40 := by simpa [st, e₁, g] using hop
    subst this
    simp [PendingOp.keptAt, PendingOp.nodes] at hy
  callChecks _ := by simp [st, e₁, e₂, g]
  callWriters _ _ := by simp [st, e₁, e₂, g]
  checkAccess _ _ h := by simp [st, e₁, e₂, g] at h

/-- The trace: another thread's test at thread `0`, then its landing. -/
def tr13 : List RunStep :=
  [⟨false, fun _ => 0, fun _ => 0, st e₁ m₀⟩,
    ⟨false, fun q => if q = 0x40 then 1 else 0, fun _ => 0, st e₂ m₀⟩]

/-- **It is a `GRunS.Seq` run** of the call's (no own step). -/
theorem seq13 : GRunS.Seq A [] Q0 Q0 Q0 0 hfB [] (st e₀ m₀) tr13 :=
  .env envR1 (.env envR2 (.done _ _))

/-- **...whose first step breaks `RelFrame`**: not `EnvFramed`. -/
theorem not_framed13 : ¬ RunStep.EnvFramed 0 (st e₀ m₀) tr13 := fun h => by
  obtain ⟨h1, -⟩ := h
  exact RelFrame.not_open (a := 0x40) rfl (h1 rfl)

/-- **...and no `SeqR` run, at any phases** (`EnvE_R`'s `RelFrame`). -/
theorem no_seqR13 {φ φₑ : PhaseR} : ¬ SeqR A [] Q0 Q0 Q0 0 hfB [] φ (st e₀ m₀) tr13 φₑ :=
  env_open_rejected rfl

end T13

/-! ## D1: a fresh check after a skipped retain -/

namespace D1

open LeanObjectModelTests.StaleInc (LS pInc held_inc)
open T13 (heapx_none Vw_eq unsh)

/-- The call holding nothing. -/
def mz : Nat → Nat := fun _ => 0

/-- The box at `LEAN_RC_STICKY_DROP - 1`, its one held reference thread
`1`'s, parked in that thread's release record (its test passed earlier,
above `LEAN_RC_STICKY_DROP`). -/
def d₀ : GState :=
  ⟨Vw (SD - 1) gx, rdR (SD - 1), heldOf [(0x40, 1)], LS (SD - 1), [], [], [], [], [],
    [.release 1 0x40]⟩

/-- The call's retain as modelled at the current count: the write
`LEAN_RC_STICKY_DROP - 2`. -/
def d₁ : GState :=
  ⟨Vw (SD - 2) gx, setRcBytes (rdR (SD - 1)) (SD - 2), heldOf [(0x40, 2)],
    LS (SD - 1) ++ List.replicate (incSkipped (RelySteps.box (SD - 1)).1.rc 1) (.skippedInc 0x40),
    [], [], [], [], [], [.release 1 0x40]⟩

/-- Its stale test read a frozen count and skipped: the write undone, a
skip recorded, the call holding the new reference. -/
def d₂ : GState :=
  ⟨Vw (SD - 1) gx, setRcBytes (setRcBytes (rdR (SD - 1)) (SD - 2)) (SD - 1), heldOf [(0x40, 2)],
    (LS (SD - 1) ++ List.replicate (incSkipped (RelySteps.box (SD - 1)).1.rc 1) (.skippedInc 0x40)) ++
      [.skippedInc 0x40], [], [], [], [], [], [.release 1 0x40]⟩

/-- Thread `1`'s add landed: the count `LEAN_RC_STICKY_DROP`, its parked
reference spent, the ledger as it was. -/
def d₃ : GState :=
  { d₂ with V := Vw SD gx, rd := setRcBytes d₂.rd SD,
            held := fun q => heldOf [(0x40, 2)] q - if q = 0x40 then 1 else 0, pend := [] }

def u₀ : RunState := ⟨d₀, mz, fun _ => False, fun _ => False⟩
def u₂ : RunState := ⟨d₂, pInc, fun _ => False, fun _ => False⟩
def u₃ : RunState := ⟨d₃, pInc, fun _ => False, fun _ => False⟩

theorem incSk : incSkipped (RelySteps.box (SD - 1)).1.rc 1 = 0 := by decide

theorem pendRel₀ : d₀.pendRel 0x40 = 1 := by simp [GState.pendRel, d₀, PendingOp.releases]
theorem pendRel₂ : d₂.pendRel 0x40 = 1 := by simp [GState.pendRel, d₂, PendingOp.releases]
theorem pendRel₃ : d₃.pendRel 0x40 = 0 := by simp [GState.pendRel, d₃, d₂]

theorem inv_d₀ : d₀.Inv :=
  ⟨globalCount_of_check (l := lw (SD - 1) gx) (hl := [(0x40, 1)]) (L := LS (SD - 1)) (by decide),
    fun _ h => by cases h⟩

theorem inc_d₁ : IncRefN 0x40 1 d₀.V d₀.rd (.ok (d₁.V, d₁.rd)) :=
  ⟨RelySteps.box (SD - 1), rfl, by
      show Vw (SD - 2) gx = { Vw (SD - 1) gx with
        heap := (Vw (SD - 1) gx).heap.setRc 0x40 (incRefN (RelySteps.box (SD - 1)).1.rc 1) }
      rw [show incRefN (RelySteps.box (SD - 1)).1.rc 1 = SD - 2 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem prim_d : EnvPrim A (fun _ => 0) pInc d₀ d₁ := by
  have hp : Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) d₀ d₁.V d₁.rd d₁.L :=
    .incRefN (o := RelySteps.box (SD - 1)) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ gx_extent (by unfold RcRange; decide))
      (fun _ _ _ => LeanObjectModelTests.GetSplit.apart_Vw _ _ gx_extent) (by decide) inc_d₁
  obtain ⟨o, ho, hinv⟩ := inv_d₀.incRefN (a := 0x40) (n := 1) List.not_mem_nil
    (fun o ho => by cases ho; unfold RcRange; decide) inc_d₁
  cases ho
  refine ⟨hp, funext held_inc, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have e : heldOf [(0x40, 2)] = fun c => d₀.held c + if c = 0x40 then 1 else 0 :=
    funext fun q => by rw [held_inc]; try simp [d₀, pInc]
  unfold GState.Inv; rw [show d₁.held = heldOf [(0x40, 2)] from rfl, e]; exact hinv

/-- **The stale skip at the tight cut** (`IncAdjust.skip`): back to
`LEAN_RC_STICKY_DROP - 1`, with thread `1`'s release in flight
`(LEAN_RC_STICKY_DROP - 1) + 1 = LEAN_RC_STICKY_DROP`. -/
theorem skip_d : IncAdjust A d₀.V.heap d₀.L d₀.pendRel d₀.D PendingOp.staleCheck []
    d₁.V d₁.rd d₁.L d₁.pend d₂.V d₂.rd d₂.L d₂.pend :=
  .skip (o := RelySteps.box (SD - 2)) (o₀ := RelySteps.box (SD - 1)) List.not_mem_nil rfl rfl
    (by decide) (by decide) (by decide) (by rw [pendRel₀]; decide)
    (countWord_Vw _ _ gx_extent (by unfold RcRange; decide))
    (LeanObjectModelTests.GetSplit.apart_Vw _ _ gx_extent)
    ⟨RelySteps.box (SD - 2), rfl, by
        show Vw (SD - 1) gx = { Vw (SD - 2) gx with
          heap := (Vw (SD - 2) gx).heap.setRc 0x40 ((RelySteps.box (SD - 2)).1.rc + 1) }
        rw [show (RelySteps.box (SD - 2)).1.rc + 1 = SD - 1 by decide, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem stale_d : StaleSkip A 0x40 1 d₀ d₂ :=
  ⟨Nat.le_refl _, d₁, prim_d, .tail .refl skip_d, rfl, rfl, rfl, rfl, rfl, rfl, by
    simp [d₀, d₂, incSk]⟩

/-- The call reaches the box through `gx`'s persistent slot. -/
theorem accessD {hf' : Nat → Nat} (s : RunState) (hV : s.g.V = Vw (SD - 1) gx)
    (hD : s.g.D = []) (hL : s.g.L.count (.stale 0x100 0x40) = 0) : CallAccessible hf' s 0x40 :=
  .edge (y := 0x100) (o := gx)
    (.root (.inr ⟨⟨gx, by rw [hV]; rfl, rfl⟩, by rw [hD]; exact List.not_mem_nil⟩))
    (by rw [hV]; rfl) (by rw [hL]; decide) trivial

/-- **The call's skipped retain** (`OwnStepS.staleSkip`): the call gains
one reference, the count back where it was. -/
theorem own_skip {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Q0 Q0 0 cw hf (fun _ => 0) pInc u₀ u₂ :=
  .staleSkip stale_d rfl rfl (accessD u₀ rfl rfl (by decide)) (funext fun q => by
    show pInc q = mz q + pInc q; simp [mz]) rfl rfl (GState.callIdle_nil rfl)

theorem updD : RcUpdate (fun rc => rc + 1) 0x40 (Vw (SD - 1) gx) d₂.rd (Vw SD gx)
    (setRcBytes d₂.rd SD) :=
  ⟨RelySteps.box (SD - 1), rfl, by
      show Vw SD gx = { Vw (SD - 1) gx with
        heap := (Vw (SD - 1) gx).heap.setRc 0x40 ((RelySteps.box (SD - 1)).1.rc + 1) }
      rw [show (RelySteps.box (SD - 1)).1.rc + 1 = SD by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ _ (rcBytes ((RelySteps.box (SD - 1)).1.rc + 1))
      rw [show (RelySteps.box (SD - 1)).1.rc + 1 = SD by decide]
      exact setRcBytes_at _ _⟩

theorem relD : PendStepX A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) d₂ d₃ :=
  .relCommit (t := 1) (a := 0x40) (o := RelySteps.box (SD - 1)) (List.mem_singleton_self _)
    (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw (SD - 1) gx gx_extent (by unfold RcRange; decide))
    (LeanObjectModelTests.GetSplit.apart_Vw _ _ gx_extent) updD
    rfl rfl rfl rfl rfl rfl rfl (by decide)

theorem le2 (q : Nat) : single 0x40 q + pInc q ≤ heldOf [(0x40, 2)] q := by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [pInc, heldOf, List.lookup, single, beq_false_of_ne h, h]

/-- **Thread `1`'s add lands** (`PendStepX.relCommit` at `t = 1`): an
`OtherStepT` step, its parked reference spent, the count
`LEAN_RC_STICKY_DROP`. -/
theorem envD {cw : Nat → Prop} :
    OtherStepT A [] Q0 Q0 0 cw hf (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) u₂ u₃ where
  step := .pending relD fun _ _ _ _ _ hq => hq.elim
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    have := le2 q
    show (if q = 0x40 then 1 else 0) + pInc q + 0 ≤ heldOf [(0x40, 2)] q
    have : (if q = 0x40 then 1 else 0) = single 0x40 q := by
      by_cases h : q = 0x40 <;> simp [single, h]
    omega
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : u₃.g.pendHeld q = 0 := by simp [GState.pendHeld, u₃, d₃]
    have h2 : u₃.g.winHeld q = 0 := by simp [GState.winHeld, u₃, d₃]
    have h2' : u₂.g.winHeld q = 0 := by simp [GState.winHeld, u₂, d₂, PendingOp.winParked]
    have h3 : u₂.g.L.count (.incPending q) = 0 := by simp [u₂, d₂, LS, incSk]
    have h3' : u₃.g.L.count (.incPending q) = 0 := by simp [u₃, d₃, d₂, LS, incSk]
    rw [h1, h2, h2', h3, h3']
    have := le2 q
    have : (if q = 0x40 then 1 else 0) = single 0x40 q := by
      by_cases h : q = 0x40 <;> simp [single, h]
    show (if q = 0x40 then 1 else 0) + pInc q + 0 + 0 + 0 + 0 ≤
      heldOf [(0x40, 2)] q + min (0 + (0 - 0)) (0 - 0)
    omega
  mine_eq := rfl
  access x _ := by
    by_cases e : x = 0x40
    · subst e
      exact .inr (.inl (.edge (y := 0x100) (o := gx) (.root (.inr ⟨⟨gx, rfl, rfl⟩, List.not_mem_nil⟩))
        rfl (by decide) trivial))
    · by_cases e' : x = 0x100
      · subst e'; exact .inr (.inl (.root (.inr ⟨⟨gx, rfl, rfl⟩, List.not_mem_nil⟩)))
      · exact .inl (heapx_none e e')
  stores x o' y hx hlt := by
    change (Vw SD gx).heap x = some o' at hx
    rcases Vw_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (Nat.lt_irrefl _)
  notHeld x o ho hun _ := by
    rw [unsh (rc := SD - 1) ho (by decide) (by decide)] at hun; cases hun
  visibleGain x o o' y ho _ _ hun _ := by
    rw [unsh (rc := SD - 1) ho (by decide) (by decide)] at hun; cases hun
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, u₂, d₂, PendingOp.writer?] at hw
  callMarks := rfl
  pend_eq := .inr (.inl (.inl relD))
  pendFrame op hop y hy := by
    have : op = .release 1 0x40 := by simpa [u₂, d₂] using hop
    subst this
    simp [PendingOp.keptAt, PendingOp.nodes] at hy
  callChecks _ := by simp [u₂, u₃, d₂, d₃]
  callWriters _ _ := by simp [u₂, u₃, d₂, d₃]
  checkAccess _ _ h := by simp [u₂, u₃, d₂, d₃] at h

/-- Thread `1`'s landing leaves the call's releases alone. -/
theorem frameD : RelFrame 0 u₂ u₃ := fun b => ⟨by simp [u₂, u₃, d₂, d₃], rfl, rfl⟩

/-- **The run**: the call's skipped retain, then thread `1`'s landing; a
`SeqR` run at `idle`. -/
theorem runD : SeqR A [] Q0 Q0 Q0 0 hf [] .idle u₀
    [⟨true, fun _ => 0, pInc, u₂⟩, ⟨false, fun q => if q = 0x40 then 1 else 0, fun _ => 0, u₃⟩]
    .idle :=
  .own (Or.inl ⟨rfl, rfl, own_skip⟩) (fun _ h => by simp [u₀, d₀] at h)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, u₀, d₀, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, u₀, d₀, PendingOp.writer?] at hw)
    (.env envD (And.intro rfl frameD) (.done _ _ _))

/-- **The bound at both cuts**: after the skip, the count and the release
in flight make `LEAN_RC_STICKY_DROP`; after the landing, the count alone;
the ledger and the call's new reference kept by the landing. -/
theorem boundsD :
    (∃ o, d₂.V.heap 0x40 = some o ∧ o.1.rc + d₂.pendRel 0x40 = SD) ∧
      (∃ o, d₃.V.heap 0x40 = some o ∧ o.1.rc + d₃.pendRel 0x40 = SD) ∧
      d₃.L = d₂.L ∧ u₃.mine 0x40 = 1 ∧ (.skippedInc 0x40 : InFlight) ∈ d₃.L :=
  ⟨⟨RelySteps.box (SD - 1), rfl, by rw [pendRel₂]; decide⟩,
    ⟨RelySteps.box SD, rfl, by rw [pendRel₃]; decide⟩, rfl, rfl, by simp [d₃, d₂]⟩

/-- **`LedgerWF` holds after the skip, tight.** -/
theorem ledgerWF_d₂ : d₂.LedgerWF :=
  LeanObjectModelTests.StaleInc.ledgerWF_LS d₂ (SD - 1) (by decide) 0x40 (by decide)
    fun o ho _ => by cases ho; rw [pendRel₂]; decide

/-- **The call's fresh check after the landing fails**: the count is
`LEAN_RC_STICKY_DROP`, at the never-freed test's edge, below the check's
band, whatever count the check would record (`OwnRel.check_range`). -/
theorem no_check_D {W : List Nat} {rcT : Int} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf W (.check 0x40 rcT) c p u₃ s₁ := fun h => by
  obtain ⟨o, ho, hr, lo, -⟩ := h.check_range
  have e : u₃.g.V.heap 0x40 = some (RelySteps.box SD) := rfl
  rw [e] at ho
  cases ho
  have : (RelySteps.box SD).1.rc = SD := rfl
  have : SD = Layout.rcStickyDrop := rfl
  omega

/-- **Counterpart: with a second release in flight on the box the skip
breaks `LedgerWF`**: thread `2`'s record too, the count and the releases
in flight exceed `LEAN_RC_STICKY_DROP`, `(LEAN_RC_STICKY_DROP - 1) + 2`. -/
theorem two_rel_ledger :
    ¬ ({ d₂ with held := heldOf [(0x40, 3)], pend := [.release 1 0x40, .release 2 0x40] } :
      GState).LedgerWF := fun h => by
  have := h.bound 0x40 (RelySteps.box (SD - 1)) rfl (.inl (by simp [d₂]))
  revert this; decide

end D1

/-! ## Test 5: no final without the box's block -/

/-- The leaf's view with its block missing. -/
def VFn : AllocView := { VF with blocks := [] }

/-- **No drop domain without the block** (`DropFrees`' `AllocBacked`): the
leaf the drop exhausts is backed by no block. -/
theorem no_pre_unbacked {rd : ByteReader} :
    ¬ DropPreGlobal A heldF (single 0x40) [] [] 0x40 VFn rd := fun h => by
  obtain ⟨-, -, -, -, -, hfr⟩ := h
  have hx : DropExhausts VFn.heap 0x40 0x40 :=
    .mk (n := 1) [] rfl (by decide) List.nodup_nil (fun _ h => nomatch h) (by simp [edgesFrom])
  obtain ⟨-, hb, -⟩ := hfr 0x40 hx _ rfl
  simp [AllocBacked, VFn, VF, RelySteps.box] at hb

/-- The count word reads the same without the block. -/
theorem countWord_N {rd : ByteReader} (hV : VF.WF A rd) : CountWordAt A VFn rd 0x40 := by
  obtain ⟨o, h1, h2, h3, h4, h5, h6⟩ := hV.countWordAt (c := 0x40) rfl
  exact ⟨o, h1, h2, h3, h4, h5, fun h => let ⟨a1, a2, _⟩ := h6 h; ⟨a1, a2, fun _ h => nomatch h⟩⟩

/-- The leaf at `-1`, its block missing, the call holding its reference. -/
def sN (rd : ByteReader) : RunState := ⟨{ (sO rd).g with V := VFn }, heldF, fun _ => False, fun _ => False⟩

/-- After the check: the record in flight, the call holding nothing. -/
def sN₁ (rd : ByteReader) : RunState :=
  ⟨{ (sN rd).g with pend := .release 0 0x40 :: (sN rd).g.pend },
    fun q => (sN rd).mine q - single 0x40 q, fun _ => False, fun _ => False⟩

/-- **The check opens there** (`SeqR.open_progress`): it reads the count
word, not the block. -/
theorem open_N {rd : ByteReader} (hV : VF.WF A rd) (t : Bool) :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (sN rd) [⟨true, fun _ => 0, fun _ => 0, sN₁ rd⟩]
      (.rel 0x40 (-1) t) :=
  SeqR.open_progress (A := A) (Ψ := []) (Q₀ := Q0) (Q := Q0) (P := Q0)
    (hf := hf) (W := []) (s := sN rd) (a := 0x40) (rcT := -1) (o := RelySteps.box (-1)) t
    (by decide) (by simp [GState.releasers, sN, sO, sF]) List.not_mem_nil rfl rfl
    (countWord_N hV) (by decide) (by decide) (show 1 ≤ heldF 0x40 by decide)
    (GState.callIdle_nil rfl)
    (fun _ _ => List.not_mem_nil) (fun b => by simp [sN, sO, sF])

/-- **...and cannot finish by `final`**: the record in flight, the leaf at
`-1`, its block missing, the drop has no domain (`no_pre_unbacked`). -/
theorem no_final_unbacked {rd : ByteReader} {W : List Nat} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf W (.final 0x40) c p (sN₁ rd) s₁ := fun h => by
  cases h with
  | final _ _ _ pre => exact no_pre_unbacked pre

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
