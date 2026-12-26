/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnRelDisc
import LeanObjectModelTests.OP3Writers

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
- **The same on a certified window** (test 7, `W7`, `W7S`): with the
  call's record on the box at `-4` certified (`cert_W`) and the call
  still holding a reference, the record's landing is a `SeqR` step on the
  certificate (`land_W`, `SeqR.land_progress`); the call's own drop of
  its other reference, an own edge at `idle` (`idle_W`), is none in the
  window (`in_window_W`). A writer the trace itself starts, the call
  keeping a spare reference in the split band (`start_idle`,
  `start_seqR`): the check on that reference is available with the
  writer excluded from the index (`check_unindexed`), and none after the
  start, the writer's destination in the index (`start_no_check`).
- **Multiplicity and provenance** (test 8): two records of the call's on
  the box admit no certificate (`two_records`); the `+2` leaf with one
  record and the discipline (`OwnRelDisc.unpark_unshared`) is no endpoint
  of a discipline-seeded opening stretch (`sU_no_open`, `SeqR.open_shared`).
- **The embedding** (test 13): the whole drop's one-step `GRunS.Seq` run
  is a `SeqR` one at `idle` (`whole_seqR`, `SeqR.of_seq`), and so is
  `T5`'s framed drop of another thread's (`Lib`); an edge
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
  (`no_check_D`); from the balanced source with a second release in
  flight no stale skip of the retain exists (`no_skip₂`, `adj_le`).
- **The parked final after another thread's drop** (test 5, `T5`): the
  call's check opens at `-2` (`open_T`), another thread's live drop to
  `-1` is an `OtherStepT` step keeping `RelFrame` (`envT`), the stretch
  is the certificate at `-1` though the test read `-2` (`cert_T`), and
  the call's record lands as the final drop (`final_T`): a three-step
  `SeqR` run from `idle` to `idle`.
- **The final's cascade reaching a sticky child** (test 5, `T5S`): the
  parent at `-1` freed by the call's final landing, its child at
  `LEAN_RC_STICKY_DROP` left where it was and its one skipped edge on the
  ledger, exactly `[.skippedDrop 0x80]` (`cascade`, `DropSkips.perm`).
- **No final without the box's block** (test 5): with the leaf's block
  missing the check still opens the release (`open_N`: it reads the
  count word), but the drop has no domain (`no_pre_unbacked`,
  `AllocBacked`), so `OwnRel.final` lands nothing there
  (`no_final_unbacked`).
- **The library on the fixtures** (`Lib`): the discipline seeded at
  `W7`'s and `T5`'s sources and kept by the check (`SeqR.own_disc`,
  `SeqR.disc_all`); the landing from it on the certificate
  (`land_disc_W`, `SeqR.land_progress_disc`); every `OpenCert` fact
  read at `W7.cert_W`; `T5`'s stretch read back (`SeqR.head_check`,
  `SeqR.env_tail`) and its target kept shared (`OtherStepT.shared_rel`,
  `SeqR.env_shared`, `SeqR.open_shared`); the whole drop's run with the
  old own edges (`SeqR.old_seq`, `SeqR.of_old`).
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
def sO (rd : ByteReader) : RunState := ⟨(sF rd []).g, heldF, fun _ => False, fun _ => False, none⟩

/-- After the check: the record in flight, the call holding nothing. -/
def sO₁ (rd : ByteReader) : RunState :=
  ⟨{ (sO rd).g with pend := .release 0 0x40 :: (sO rd).g.pend },
    fun q => (sO rd).mine q - single 0x40 q, fun _ => False, fun _ => False, none⟩

theorem heldF_ne {q : Nat} (h : q ≠ 0x40) : heldF q = 0 := by
  have hb : (q == 0x40) = false := beq_false_of_ne h
  simp [heldF, heldOf, List.lookup, hb]

/-- The leaf's state, the call holding its reference, is the
discipline's. -/
theorem discO {rd : ByteReader} (hV : VF.WF A rd) : Discipline Q0 hf (sO rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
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
    (fun _ _ => List.not_mem_nil) (fun b => by simp [sO, sF]) rfl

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
    h.disc ((DisciplineS.iff_nil rfl).mpr (discO hV)) (fun _ h => h) (fun _ h => h.elim)⟩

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
      ⟨gW', m₁, fun _ => False, fun _ => False, none⟩ .idle :=
  Or.inl ⟨rfl, rfl, whole_ownStep⟩

/-- **...but none in an open release's window**: the window's own edges
land the call's record, which the drop's source does not hold. -/
theorem whole_in_window {t : Bool} {φ₁ : PhaseR} :
    ¬ OwnE_R A [] Q0 Q0 0 hf [] (.rel 0x40 (SD + 1) t) (single 0x40) (fun _ => 0)
      (st (gR SD 2 []) m₀) ⟨gW', m₁, fun _ => False, fun _ => False, none⟩ φ₁ := fun h => by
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
        m₁, fun _ => False, fun _ => False, none⟩ .idle :=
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
          fun _ => False, fun _ => False, none⟩⟩] (.rel 0x40 (-4) t) := fun h => by
  cases h with
  | own _ seqCheck => exact stale_rejected seqCheck

/-! ## Test 8: multiplicity and provenance -/

/-- **Two records of the call's on the box admit no certificate**
(`OpenCert.count_release`). -/
theorem two_records {W : List Nat} {a : Nat} {rcT : Int} {t : Bool} :
    ¬ OpenCert A [] Q0 Q0 Q0 0 hf W (st (gR SD 2 [.release 0 0x40, .release 0 0x40]) m₁)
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
      [⟨true, single 0x40, fun _ => 0, ⟨gW', m₁, fun _ => False, fun _ => False, none⟩⟩] :=
  .own whole_ownStep (fun b hb => by simp [st, gR] at hb) (fun ⟨_, hw, _⟩ => by
      simp [GState.writers, st, gR] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, st, gR] at hw) (.done _ _)

/-- **It is a `SeqR` run at `idle`** (`SeqR.of_seq`: no other thread's
step to frame). -/
theorem whole_seqR :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (st (gR SD 2 []) m₀)
      [⟨true, single 0x40, fun _ => 0, ⟨gW', m₁, fun _ => False, fun _ => False, none⟩⟩] .idle :=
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

namespace T13

/-- The caller's one reference to the box. -/
abbrev hfB : Nat → Nat := heldOf [(0x40, 1)]

/-- The box at `-4`, three references held: the call's, the caller's and
another thread's. -/
def e₀ : GState := g (-4) []

/-- Another thread's test passed, attributed to the call's thread: a
release record `.release 0 0x40` in flight. -/
def e₁ : GState := g (-4) [.release 0 0x40]

/-- Its add landed: the count `-3`, one reference fewer, the record
spent. -/
def e₂ : GState :=
  { g (-4) [] with V := Vw (-3) gx, rd := setRcBytes (rdR (-4)) (-3),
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
  .relCheck (t := 0) (a := 0x40) (o := RelySteps.box (-4)) (by decide)
    (by simp [GState.releasers, e₀, g]) List.not_mem_nil rfl
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide)) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem updC : RcUpdate (fun rc => rc + 1) 0x40 (Vw (-4) gx) (rdR (-4)) (Vw (-3) gx)
    (setRcBytes (rdR (-4)) (-3)) :=
  ⟨RelySteps.box (-4), rfl, by
      show Vw (-3) gx = { Vw (-4) gx with
        heap := (Vw (-4) gx).heap.setRc 0x40 ((RelySteps.box (-4)).1.rc + 1) }
      rw [show (RelySteps.box (-4)).1.rc + 1 = -3 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ _ (rcBytes ((RelySteps.box (-4)).1.rc + 1))
      rw [show (RelySteps.box (-4)).1.rc + 1 = -3 by decide]
      exact setRcBytes_at _ _⟩

theorem relCm : PendStepX A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) e₁ e₂ :=
  .relCommit (t := 0) (a := 0x40) (o := RelySteps.box (-4)) (List.mem_singleton_self _)
    (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide))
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
  callWin := rfl
  callWinRec _ h := by simp [st, e₀, g] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, st, e₀, e₁, g] at hl ⊢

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
    change (Vw (-3) gx).heap x = some o' at hx
    rcases Vw_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (Nat.lt_irrefl _)
  notHeld x o ho hun _ := by
    rw [unsh (rc := -4) ho (by decide) (by decide)] at hun; cases hun
  visibleGain x o o' y ho _ _ hun _ := by
    rw [unsh (rc := -4) ho (by decide) (by decide)] at hun; cases hun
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
  callWin := rfl
  callWinRec _ h := by simp [st, e₁, g] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, st, e₁, e₂, g] at hl ⊢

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

/-! ## Test 7 on a certified window -/

namespace W7

/-- The call's two references to the box at `-4` (a third another
thread's). -/
abbrev m2 : Nat → Nat := heldOf [(0x40, 2)]

def v₀ : RunState := st (g (-4) []) m2

/-- After the check at `-4`: the record in flight, the call holding one
reference still. -/
def v₁ : RunState :=
  ⟨{ v₀.g with pend := .release 0 0x40 :: v₀.g.pend }, fun q => v₀.mine q - single 0x40 q,
    fun _ => False, fun _ => False, none⟩

theorem open_W (t : Bool) :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle v₀ [⟨true, fun _ => 0, fun _ => 0, v₁⟩] (.rel 0x40 (-4) t) :=
  SeqR.open_progress (A := A) (Ψ := []) (Q₀ := Q0) (Q := Q0) (P := Q0)
    (hf := hf) (W := []) (s := v₀) (a := 0x40) (rcT := -4) (o := RelySteps.box (-4)) t
    (by decide) (by simp [GState.releasers, v₀, st, g]) List.not_mem_nil rfl rfl
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide)) (by decide) (by decide)
    (show 1 ≤ m2 0x40 by decide) (GState.callIdle_nil rfl)
    (fun _ _ => List.not_mem_nil) (fun b => by simp [v₀, st, g]) rfl

/-- **The certified window**: the call's record on the box, the call still
holding a reference of its own. -/
theorem cert_W (t : Bool) :
    OpenCert A [] Q0 Q0 Q0 0 hf (v₀.g.callW [] v₁.g) v₁ (.rel 0x40 (-4) t) := by
  refine ⟨v₀, v₁, [], [], ?_, open_W t, ?_, rfl, rfl⟩
  · simp [ClosedEntry, GState.releasers, v₀, st, g]
  · intro _ h; cases h

/-- **The landing on the certificate** (`SeqR.land_progress`): the
record's add, `-4` to `-3`, closing the release. -/
theorem land_W (t : Bool) : ∃ s₁ : RunState, s₁.g.V = Vw (-3) gx ∧
    SeqR A [] Q0 Q0 Q0 0 hf (v₀.g.callW [] v₁.g) (.rel 0x40 (-4) t) v₁
      [⟨true, single 0x40, fun _ => 0, s₁⟩] .idle := by
  obtain ⟨s₁, hV, -, h⟩ := SeqR.land_progress (cert_W t) (o := RelySteps.box (-4))
    (show 1 ≤ heldOf [(0x40, 3)] 0x40 by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide))
    (LeanObjectModelTests.GetSplit.apart_Vw _ _ gx_extent) T13.updC
  exact ⟨s₁, hV, h⟩

/-- After the call's own drop of its other reference, `-4` to `-3`, the
record still in flight. -/
def v₂ : RunState :=
  ⟨{ v₁.g with V := Vw (-3) gx, rd := setRcBytes (rdR (-4)) (-3),
               held := fun q => heldOf [(0x40, 3)] q - single 0x40 q },
    fun q => v₁.mine q + 0 - single 0x40 q, fun _ => False, fun _ => False, none⟩

theorem dec_W : DecRefLive 0x40 (Vw (-4) gx) (rdR (-4)) (.ok (Vw (-3) gx, setRcBytes (rdR (-4)) (-3))) :=
  ⟨RelySteps.box (-4), -3, rfl, by decide, RelySteps.box (-4), rfl, by
      show Vw (-3) gx = { Vw (-4) gx with heap := (Vw (-4) gx).heap.setRc 0x40 (-3) }
      rw [setRc_Vw]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem inv₁ : v₁.g.Inv :=
  ⟨globalCount_of_check (l := lw (-4) gx) (hl := [(0x40, 3)]) (L := []) (by decide),
    fun _ h => by cases h⟩

/-- **The call's own drop of its other reference** (`OwnStepS.prim`,
`PrimX.decRefLive`): the count `-4` to `-3`, the record kept. -/
theorem own_W {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Q0 Q0 0 cw hf (single 0x40) (fun _ => 0) v₁ v₂ := by
  have hp := PrimX.decRefLive (A := A) (s := v₁.g) (a := 0x40) (o := RelySteps.box (-4))
    (rc' := -3) (show 1 ≤ heldOf [(0x40, 3)] 0x40 by decide) rfl (by decide)
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide)) dec_W
  have hL : (v₁.g.L ++ if (rawCount (RelySteps.box (-4)).1.rc).isSome ∧
      (-3 : Int) = (RelySteps.box (-4)).1.rc then [InFlight.skippedDrop 0x40] else []) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  obtain ⟨o, rc', ho, hdec, hG⟩ := GlobalInv.decRefLive inv₁ (a := 0x40)
    (show 1 ≤ heldOf [(0x40, 3)] 0x40 by decide) dec_W
  have e : some (RelySteps.box (-4)) = some o := ho
  cases e
  rw [show decRef (RelySteps.box (-4)).1.rc = some (-3) by decide] at hdec
  cases hdec
  rw [hL] at hG
  refine .prim ⟨hp, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ h => h.elim)
    (fun q => by
      by_cases h : q = 0x40
      · subst h; decide
      · simp [single, h])
    rfl (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl) rfl rfl
  rcases hx with hx | hx
  · by_cases e : x = 0x40
    · subst e; exact .inr (.root (.inl (by decide)))
    · refine absurd ?_ hx
      show (Vw (-3) gx).heap x = (Vw (-4) gx).heap x
      rw [← setRc_Vw (-4) (-3) gx]; simp [LeanHeap.setRc, e]
  · exact absurd hx (Nat.lt_irrefl 0)

/-- **At `idle` it is an own edge** (`GRunS.seqOwn`). -/
theorem idle_W :
    OwnE_R A [] Q0 Q0 0 hf [] .idle (single 0x40) (fun _ => 0) v₁ v₂ .idle :=
  Or.inl ⟨rfl, rfl, own_W⟩

/-- **...but none in the certified window** (`cert_W`): there the call's
only own edges land its record, and this step keeps it. -/
theorem in_window_W {t : Bool} {φ₁ : PhaseR} :
    ¬ OwnE_R A [] Q0 Q0 0 hf (v₀.g.callW [] v₁.g) (.rel 0x40 (-4) t) (single 0x40) (fun _ => 0)
      v₁ v₂ φ₁ := fun h => by
  rcases (rel_lands h).2 with hr | hr
  · cases hr with
    | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp => exact absurd hp (by decide)
  · cases hr with
    | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp => exact absurd hp (by decide)

end W7

/-! ## Test 7: a writer the trace starts blocks the check -/

namespace W7S

open LeanObjectModelTests.OP3Writers (sE₀ sE₁ gE₀ gE₁ Wf start_f own_of park₀ park₁ mineE mineE_eq SE)
open LeanObjectModelTests.ArrayGlobal (countWordAt_ofList)

/-- The call's references: the writer's array and argument, and a spare
one to `SE` (`0x500`, at `-1`, in the split band). -/
def mS₀ : Nat → Nat := heldOf [(0x100, 1), (0x300, 1), (0x500, 1)]

/-- After the start: the spare reference alone (the others parked). -/
def mS₁ : Nat → Nat := heldOf [(0x500, 1)]

def sS₀ : RunState := { sE₀ with mine := mS₀ }
def sS₁ : RunState := { sE₁ with mine := mS₁ }

theorem mS₀_eq (q : Nat) : mS₀ q = mineE q + if q = 0x500 then 1 else 0 := by
  rw [mineE_eq]
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x300
  · subst b; decide
  by_cases c : q = 0x500
  · subst c; decide
  simp [mS₀, heldOf, List.lookup, beq_false_of_ne a, beq_false_of_ne b, beq_false_of_ne c, a, b, c]

theorem mS₁_eq (q : Nat) : mS₁ q = if q = 0x500 then 1 else 0 := by
  by_cases c : q = 0x500
  · subst c; decide
  simp [mS₁, heldOf, List.lookup, beq_false_of_ne c, c]

/-- **The call's writer start, the spare reference kept** (as
`OP3Writers.own_start`, thread `1`). -/
theorem own_startS {cw : Nat → Prop} [DecidablePred cw] (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A [] (fun _ => False) Q0 1 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) sS₀ sS₁ :=
  .writer start_f (own_of hcw fun op hop => by
      simp only [sS₀, sS₁, sE₀, sE₁, gE₀, gE₁, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gE₁.callPark _ q ≤ mS₀ q + gE₀.callPark _ q + 0
      rw [park₁ hcw, park₀, mS₀_eq, mineE_eq]; omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ _ _ => by
      obtain rfl : w = Wf := by simpa [sS₁, sE₁, gE₁] using hw
      exact ⟨_, rfl, rfl⟩)
    (funext fun q => by
      show mS₁ q = mS₀ q + gE₀.callPark _ q + 0 - 0 - gE₁.callPark _ q
      rw [park₁ hcw, park₀, mS₀_eq, mineE_eq, mS₁_eq]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem callW_start : gE₀.callW [] gE₁ = [0x100] := by
  simp [GState.callW, GState.writers, gE₀, gE₁, PendingOp.writer?, Wf]

/-- **It is an own edge at `idle`, and a one-step `SeqR` prefix.** -/
theorem start_idle :
    OwnE_R A [] Q0 Q0 1 (fun _ => 0) [] .idle (fun _ => 0) (fun _ => 0) sS₀ sS₁ .idle :=
  Or.inl ⟨rfl, rfl, own_startS fun d => by
    show d ∈ ([] : List Nat) ∨ d ∈ gE₀.callW [] gE₁ ↔ d = 0x100
    rw [callW_start]; simp⟩

theorem start_seqR :
    SeqR A [] Q0 Q0 Q0 1 (fun _ => 0) [] .idle sS₀ [⟨true, fun _ => 0, fun _ => 0, sS₁⟩] .idle :=
  .own start_idle (fun b hb => by simp [sS₀, sE₀, gE₀] at hb)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sS₀, sE₀, gE₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, sS₀, sE₀, gE₀] at hw) (.done _ _ _)

/-- **The check on the spare reference is available with the writer
excluded from the index** (`SeqR.open_progress` at `W = []`). -/
theorem check_unindexed (t : Bool) :
    SeqR A [] Q0 Q0 Q0 1 (fun _ => 0) [] .idle sS₁
      [⟨true, fun _ => 0, fun _ => 0, ⟨{ sS₁.g with pend := .release 1 0x500 :: sS₁.g.pend },
        fun q => sS₁.mine q - single 0x500 q, sS₁.mineTok, sS₁.hfTok, sS₁.callWin⟩⟩] (.rel 0x500 (-1) t) :=
  SeqR.open_progress (A := A) (Ψ := []) (Q₀ := Q0) (Q := Q0) (P := Q0)
    (hf := fun _ => 0) (W := []) (s := sS₁) (a := 0x500) (rcT := -1) (o := SE) t
    (by decide) (by simp [GState.releasers, sS₁, sE₁, gE₁, gE₀, PendingOp.releaser?]) List.not_mem_nil rfl rfl
    (countWordAt_ofList rfl (by decide) (by unfold RcRange; decide) (by decide) (by decide)
      (by decide) (by simp) (by decide))
    (by decide) (by decide) (show 1 ≤ mS₁ 0x500 by decide) (GState.callIdle_nil rfl)
    (fun _ _ => List.not_mem_nil) (fun b => by simp [sS₁, sE₁, gE₁, gE₀]) rfl

/-- **After the start the same check opens no release**: the index the
trace reaches holds the writer's destination (`GState.callW`), and the
check excludes it (`OwnRel.check`'s `noWriter`): no `SeqR` run of the
start and then an own step ends in an open release. -/
theorem start_no_check {a : Nat} {rcT : Int} {t : Bool} {c p : Nat → Nat} {s₂ : RunState} :
    ¬ SeqR A [] Q0 Q0 Q0 1 (fun _ => 0) [] .idle sS₀
      [⟨true, fun _ => 0, fun _ => 0, sS₁⟩, ⟨true, c, p, s₂⟩] (.rel a rcT t) := fun h => by
  cases h with
  | own step₁ _ _ _ rest =>
    cases rest with
    | own step₂ _ _ _ rest₂ =>
      cases rest₂
      rcases step₁ with ⟨-, rfl, -⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, h0, -⟩
      · rcases step₂ with ⟨-, h0, -⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, h0, -⟩
        · cases h0
        · refine hr.check_noWriter Wf
            (by simp [GState.writers, sS₁, sE₁, gE₁, PendingOp.writer?]) ?_
          show Wf.dst ∈ gE₀.callW [] gE₁
          rw [callW_start]; exact List.mem_singleton_self _
        · cases h0
      · cases hr with
        | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp => simp [sS₁, sS₀, sE₁, sE₀, gE₁, gE₀] at hp
      · cases h0

end W7S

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

def u₀ : RunState := ⟨d₀, mz, fun _ => False, fun _ => False, none⟩
def u₂ : RunState := ⟨d₂, pInc, fun _ => False, fun _ => False, none⟩
def u₃ : RunState := ⟨d₃, pInc, fun _ => False, fun _ => False, none⟩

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
    show pInc q = mz q + pInc q; simp [mz]) rfl rfl (GState.callIdle_nil rfl) rfl rfl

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
  callWin := rfl
  callWinRec _ h := by simp [u₂, d₂] at h
  noCallLoan op hl := by cases op <;> simp [PendingOp.callLent, u₂, u₃, d₂, d₃] at hl ⊢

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

/-- The two-park source: the box at `LEAN_RC_STICKY_DROP - 1`, its two
held references threads `1`'s and `2`'s, each parked in its release
record (the correction one lower for the second reference). -/
def d₀₂ : GState :=
  ⟨Vw (SD - 1) gx, rdR (SD - 1), heldOf [(0x40, 2)], [.reset 0x40 (-(SD - 1) - 3)], [], [], [], [],
    [], [.release 1 0x40, .release 2 0x40]⟩

/-- **It balances** (`GlobalCount`). -/
theorem inv_d₀₂ : d₀₂.Inv :=
  ⟨globalCount_of_check (l := lw (SD - 1) gx) (hl := [(0x40, 2)])
    (L := [.reset 0x40 (-(SD - 1) - 3)]) (by decide), fun _ h => by cases h⟩

theorem pendRel₀₂ : d₀₂.pendRel 0x40 = 2 := by
  simp [GState.pendRel, d₀₂, PendingOp.releases]

/-- Along the stale adjustments after the retain, the count stays at most
`LEAN_RC_STICKY_DROP - 2`: a skip on the box needs its count and the two
releases in flight at most `LEAN_RC_STICKY_DROP` (`IncAdjust.skip`), and
there is no check to pass. -/
theorem adj_le {V rd L V' rd' L'} {P P' : List PendingOp}
    (h : IncAdjusts A d₀₂.V.heap d₀₂.L d₀₂.pendRel d₀₂.D PendingOp.staleCheck [] V rd L P V' rd' L' P') :
    (∀ o, V.heap 0x40 = some o → o.1.rc ≤ SD - 2) → ∀ o, V'.heap 0x40 = some o → o.1.rc ≤ SD - 2 := by
  induction h with
  | refl => exact id
  | tail _ step ih =>
    intro h0 o ho
    cases step with
    | pass _ _ _ _ _ _ _ _ _ hrec _ => cases hrec
    | skip _ ho' _ _ _ _ hbound _ _ hup =>
      obtain ⟨o₁, ho₁, hV', -, -⟩ := hup
      rw [hV'] at ho
      simp only [LeanHeap.setRc] at ho
      split at ho
      · rename_i e
        subst e
        rw [ho'] at ho₁; cases ho₁
        rw [ho'] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        subst ho
        rw [pendRel₀₂] at hbound
        have : SD = Layout.rcStickyDrop := rfl
        dsimp only
        omega
      · exact ih h0 o ho

/-- **Counterpart: with a second release in flight the skip is not
available** (the stale-adjustment budget): from the balanced two-park
source, no stale skip of a retain, `(LEAN_RC_STICKY_DROP - 2) + 1 + 2`
exceeding `LEAN_RC_STICKY_DROP`. -/
theorem no_skip₂ {s' : GState} : ¬ StaleSkip A 0x40 1 d₀₂ s' := fun h => by
  have hheap := h.heap_eq
  obtain ⟨-, g₁, hp, ha, -⟩ := h
  obtain ⟨o, -, ho, -, -, -, -, hi, -⟩ := prim_incRefN rfl rfl (Nat.le_refl 1) hp.1
  obtain ⟨o₂, hb, hV, -⟩ := hi
  rw [ho] at hb; cases hb
  have e : some (RelySteps.box (SD - 1)) = some o := ho
  cases e
  have h1 : ∀ o', g₁.V.heap 0x40 = some o' → o'.1.rc ≤ SD - 2 := fun o' ho' => by
    rw [hV] at ho'
    simp only [LeanHeap.setRc, ho, Option.map_some, ↓reduceIte, Option.some.injEq] at ho'
    subst ho'
    show incRefN (RelySteps.box (SD - 1)).1.rc 1 ≤ SD - 2
    decide
  have := adj_le ha h1 (RelySteps.box (SD - 1)) (by rw [hheap]; rfl)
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
def sN (rd : ByteReader) : RunState := ⟨{ (sO rd).g with V := VFn }, heldF, fun _ => False, fun _ => False, none⟩

/-- After the check: the record in flight, the call holding nothing. -/
def sN₁ (rd : ByteReader) : RunState :=
  ⟨{ (sN rd).g with pend := .release 0 0x40 :: (sN rd).g.pend },
    fun q => (sN rd).mine q - single 0x40 q, fun _ => False, fun _ => False, none⟩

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
    (fun _ _ => List.not_mem_nil) (fun b => by simp [sN, sO, sF]) rfl

/-- **...and cannot finish by `final`**: the record in flight, the leaf at
`-1`, its block missing, the drop has no domain (`no_pre_unbacked`). -/
theorem no_final_unbacked {rd : ByteReader} {W : List Nat} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf W (.final 0x40) c p (sN₁ rd) s₁ := fun h => by
  cases h with
  | final _ _ _ pre => exact no_pre_unbacked pre

/-! ## Test 5: open at `-2`, another thread's drop to `-1`, the parked final -/

namespace T5

/-- The leaf at `-2`: the call's reference and another thread's. -/
def lF2 : List (Nat × Obj) := [(0x40, RelySteps.box (-2))]

def VF2 : AllocView := ⟨.ofList lF2, [], [(0x40, 16)]⟩

abbrev held2 : Nat → Nat := heldOf [(0x40, 2)]

theorem wfF2 : ∃ rd, VF2.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lF2) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VF2], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ VF2.blocks, ((LeanHeap.ofList lF2 b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lF2, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList lF2 b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VF2] at hq

theorem heap2 {x : Nat} {o : Obj} (h : VF2.heap x = some o) : x = 0x40 ∧ o = RelySteps.box (-2) := by
  have hm := mem_of_lookup h
  simpa [lF2] using hm

theorem heapF {x : Nat} {o : Obj} (h : VF.heap x = some o) : x = 0x40 ∧ o = RelySteps.box (-1) := by
  have hm := mem_of_lookup h
  simpa [lF] using hm

theorem setRc2 : VF2.heap.setRc 0x40 (-1) = VF.heap := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, VF2, VF, lF2, lF, LeanHeap.ofList, List.lookup]; rfl
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, VF2, VF, lF2, lF, LeanHeap.ofList, h, List.lookup, hb]

/-- Another thread's drop, `-2` to `-1` (`lean_dec_ref`'s live decrement). -/
theorem dec2 (rd : ByteReader) : DecRefLive 0x40 VF2 rd (.ok (VF, setRcBytes rd (-1))) :=
  ⟨RelySteps.box (-2), -1, rfl, by decide, RelySteps.box (-2), rfl,
    by show VF = { VF2 with heap := VF2.heap.setRc 0x40 (-1) }; rw [setRc2]; rfl,
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

/-- The leaf at `-2`, the call holding one of its two references. -/
def t₀ (rd : ByteReader) : RunState :=
  ⟨⟨VF2, rd, held2, [], [], [], [], [], [], []⟩, heldF, fun _ => False, fun _ => False, none⟩

/-- After the check at `-2`: the record in flight, the call holding nothing. -/
def t₁ (rd : ByteReader) : RunState :=
  ⟨{ (t₀ rd).g with pend := .release 0 0x40 :: (t₀ rd).g.pend },
    fun q => (t₀ rd).mine q - single 0x40 q, fun _ => False, fun _ => False, none⟩

/-- After the other thread's drop: the leaf at `-1`, its one reference the
call's record's. -/
def t₂ (rd : ByteReader) : RunState :=
  ⟨(sF (setRcBytes rd (-1)) [.release 0 0x40]).g, (t₁ rd).mine,
      fun _ => False, fun _ => False, none⟩

/-- **The check opens the call's release at `-2`** (`SeqR.open_progress`). -/
theorem open_T {rd : ByteReader} (hV : VF2.WF A rd) (t : Bool) :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (t₀ rd) [⟨true, fun _ => 0, fun _ => 0, t₁ rd⟩]
      (.rel 0x40 (-2) t) :=
  SeqR.open_progress (A := A) (Ψ := []) (Q₀ := Q0) (Q := Q0) (P := Q0)
    (hf := hf) (W := []) (s := t₀ rd) (a := 0x40) (rcT := -2) (o := RelySteps.box (-2)) t
    (by decide) (by simp [GState.releasers, t₀]) List.not_mem_nil rfl rfl
    (hV.countWordAt rfl) (by decide) (by decide) (show 1 ≤ heldF 0x40 by decide)
    (GState.callIdle_nil rfl)
    (fun _ _ => List.not_mem_nil) (fun b => by simp [t₀]) rfl

theorem held_dec (q : Nat) : heldF q = held2 q + 0 - single 0x40 q := by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [heldF, held2, heldOf, List.lookup, single, beq_false_of_ne h, h]

theorem held2_ge (q : Nat) : single 0x40 q + single 0x40 q ≤ held2 q := by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [held2, heldOf, List.lookup, single, beq_false_of_ne h, h]

theorem mine₁ {rd : ByteReader} (q : Nat) : (t₁ rd).mine q = 0 := by
  by_cases h : q = 0x40
  · subst h; show heldF 0x40 - single 0x40 0x40 = 0; decide
  · simp [t₁, t₀, heldF_ne h]

/-- **The other thread's drop** (`PrimX.decRefLive`, `-2` to `-1`): an
`OtherStepT` step, its reference the one the call does not hold, the
call's record kept. -/
theorem envT {rd : ByteReader} (hV : VF2.WF A rd) {cw : Nat → Prop} :
    OtherStepT A [] Q0 Q0 0 cw hf (single 0x40) (fun _ => 0) (t₁ rd) (t₂ rd) where
  step := by
    have hp := PrimX.decRefLive (A := A) (s := (t₁ rd).g) (a := 0x40) (o := RelySteps.box (-2))
      (rc' := -1) (show 1 ≤ held2 0x40 by decide) rfl (by decide) (hV.countWordAt rfl) (dec2 rd)
    have hL : ((t₁ rd).g.L ++ if (rawCount (RelySteps.box (-2)).1.rc).isSome ∧
        (-1 : Int) = (RelySteps.box (-2)).1.rc then [InFlight.skippedDrop 0x40] else []) = [] := by
      show ([] : List InFlight) ++ _ = []; decide
    rw [hL] at hp
    exact .prim ⟨hp, funext held_dec, rfl, (preF (hV.decRefLive (dec2 rd))).1,
      rfl, rfl, rfl, rfl, rfl⟩
  notCall := RunState.notCall_of_nil rfl rfl fun q => by
    have := held2_ge q; have := mine₁ (rd := rd) q
    show single 0x40 q + (t₁ rd).mine q + 0 ≤ held2 q; omega
  notPending q := by
    rw [GState.markHeld_nil rfl]
    have h1 : (t₂ rd).g.pendHeld q = single 0x40 q := by
      simp [GState.pendHeld, t₂, sF, PendingOp.parked, Lender.parkedAt, single]
    have h2 : (t₂ rd).g.winHeld q = 0 := by
      simp [GState.winHeld, t₂, sF, PendingOp.winParked]
    have h2' : (t₁ rd).g.winHeld q = 0 := by
      simp [GState.winHeld, t₁, t₀, PendingOp.winParked]
    have h3 : (t₁ rd).g.L.count (.incPending q) = 0 := by simp [t₁, t₀]
    have h3' : (t₂ rd).g.L.count (.incPending q) = 0 := by simp [t₂, sF]
    rw [h1, h2, h2', h3, h3']
    have := held2_ge q; have := mine₁ (rd := rd) q
    show single 0x40 q + (t₁ rd).mine q + 0 + 0 + single 0x40 q + 0 ≤
      held2 q + min (0 + (0 - 0)) (0 - 0)
    omega
  mine_eq := rfl
  access x _ := by
    by_cases e : x = 0x40
    · subst e
      refine .inr (.inl (.root (.inl ?_)))
      have hp : (t₁ rd).g.parkedHeld 0x40 = 1 := by
        simp [GState.parkedHeld, GState.markHeld_nil, GState.pendHeld, t₁, t₀, PendingOp.parked,
          Lender.parkedAt]
      have hi : (t₁ rd).g.L.count (.incPending 0x40) = 0 := by simp [t₁, t₀]
      rw [hp, hi, mine₁]
      show 0 + 0 + 1 + 0 < held2 0x40; decide
    · refine .inl ?_
      cases h : VF2.heap x with
      | none => exact h
      | some o => exact absurd (heap2 h).1 e
  stores x o' y hx hlt := by
    obtain ⟨rfl, rfl⟩ := heapF hx
    exact absurd hlt (by simp [RelySteps.box, ObjBody.refs, ObjBody.fields])
  notHeld x o ho hun _ := by
    obtain ⟨rfl, rfl⟩ := heap2 ho
    exact absurd hun (by decide)
  visibleGain x o o' y _ ho' hlt _ _ := by
    obtain ⟨rfl, rfl⟩ := heapF ho'
    exact absurd hlt (by simp [RelySteps.box, ObjBody.refs, ObjBody.fields])
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd rfl hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, t₁, t₀, PendingOp.writer?] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame op hop y hy := by
    have : op = .release 0 0x40 := by simpa [t₁, t₀] using hop
    subst this
    simp [PendingOp.keptAt, PendingOp.nodes] at hy
  callChecks _ := by simp [t₁, t₀, t₂, sF]
  callWriters _ _ := by simp [t₁, t₀, t₂, sF]
  checkAccess _ _ h := by simp [t₁, t₀, t₂, sF] at h
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

/-- The drop leaves the call's releases alone. -/
theorem frameT {rd : ByteReader} : RelFrame 0 (t₁ rd) (t₂ rd) := fun b => ⟨by simp [t₁, t₀, t₂, sF], rfl, rfl⟩

/-- **The opening stretch**: the check at `-2`, then the other thread's
drop to `-1`. -/
theorem stretch {rd : ByteReader} (hV : VF2.WF A rd) (t : Bool) :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (t₀ rd)
      [⟨true, fun _ => 0, fun _ => 0, t₁ rd⟩, ⟨false, single 0x40, fun _ => 0, t₂ rd⟩]
      (.rel 0x40 (-2) t) :=
  GRunS.SeqOn.append_iff (tr₁ := [_]) (tr₂ := [_]) |>.mpr
    ⟨_, open_T hV t, .env (envT hV) ⟨rfl, frameT⟩ (.done _ _ _)⟩

/-- **...is the opening certificate at `-1`**: the count the test read,
`-2`, is no longer the current one. -/
theorem cert_T {rd : ByteReader} (hV : VF2.WF A rd) (t : Bool) :
    OpenCert A [] Q0 Q0 Q0 0 hf
      (GRunS.endW ((t₀ rd).g.callW [] (t₁ rd).g) (t₁ rd) [⟨false, single 0x40, fun _ => 0, t₂ rd⟩])
      (t₂ rd) (.rel 0x40 (-2) t) := by
  refine ⟨t₀ rd, t₁ rd, [], [⟨false, single 0x40, fun _ => 0, t₂ rd⟩], ?_, stretch hV t, ?_, rfl, rfl⟩
  · simp [ClosedEntry, GState.releasers, t₀]
  · intro st h; simp at h; subst h; rfl

/-- **The parked final**: the call's record lands on the leaf at `-1`,
freeing it (`SeqR.final_progress`, `own := single 0x40`); with the
stretch, a three-step `SeqR` run from `idle` to `idle`. -/
theorem final_T : ∃ rd, VF2.WF A rd ∧ ∃ s₃ : RunState, s₃.g.V = VF' ∧
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (t₀ rd)
      [⟨true, fun _ => 0, fun _ => 0, t₁ rd⟩, ⟨false, single 0x40, fun _ => 0, t₂ rd⟩,
        ⟨true, single 0x40, fun _ => 0, s₃⟩] .idle := by
  obtain ⟨rd, hV⟩ := wfF2
  have hV₁ := hV.decRefLive (dec2 rd)
  obtain ⟨s₃, _, hV', -, -, -, h₃⟩ := SeqR.final_progress (cert_T hV false)
    (o := RelySteps.box (-1)) rfl rfl (preF hV₁) (coldF _)
  refine ⟨rd, hV, s₃, hV', ?_⟩
  exact GRunS.SeqOn.append_iff (tr₁ := [_, _]) (tr₂ := [_]) |>.mpr ⟨_, stretch hV false, h₃⟩

end T5

/-! ## Test 5: the final's cascade reaching a sticky child -/

namespace T5S

/-- The parent at `-1`, its one field the child. -/
def PS : Obj := (⟨-1, 16, 1, 0⟩, .ctor [0x80] [])

/-- The parent and its child, the child at `LEAN_RC_STICKY_DROP`. -/
def lS : List (Nat × Obj) := [(0x40, PS), (0x80, RelySteps.box SD)]

def VS : AllocView := ⟨.ofList lS, [], [(0x40, 16), (0x80, 16)]⟩

/-- The child's correction: its count against its one reference, the
parent's slot. -/
def LSk : List InFlight := [.reset 0x80 (-SD - 1)]

/-- After the drop: the child alone, its count where it was. -/
def HS' : LeanHeap := .ofList [(0x80, RelySteps.box SD)]

def VS' : AllocView := { VS with heap := HS', blocks := VS.blocks.filter fun b => b.1 ∉ [0x40] }

theorem wfS : ∃ rd, VS.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lS) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VS], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ VS.blocks, ((LeanHeap.ofList lS b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lS, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList lS b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VS] at hq

/-- What the drop can exhaust: the parent alone (the child's count is
frozen: no logical count). -/
theorem exhausts_eq {c : Nat} (h : DropExhausts VS.heap 0x40 c) : c = 0x40 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x40
    · exact e
    have key : ∀ p ∈ lS, p.1 ≠ 0x40 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom VS.heap [0x40] p.1 + single 0x40 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom VS.heap [0x40] c + single 0x40 c < n := by simpa using k
    have hle' : n ≤ edgesFrom VS.heap R c + single 0x40 c := hle
    have := edgesFrom_le_of_sub (H := VS.heap) (S := [0x40]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem preS {rd : ByteReader} (hV : VS.WF A rd) : DropPreGlobal A heldF (single 0x40) LSk [] 0x40 VS rd := by
  refine ⟨⟨globalCount_of_check (l := lS) (hl := [(0x40, 1)]) (L := LSk) (by decide),
      fun _ h => by cases h⟩, LeanObjectModelTests.OwnRel.Final.own_le, by decide,
    fun x hx c hc => ?_, hV.dropCountWords rfl, hV.dropFrees fun c hc o ho => ?_⟩
  · simp only [LSk, List.mem_singleton] at hx; subst hx
    refine ⟨fun ht => ?_, by simp [InFlight.src]⟩
    simp only [InFlight.target] at ht; subst ht
    exact absurd (exhausts_eq hc) (by decide)
  · obtain rfl := exhausts_eq hc
    cases ho
    exact ⟨⟨16, by simp [VS]⟩, by unfold Packable; decide, fun _ _ => by simp [PS]⟩

/-- **The cascade**: the parent freed, the child's sticky count left as it
is (`decN` at `LEAN_RC_STICKY_DROP`). -/
theorem delS : Deletion VS.heap 0x40 [0x40] HS' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨PS, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [lS, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hcF
    · exact ⟨_, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h2 : c = 0x80
    · subst h2; simp [VS, lS, LeanHeap.ofList, List.lookup] at hc
    · simp [HS', LeanHeap.ofList, List.lookup, beq_false_of_ne h2]

theorem bytesS (rd : ByteReader) : DeletionBytes VS.blocks VS.heap HS' [0x40] rd rd := by
  refine ⟨fun _ _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
  have hm := mem_of_lookup hc'
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  obtain ⟨rfl, rfl⟩ := hm
  cases hc
  exact absurd rfl hne

theorem coldS (rd : ByteReader) : DecRefCold 0x40 VS rd (.ok (VS', rd)) :=
  ⟨PS, rfl, ⟨[0x40], HS', delS, rfl, bytesS rd⟩⟩

/-- **The drop's skips**: one `skippedDrop` on the child, the one edge
the deletion did not subtract from its frozen count. -/
theorem skipsS : DropSkips VS.heap HS' 0x40 [.skippedDrop 0x80] := by
  refine .inr ⟨[0x40], delS, fun x hx => ⟨0x80, List.mem_singleton.mp hx⟩, fun c => ?_⟩
  by_cases h2 : c = 0x80
  · subst h2; decide
  · by_cases h1 : c = 0x40
    · subst h1; decide
    · rw [List.count_eq_zero_of_not_mem (by simpa using h2)]
      simp [deletionSkipped, VS, lS, LeanHeap.ofList, List.lookup, beq_false_of_ne h1,
        beq_false_of_ne h2]

/-- The parent at `-1`, the call holding its one reference, the child's
correction on the ledger. -/
def w₀ (rd : ByteReader) : RunState :=
  ⟨⟨VS, rd, heldF, LSk, [], [], [], [], [], []⟩, heldF, fun _ => False, fun _ => False, none⟩

def w₁ (rd : ByteReader) : RunState :=
  ⟨{ (w₀ rd).g with pend := .release 0 0x40 :: (w₀ rd).g.pend },
    fun q => (w₀ rd).mine q - single 0x40 q, fun _ => False, fun _ => False, none⟩

theorem openS {rd : ByteReader} (hV : VS.WF A rd) (t : Bool) :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (w₀ rd) [⟨true, fun _ => 0, fun _ => 0, w₁ rd⟩]
      (.rel 0x40 (-1) t) :=
  SeqR.open_progress (A := A) (Ψ := []) (Q₀ := Q0) (Q := Q0) (P := Q0)
    (hf := hf) (W := []) (s := w₀ rd) (a := 0x40) (rcT := -1) (o := PS) t
    (by decide) (by simp [GState.releasers, w₀]) List.not_mem_nil rfl rfl
    (hV.countWordAt rfl) (by decide) (by decide) (show 1 ≤ heldF 0x40 by decide)
    (GState.callIdle_nil rfl)
    (fun _ _ => List.not_mem_nil) (fun b => by simp [w₀]) rfl

theorem certS {rd : ByteReader} (hV : VS.WF A rd) (t : Bool) :
    OpenCert A [] Q0 Q0 Q0 0 hf ((w₀ rd).g.callW [] (w₁ rd).g) (w₁ rd) (.rel 0x40 (-1) t) := by
  refine ⟨w₀ rd, w₁ rd, [], [], ?_, openS hV t, ?_, rfl, rfl⟩
  · simp [ClosedEntry, GState.releasers, w₀]
  · intro _ h; cases h

/-- **The final's cascade reaching a sticky child, sequenced**: the check,
then the final landing freeing the parent; the child survives at
`LEAN_RC_STICKY_DROP` and the ledger gains exactly its `skippedDrop`. -/
theorem cascade : ∃ rd, VS.WF A rd ∧ ∃ (s₂ : RunState), s₂.g.V = VS' ∧
    s₂.g.L = LSk ++ [.skippedDrop 0x80] ∧ s₂.g.V.heap 0x80 = some (RelySteps.box SD) ∧
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (w₀ rd)
      [⟨true, fun _ => 0, fun _ => 0, w₁ rd⟩, ⟨true, single 0x40, fun _ => 0, s₂⟩] .idle := by
  obtain ⟨rd, hV⟩ := wfS
  obtain ⟨s₂, L₂, hV', -, hL, hsk, h₂⟩ := SeqR.final_progress (certS hV false) (o := PS)
    rfl rfl (preS hV) (coldS rd)
  have e : L₂ = [.skippedDrop 0x80] := List.perm_singleton.mp (hsk.perm skipsS)
  subst e
  refine ⟨rd, hV, s₂, hV', hL, by rw [hV']; rfl, ?_⟩
  exact GRunS.SeqOn.append_iff (tr₁ := [_]) (tr₂ := [_]) |>.mpr ⟨_, openS hV false, h₂⟩

end T5S

/-! ## The library on the fixtures' certified windows

Each of `SeqR.lean`'s lemmas applied to a fixture above: the discipline
seeded at `W7.v₀` and `T5.t₀`, carried along the runs, and the
certificates `W7.cert_W` and `T5.cert_T` read. -/

namespace Lib

open W7 (m2 v₀ v₁ v₂ open_W cert_W own_W idle_W)
open T5 (t₀ t₁ t₂ VF2 held2 open_T envT frameT stretch cert_T)

theorem m2_le (q : Nat) : m2 q + 0 ≤ heldOf [(0x40, 3)] q := by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [m2, heldOf, List.lookup, beq_false_of_ne h]

/-- **The discipline at `W7`'s source**: the box at `-4`, the call holding
two of its three references. -/
theorem disc_v₀ : Discipline Q0 hf v₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lw (-4) gx) (hl := [(0x40, 3)]) (L := []) (by decide),
    fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => m2_le q
  committed := RunState.committed_of_nil rfl (fun q => m2_le q) rfl (fun q => by simp [v₀, st, g])
  pendWF := GState.PendingWF.nil rfl (fun a => by simp [v₀, st, g])
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lw (-4) gx)
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [v₀, st, g])
  pendingEdge := .of_nil rfl fun _ _ => by simp [v₀, st, g]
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

theorem callW₁ : v₀.g.callW [] v₁.g = [] := by
  simp [GState.callW, GState.writers, v₁, v₀, st, g, PendingOp.writer?]

/-- **Kept by the check** (`SeqR.own_disc`). -/
theorem disc_v₁ : DisciplineS Q0 Q0 hf [] v₁ := by
  have h' := SeqR.own_disc (Ψ := []) (P := Q0) (Or.inr (Or.inl ⟨0x40, -4, false, rfl, rfl,
    (SeqR.head_check (open_W false) (fun _ h => nomatch h)).1⟩))
    ((DisciplineS.iff_nil rfl).mpr disc_v₀) (fun _ h => h) (fun _ h => h.elim)
  rw [callW₁] at h'
  exact h'

/-- **...at every state of the run** (`SeqR.disc_all`). -/
example : ∀ u ∈ [v₁], ∃ W', DisciplineS Q0 Q0 hf W' u :=
  (open_W false).disc_all ((DisciplineS.iff_nil rfl).mpr disc_v₀) (fun _ h => h) (fun _ h => h.elim)

/-- **The record's unit from the discipline** (`DisciplineS.rec_live`). -/
example : 1 ≤ v₁.g.held 0x40 ∧ 0x40 ∉ v₁.g.D ∧ ∃ o, v₁.g.V.heap 0x40 = some o :=
  disc_v₁.rec_live (t := 0) (List.mem_singleton_self _)

/-- **The landing from the discipline on the certificate**
(`SeqR.land_progress_disc`): no `held` or deletion premise. -/
theorem land_disc_W (t : Bool) : ∃ s₁ : RunState, s₁.g.V = Vw (-3) gx ∧
    SeqR A [] Q0 Q0 Q0 0 hf (v₀.g.callW [] v₁.g) (.rel 0x40 (-4) t) v₁
      [⟨true, single 0x40, fun _ => 0, s₁⟩] .idle := by
  obtain ⟨s₁, hV, -, h⟩ := SeqR.land_progress_disc (cert_W t) disc_v₁ (o := RelySteps.box (-4))
    rfl (by decide) (by decide) (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide))
    (LeanObjectModelTests.GetSplit.apart_Vw _ _ gx_extent) T13.updC
  exact ⟨s₁, hV, h⟩

/-- **The discipline after the call's own drop at `idle`**
(`SeqR.own_disc` on `W7.idle_W`). -/
example : DisciplineS Q0 Q0 hf (v₁.g.callW [] v₂.g) v₂ :=
  SeqR.own_disc (P := Q0) idle_W disc_v₁ (fun _ h => h) (fun _ h => h.elim)

/-- **The certificate's facts at `W7.cert_W`**: the call's one record,
on the box (`OpenCert.count_release`, `OpenCert.rec`, `OpenCert.slice`,
`OpenCert.filter_rel`, `OpenCert.callRel`), no increment check, deletion
or cleanup releasing for it, no marking (`OpenCert.noCheck`,
`OpenCert.noDel`, `OpenCert.noMark`, `OpenCert.idle`), an empty index
(`OpenCert.idx_nil`), and its opening step `OwnRel`'s check
(`OpenCert.head`). -/
example (t : Bool) :
    v₁.g.pend.count (.release 0 0x100) = 0 ∧ .release 0 0x40 ∈ v₁.g.pend ∧
      (v₁.g.pend.filter fun op => match op with
        | .release t' _ => t' == 0
        | _ => false) = [.release 0 0x40] ∧
      v₁.g.pend.filter (· == .release 0 0x40) = [.release 0 0x40] ∧
      callRel 0 v₁.g = single 0x40 ∧ v₁.g.pend.count (.staleCheck 0 0x40) = 0 ∧
      v₁.g.dels.countP (fun r => decide (r.rel = some (0, 0x40))) = 0 ∧
      v₁.g.marks.countP (fun r => decide (r.rel = some (0, 0x40))) = 0 ∧
      v₁.g.CallIdle ∧ v₀.g.callW [] v₁.g = [] := by
  have h := cert_W t
  refine ⟨by rw [h.count_release]; decide, h.rec, h.slice,
    h.filter_rel (by simp) (fun b hb => ⟨0x40, by simpa using hb⟩), h.callRel, h.noCheck _,
    h.noDel _, h.noMark _, h.idle, h.idx_nil⟩

example (t : Bool) : ∃ (s₀ s₁ : RunState) (W₀ : List Nat) (trE : List RunStep),
    ClosedEntry 0 s₀.g ∧ OwnRel A 0 hf W₀ (.check 0x40 (-4)) (fun _ => 0) (fun _ => 0) s₀ s₁ ∧
      (∀ b, s₀.g.pend.count (.staleCheck 0 b) = 0) ∧
      SeqR A [] Q0 Q0 Q0 0 hf (s₀.g.callW W₀ s₁.g) (.rel 0x40 (-4) t) s₁ trE (.rel 0x40 (-4) t) ∧
      (∀ st ∈ trE, st.own = false) ∧ RunStep.last s₁ trE = v₁ ∧
      GRunS.endW (s₀.g.callW W₀ s₁.g) s₁ trE = v₀.g.callW [] v₁.g :=
  (cert_W t).head

/-- The check keeps the writers (`OwnRel.writers_eq`). -/
example : v₁.g.writers = v₀.g.writers :=
  (SeqR.head_check (open_W false) (fun _ h => nomatch h)).1.writers_eq

/-- **`T5`'s stretch read back** (`SeqR.head_check`, `SeqR.env_tail`):
its head is the check at `-2`, its env tail keeps the phase, the call's
releases, its checks and markings. -/
example {rd : ByteReader} (hV : VF2.WF A rd) :
    OwnRel A 0 hf [] (.check 0x40 (-2)) (fun _ => 0) (fun _ => 0) (t₀ rd) (t₁ rd) ∧
      (PhaseR.rel 0x40 (-2) false = .rel 0x40 (-2) false ∧ RelFrame 0 (t₁ rd) (t₂ rd) ∧
        (∀ b, (t₂ rd).g.pend.count (.staleCheck 0 b) = (t₁ rd).g.pend.count (.staleCheck 0 b)) ∧
        (t₂ rd).g.marks.filter (·.byCall) = (t₁ rd).g.marks.filter (·.byCall)) := by
  obtain ⟨hc, -, ht⟩ := SeqR.head_check (stretch hV false)
    (fun st h => by simp at h; subst h; rfl)
  exact ⟨hc, ht.env_tail (fun st h => by simp at h; subst h; rfl)⟩

/-- **The embedding at a framed edge of another thread's** (`SeqR.of_seq`,
test 13's positive half): `T5`'s drop, a `GRunS.Seq` run whose one edge
keeps `RelFrame`, is a `SeqR` one at `idle`. The fragment starts with
the call's record already in flight (opened before it): its phase
`idle` is the fragment's, which opens nothing, not a claim that no
record is in flight (that is `OpenCert`'s `ClosedEntry`). -/
example {rd : ByteReader} (hV : VF2.WF A rd) :
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (t₁ rd) [⟨false, single 0x40, fun _ => 0, t₂ rd⟩] .idle :=
  SeqR.of_seq (.env (envT hV) (.done _ _)) ⟨fun _ => frameT, trivial⟩

/-- `RelFrame` composes (`RelFrame.trans`), and the env tail leaves the
empty index empty (`GRunS.endW_nil_env`). -/
example {rd : ByteReader} : RelFrame 0 (t₁ rd) (t₂ rd) ∧
    GRunS.endW [] (t₁ rd) [⟨false, single 0x40, fun _ => 0, t₂ rd⟩] = [] :=
  ⟨(RelFrame.refl 0 _).trans frameT, GRunS.endW_nil_env (fun st h => by simp at h; subst h; rfl)⟩

theorem held2_le (q : Nat) : heldF q + 0 ≤ held2 q := by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [heldF, held2, heldOf, List.lookup, beq_false_of_ne h]

/-- **The discipline at `T5`'s source**: the leaf at `-2`, the call
holding one of its two references. -/
theorem disc_t₀ {rd : ByteReader} : Discipline Q0 hf (t₀ rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv VF2 held2 [] [] from
    ⟨globalCount_of_check (l := T5.lF2) (hl := [(0x40, 2)]) (L := []) (by decide),
      fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => held2_le q
  committed := RunState.committed_of_nil rfl (fun q => held2_le q) rfl (fun q => by simp [t₀])
  pendWF := GState.PendingWF.nil rfl (fun a => by simp [t₀])
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList T5.lF2
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [t₀])
  pendingEdge := .of_nil rfl fun _ _ => by simp [t₀]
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

theorem callW_t {rd : ByteReader} : (t₀ rd).g.callW [] (t₁ rd).g = [] := by
  simp [GState.callW, GState.writers, t₁, t₀, PendingOp.writer?]

theorem disc_t₁ {rd : ByteReader} (hV : VF2.WF A rd) : DisciplineS Q0 Q0 hf [] (t₁ rd) := by
  have h := SeqR.own_disc (Ψ := []) (P := Q0) (Or.inr (Or.inl ⟨0x40, -2, false, rfl, rfl,
    (SeqR.head_check (open_T hV false) (fun _ h => nomatch h)).1⟩))
    ((DisciplineS.iff_nil rfl).mpr (disc_t₀ (rd := rd))) (fun _ h => h) (fun _ h => h.elim)
  rw [callW_t] at h
  exact h

/-- **The target stays shared across the other thread's drop**
(`OtherStepT.shared_rel`, `SeqR.env_shared`, `SeqR.open_shared`). -/
example {rd : ByteReader} (hV : VF2.WF A rd) :
    (∃ o, (t₂ rd).g.V.heap 0x40 = some o ∧ isUnshared o.1.rc = false) ∧
      (∃ o, (RunStep.last (t₁ rd) [⟨false, single 0x40, fun _ => 0, t₂ rd⟩]).g.V.heap 0x40 = some o ∧
        isUnshared o.1.rc = false) ∧
      (∃ o, (RunStep.last (t₁ rd) [⟨false, single 0x40, fun _ => 0, t₂ rd⟩]).g.V.heap 0x40 = some o ∧
        isUnshared o.1.rc = false) := by
  have hsh : ∃ o, (t₁ rd).g.V.heap 0x40 = some o ∧ isUnshared o.1.rc = false :=
    ⟨RelySteps.box (-2), rfl, by decide⟩
  have hrec : PendingOp.release 0 0x40 ∈ (t₁ rd).g.pend := List.mem_singleton_self _
  refine ⟨(envT hV).shared_rel (disc_t₁ hV) hrec hsh, ?_,
    SeqR.open_shared ((DisciplineS.iff_nil rfl).mpr (disc_t₀ (rd := rd))) (stretch hV false)
      (fun st h => by simp at h; subst h; rfl)⟩
  exact SeqR.env_shared (.env (envT hV) ⟨rfl, frameT⟩ (.done _ _ _) :
      SeqR A [] Q0 Q0 Q0 0 hf [] (.rel 0x40 (-2) false) (t₁ rd)
        [⟨false, single 0x40, fun _ => 0, t₂ rd⟩] (.rel 0x40 (-2) false))
    (fun st h => by simp at h; subst h; rfl) (disc_t₁ hV) hrec hsh

/-- **The old own edges' run is a `SeqR` one** (`SeqR.old_seq`,
`SeqR.of_old`): the whole drop at `idle`. -/
example : GRunS.Seq A [] Q0 Q0 Q0 0 hf [] (st (gR SD 2 []) m₀)
      [⟨true, single 0x40, fun _ => 0, ⟨gW', m₁, fun _ => False, fun _ => False, none⟩⟩] ∧
    SeqR A [] Q0 Q0 Q0 0 hf [] .idle (st (gR SD 2 []) m₀)
      [⟨true, single 0x40, fun _ => 0, ⟨gW', m₁, fun _ => False, fun _ => False, none⟩⟩] .idle := by
  have h : GRunS.SeqOn A [] PhaseR (OwnE_old A [] Q0 Q0 0 hf) (EnvE_R 0) Q0 Q0 0 hf [] .idle
      (st (gR SD 2 []) m₀)
      [⟨true, single 0x40, fun _ => 0, ⟨gW', m₁, fun _ => False, fun _ => False, none⟩⟩] .idle :=
    .own ⟨rfl, rfl, whole_ownStep⟩ (fun b hb => by simp [st, gR] at hb)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, st, gR] at hw)
      (fun ⟨_, hw, _⟩ => by simp [GState.writers, st, gR] at hw) (.done _ _ _)
  exact ⟨SeqR.old_seq h, SeqR.of_old h⟩

end Lib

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
    (fun _ => 0) (st (gU 1) m₀) ⟨gU', m₁, fun _ => False, fun _ => False, none⟩ :=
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
    rfl rfl (GState.callIdle_nil rfl) rfl rfl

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

/-- **No window of the call's at a real open cut** (`OpenCert.callWin_none`
at the opening certificate `cert_open`, from its real entry prefix). -/
example {rd : ByteReader} (hV : VF.WF A rd) (t : Bool) : (sO₁ rd).callWin = none :=
  (cert_open hV t).callWin_none

end LeanObjectModelTests.SeqR
