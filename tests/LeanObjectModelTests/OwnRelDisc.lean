/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnRel

/-!
# Tests for the release steps' discipline (OPSPLIT 3, OP3-5-REL-DISC)

On `OwnRel`'s fixtures (`tests/LeanObjectModelTests/OwnRel.lean`), each
source state's discipline proved here (no protected object, `Q = P = ⊥`,
no writer of the call's, `W = []`; `DisciplineS.iff_nil`):
- **The check at `LEAN_RC_STICKY_DROP + 1`** (`disc_checkR`): from the
  discipline at `checkR`'s source (`discC`), `OwnRel.check_disc` gives it
  after the check, the call's reference parked in its record.
- **The landing at `LEAN_RC_STICKY_DROP`** (`disc_commitR`): from the
  discipline at `commitR`'s source (`discL`, the record in flight),
  `OwnRel.commit_disc` gives it after the landing.
- **The final landing** (`Final.final_adapter`, `Final.disc_final`): from
  the discipline at `final_ok`'s source (`Final.discF`, the record's
  reference the box's one), the final is the call's `OwnStepS.prim` step
  from the state with that reference returned to the call
  (`OwnRel.final_ownStepS`), and `OwnRel.final_disc` gives the
  discipline after it.
- **The whole drop at `LEAN_RC_STICKY_DROP`** (`whole_ownStep`,
  `disc_whole`): `OwnRel`'s `whole_SD` as the call's `OwnStepS.prim` step
  from the discipline's state `discW`, the merged `DisciplineS.ownStepS`
  giving the discipline after it.

Counterparts, where a guard does work:
- **Unparking an unshared target breaks the discipline**
  (`unpark_unshared`, `DisciplineS.unpark`'s sharedness premise): a leaf
  at `+2` in the discipline, one of its two references parked in the
  call's record; its other premises hold, the target is unshared, and
  returned to the call the leaf is the call's and the other threads' to
  reach (`ThreadLocalS` fails).
- **Parking at `LEAN_RC_STICKY_DROP` breaks `LedgerWF`**
  (`park_SD_ledger`, the check's band above `LEAN_RC_STICKY_DROP`): a box
  at `LEAN_RC_STICKY_DROP` with a skipped increment, in the discipline
  (`discK`); with the call's reference parked one more release in flight
  exceeds the bound.
- **No writer-free own step drops a parked reference** (`whole_needs_ref`): after the
  check the call holds none of the box, so no step of the call's
  attributing it no writer consumes it (`OwnStepS.nil_consumed`); the
  final's adapter returns the reference first.
- **No nonfinal landing at `-1`** (`Final.no_commit_at_final`): the
  commit's band; at the final's source only the final lands.
- `OwnRel`'s own rejections (`no_check_band`, `no_commit`,
  `no_commit_other`, `Final.final_no_rec`) exclude some arms off their
  domains. `OwnRel.commit_disc` and `OwnRel.final_disc` take no premise
  beyond the `OwnRel` step and the discipline, so the guards that do work
  for them are the step's constructor premises (these, and the count
  word, update, `DropPreGlobal` and `DecRefCold` outcome, which the
  fixtures supply).
-/

namespace LeanObjectModelTests.OwnRelDisc

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR gx lw)
open LeanObjectModelTests.StaleInc (LS ledgerWF_LS)
open LeanObjectModelTests.RelySteps (setRcBytes)
open LeanObjectModelTests.OwnRel (st m₀ m₁ SD gR inv_checkR inv_commitR checkR commitR decSD whole_SD)

private abbrev A : AddrProfile := .aarch64_va48

abbrev hf : Nat → Nat := OwnRel.hf

theorem heldOf_ne {n q : Nat} (h : q ≠ 0x40) : heldOf [(0x40, n)] q = 0 := by
  have hb : (q == 0x40) = false := beq_false_of_ne h
  simp [heldOf, List.lookup, hb]

/-- The call's record parks `single 0x40`. -/
theorem pendHeld_rel {g : GState} (h : g.pend = [.release 0 0x40]) (q : Nat) :
    g.pendHeld q = single 0x40 q := by
  rw [GState.pendHeld, h]; show single 0x40 q + 0 = single 0x40 q; rfl

/-- `committed` with the call's record the one operation in flight. -/
theorem committed_rel {s : RunState} (hm : s.g.marks = []) (hp : s.g.pend = [.release 0 0x40])
    (hi : ∀ q, s.g.L.count (.incPending q) = 0) (h : ∀ q, s.mine q + single 0x40 q ≤ s.g.held q)
    (q : Nat) :
    s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤ s.g.held q := by
  rw [GState.markHeld_nil hm, pendHeld_rel hp, hi q]
  have := h q
  show s.mine q + 0 + 0 + single 0x40 q + 0 ≤ s.g.held q
  omega

/-- The race's ledger: its one correction a positive `reset`, no skip. -/
theorem ledgerWF_R (rc : Int) (n : Nat) (pend : List PendingOp) : (gR rc n pend).LedgerWF :=
  ledgerWF_LS _ (SD + 1) (by decide) 0x40 (fun x hx => .inl (by simpa [gR, LS] using hx))
    (fun _ _ h => absurd h (by simp [gR, LS]))

/-- The call's record, the one operation in flight, well formed. -/
theorem pendWF_R (rc : Int) (n : Nat) : (gR rc n [.release 0 0x40]).PendingWF :=
  ⟨fun a => by simp [gR, LS, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [gR, List.mem_singleton] at h; subst h; show 0 < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩

/-! ## The check -/

/-- **The discipline at the check's source**: the call holds the box's one
reference, `gx`'s persistent slot the box's edge. -/
theorem discC : Discipline (fun _ => False) hf (st (gR (SD + 1) 1 []) m₀) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv_checkR
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show m₀ q + 0 ≤ heldOf [(0x40, 1)] q
    simp [m₀]
  committed := RunState.committed_of_nil rfl (fun q => by
    show m₀ q + 0 ≤ heldOf [(0x40, 1)] q
    simp [m₀]) rfl (fun q => by simp [st, gR, LS])
  pendWF := GState.PendingWF.nil rfl (fun a => by simp [st, gR, LS])
  pendPublic := GState.pendPublic_nil
  ledgerWF := ledgerWF_R _ _ _
  sharedClosed := GState.sharedClosed_of_ofList (lw (SD + 1) gx)
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [st, gR, LS])
  pendingEdge := .of_nil rfl fun _ _ => by simp [st, gR, LS]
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

/-- **The discipline after the check**, the call's reference parked
(`OwnRel.check_disc` on `checkR`). -/
theorem disc_checkR : DisciplineS (fun _ => False) (fun _ => False) hf []
    ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁,
        fun _ => False, fun _ => False, none⟩ :=
  checkR.check_disc ((DisciplineS.iff_nil rfl).mpr discC)

/-! ## The nonfinal landing -/

theorem m₁_le (n : Nat) (hn : 1 ≤ n) (q : Nat) : m₁ q + single 0x40 q ≤ heldOf [(0x40, n)] q := by
  by_cases h : q = 0x40
  · subst h; simp [m₁, m₀, heldOf, List.lookup]; omega
  · simp [m₁, m₀, single, heldOf_ne h, h]

/-- **The discipline at the landing's source**: the call's record parks
one of the box's two references, the call holding none. -/
theorem discL : Discipline (fun _ => False) hf (st (gR SD 2 [.release 0 0x40]) m₁) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv_commitR
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    have := m₁_le 2 (by decide) q
    show m₁ q + 0 ≤ heldOf [(0x40, 2)] q
    omega
  committed := committed_rel rfl rfl (fun q => by simp [st, gR, LS]) (m₁_le 2 (by decide))
  pendWF := pendWF_R _ _
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [st, gR] at h
  ledgerWF := ledgerWF_R _ _ _
  sharedClosed := GState.sharedClosed_of_ofList (lw SD gx)
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [st, gR, LS])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [st, gR, LS]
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

/-- **The discipline after the landing** (`OwnRel.commit_disc` on
`commitR`). -/
theorem disc_commitR : DisciplineS (fun _ => False) (fun _ => False) hf []
    ⟨{ gR SD 2 [.release 0 0x40] with V := Vw (SD + 1) gx, rd := setRcBytes (rdR SD) (SD + 1),
                                      held := (fun q => heldOf [(0x40, 2)] q - single 0x40 q),
                                      pend := [] },
      m₁, fun _ => False, fun _ => False, none⟩ :=
  commitR.commit_disc ((DisciplineS.iff_nil rfl).mpr discL)

/-! ## The whole drop at `LEAN_RC_STICKY_DROP` -/

theorem invW : (gR SD 2 []).Inv :=
  ⟨globalCount_of_check (l := lw SD gx) (hl := [(0x40, 2)]) (L := LS (SD + 1)) (by decide),
    fun _ h => by cases h⟩

/-- **The discipline at the whole drop's source**: the call holds one of
the box's two references. -/
theorem discW : Discipline (fun _ => False) hf (st (gR SD 2 []) m₀) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := invW
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show m₀ q + 0 ≤ heldOf [(0x40, 2)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [m₀, heldOf_ne h]
  committed := RunState.committed_of_nil rfl (fun q => by
    show m₀ q + 0 ≤ heldOf [(0x40, 2)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [m₀, heldOf_ne h]) rfl (fun q => by simp [st, gR, LS])
  pendWF := GState.PendingWF.nil rfl (fun a => by simp [st, gR, LS])
  pendPublic := GState.pendPublic_nil
  ledgerWF := ledgerWF_R _ _ _
  sharedClosed := GState.sharedClosed_of_ofList (lw SD gx)
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [st, gR, LS])
  pendingEdge := .of_nil rfl fun _ _ => by simp [st, gR, LS]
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

/-- After the whole drop: the count where it was, one reference fewer,
one `skippedDrop`. -/
def gW' : GState :=
  { gR SD 2 [] with rd := setRcBytes (rdR SD) SD,
                    held := fun q => heldOf [(0x40, 2)] q - single 0x40 q,
                    L := LS (SD + 1) ++ [.skippedDrop 0x40] }

/-- The counts balance after it (`GlobalInv.decRefLive`). -/
theorem inv_gW' : gW'.Inv := by
  obtain ⟨o, rc', ho, hdec, hG⟩ := GlobalInv.decRefLive invW
    (show 1 ≤ (gR SD 2 []).held 0x40 by decide) decSD
  have e : some (RelySteps.box SD) = some o := ho
  cases e
  rw [show decRef (RelySteps.box SD).1.rc = some SD by decide] at hdec
  cases hdec
  rw [show (if (rawCount (RelySteps.box SD).1.rc).isSome ∧ SD = (RelySteps.box SD).1.rc then
    [InFlight.skippedDrop 0x40] else []) = [InFlight.skippedDrop 0x40] by decide] at hG
  exact hG

/-- **The whole drop as the call's step** (`OwnStepS.prim` of
`OwnRel`'s `whole_SD`): the view unchanged, the call's one reference
consumed. -/
theorem whole_ownStep : OwnStepS A [] (fun _ => False) (fun _ => False) 0
    (fun d => d ∈ ([] : List Nat) ∨ d ∈ (st (gR SD 2 []) m₀).g.callW [] gW') hf (single 0x40)
    (fun _ => 0) (st (gR SD 2 []) m₀) ⟨gW', m₁, fun _ => False, fun _ => False, none⟩ :=
  .prim ⟨whole_SD, rfl, rfl, inv_gW', rfl, rfl, rfl, rfl, rfl⟩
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

/-- **The discipline after the whole drop** (`DisciplineS.ownStepS`), the
call with no writer after it. -/
theorem disc_whole : DisciplineS (fun _ => False) (fun _ => False) hf []
    ⟨gW', m₁, fun _ => False, fun _ => False, none⟩ :=
  ((DisciplineS.iff_nil rfl).mpr discW).ownStepS (s₁ := ⟨gW', m₁,
      fun _ => False, fun _ => False, none⟩)
    whole_ownStep (fun _ h => h) (fun _ h => h.elim)

/-- **Counterpart: no own step attributing the call no writer drops a
parked reference.** After the check
(`checkR`'s endpoint) the call's reference is in its record, the call
holding none of the box: no step of the call's attributing it no writer
consumes it (`OwnStepS.nil_consumed`), so `whole_SD`'s drop is no step
from there. The final's adapter (`OwnRel.final_ownStepS`) returns the
reference to the call first. -/
theorem whole_needs_ref {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {p : Nat → Nat} {s' : RunState} :
    ¬ OwnStepS A Ψ Q₀ Q 0 (fun _ => False) hf (single 0x40) p
      ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁, fun _ => False, fun _ => False, none⟩ s' :=
  fun h => by
    have := h.nil_consumed 0x40
    revert this; decide

/-! ## The final landing -/

namespace Final

open LeanObjectModelTests.OwnRel.Final (lF VF heldF preF VF' sF final_ok)

/-- After the final landing: the box freed, the record erased. -/
def sF' (rd : ByteReader) (L₂ : List InFlight) : RunState :=
  ⟨{ (sF rd [.release 0 0x40]).g with V := VF', rd := rd, held := (fun q => heldF q - single 0x40 q),
                                      L := [] ++ L₂, pend := [] }, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **The discipline at the final's source**: the box at `-1`, its one
reference parked in the call's record, the call holding none. -/
theorem discF {rd : ByteReader} (hV : VF.WF A rd) :
    Discipline (fun _ => False) hf (sF rd [.release 0 0x40]) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := (preF hV).1
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + 0 ≤ heldF q; omega
  committed := committed_rel rfl rfl (fun q => by simp [sF]) fun q => by
    show 0 + single 0x40 q ≤ heldOf [(0x40, 1)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [single, heldOf_ne h, h]
  pendWF := ⟨fun a => by simp [sF, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [sF, List.mem_singleton] at h; subst h; show 0 < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [sF] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lF
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sF])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [sF]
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

/-- **The final's adapter** (`OwnRel.final_ownStepS` on `final_ok`): with
the record's reference returned to the call, the final landing is the
call's `OwnStepS.prim` step. -/
theorem final_adapter : ∃ rd, VF.WF A rd ∧ ∃ L₂,
    OwnStepS A [] (fun _ => False) (fun _ => False) 0
      (fun d => d ∈ ([] : List Nat) ∨ d ∈ ({ (sF rd [.release 0 0x40]).g with
        pend := (sF rd [.release 0 0x40]).g.pend.erase (.release 0 0x40) } : GState).callW []
          (sF' rd L₂).g) hf (single 0x40) (fun _ => 0)
      ⟨{ (sF rd [.release 0 0x40]).g with
          pend := (sF rd [.release 0 0x40]).g.pend.erase (.release 0 0x40) },
        fun q => (sF rd [.release 0 0x40]).mine q + single 0x40 q,
            fun _ => False, fun _ => False, none⟩
      (sF' rd L₂) := by
  obtain ⟨rd, hV, L₂, h⟩ := final_ok
  exact ⟨rd, hV, L₂, h.final_ownStepS (Ψ := []) (Q₀ := fun _ => False)
    ((DisciplineS.iff_nil rfl).mpr (discF hV))⟩

/-- **Counterpart: at `-1` the landing is the final, no nonfinal one**
(`OwnRel.commit`'s band `o.1.rc < -1`): the nonfinal landing's
`OtherStepP` (`OwnRel.commit_otherStepP`) raises a count that stays
multi-threaded; at `-1` the add would leave `0`, persistent, which the
final's free instead models. -/
theorem no_commit_at_final {rd : ByteReader} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.commit 0x40) c p (sF rd [.release 0 0x40]) s₁ := fun h => by
  cases h with
  | commit _ _ _ obj _ hi =>
    have e : (sF rd [.release 0 0x40]).g.V.heap 0x40 = some (RelySteps.box (-1)) := rfl
    rw [e] at obj; cases obj
    exact absurd hi (by decide)

/-- **The discipline after the final landing** (`OwnRel.final_disc` on
`final_ok`). -/
theorem disc_final : ∃ rd, VF.WF A rd ∧ ∃ L₂,
    DisciplineS (fun _ => False) (fun _ => False) hf [] (sF' rd L₂) := by
  obtain ⟨rd, hV, L₂, h⟩ := final_ok
  exact ⟨rd, hV, L₂, h.final_disc ((DisciplineS.iff_nil rfl).mpr (discF hV))⟩

end Final

/-! ## Counterparts: where a guard does work -/

/-- A leaf at `+2`. -/
def lU : List (Nat × Obj) := [(0x40, RelySteps.box 2)]

/-- Its two references held, one parked in the call's record. -/
def sU : RunState :=
  ⟨⟨⟨.ofList lU, [], [(0x40, 16)]⟩, fun _ => none, heldOf [(0x40, 2)], [], [], [], [], [], [],
    [.release 0 0x40]⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- The leaf's state is the discipline's. -/
theorem discU : Discipline (fun _ => False) hf sU where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lU) (hl := [(0x40, 2)]) (L := []) (D := []) (by decide),
    fun _ h => nomatch h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + 0 ≤ heldOf [(0x40, 2)] q; omega
  committed := committed_rel rfl rfl (fun q => by simp [sU]) fun q => by
    show 0 + single 0x40 q ≤ heldOf [(0x40, 2)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [single, heldOf_ne h, h]
  pendWF := ⟨fun a => by simp [sU, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [sU, List.mem_singleton] at h; subst h; show 0 < threadBound; decide,
    List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [sU] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lU
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sU])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [sU]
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

/-- **Unparking an unshared target breaks the discipline**: at `sU` the
discipline holds and the record is in flight, `DisciplineS.unpark`'s
other premises; its target is unshared, and returned to the call the
leaf is the call's (`CallAccessible`) and, its other reference held, the
other threads' to reach (`AccessibleS`), so `ThreadLocalS` fails. -/
theorem unpark_unshared :
    DisciplineS (fun _ => False) (fun _ => False) hf [] sU ∧ .release 0 0x40 ∈ sU.g.pend ∧
      ¬ (∃ o, sU.g.V.heap 0x40 = some o ∧ isUnshared o.1.rc = false) ∧
      ¬ DisciplineS (fun _ => False) (fun _ => False) hf []
        ⟨{ sU.g with pend := sU.g.pend.erase (.release 0 0x40) }, fun q => sU.mine q + single 0x40 q,
          sU.mineTok, sU.hfTok, sU.callWin⟩ := by
  refine ⟨(DisciplineS.iff_nil rfl).mpr discU, List.mem_singleton_self _, fun ⟨o, ho, hs⟩ => ?_, fun hd => ?_⟩
  · have e : some (RelySteps.box 2) = some o := ho
    cases e
    revert hs; decide
  · have hca : CallAccessible hf ⟨{ sU.g with pend := sU.g.pend.erase (.release 0 0x40) },
        fun q => sU.mine q + single 0x40 q, sU.mineTok, sU.hfTok, sU.callWin⟩ 0x40 := .root (.inl (by decide))
    have hacc : AccessibleS hf [] ⟨{ sU.g with pend := sU.g.pend.erase (.release 0 0x40) },
        fun q => sU.mine q + single 0x40 q, sU.mineTok, sU.hfTok, sU.callWin⟩ 0x40 :=
      .root (.inl (by rw [GState.callPark_nil]; decide))
    exact (hd.threadLocal 0x40 (RelySteps.box 2) (.inl hca) rfl (by decide)).1 hacc

/-- The references a box at `LEAN_RC_STICKY_DROP` records. -/
def NK : Nat := (-SD).toNat

/-- A box at `LEAN_RC_STICKY_DROP` with a skipped increment, `gx`'s slot
an edge to it: `NK` references held (the count's, the edge's, less the
skip), the operations `pend` in flight. -/
def gK (pend : List PendingOp) : GState :=
  ⟨Vw SD gx, rdR SD, heldOf [(0x40, NK)], [.skippedInc 0x40], [], [], [], [], [], pend⟩

/-- With nothing in flight its bound holds, tight. -/
theorem ledgerWF_K : (gK []).LedgerWF :=
  ledgerWF_LS _ (-3) (by decide) 0x40 (fun x hx => .inr (.inl (by simpa [gK] using hx)))
    (fun o ho _ => by
      have e : some (RelySteps.box SD) = some o := ho
      cases e
      decide)

/-- The box's state, the call holding one of its references, is the
discipline's. -/
theorem discK : Discipline (fun _ => False) hf (st (gK []) m₀) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lw SD gx) (hl := [(0x40, NK)]) (L := [.skippedInc 0x40])
    (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show m₀ q + 0 ≤ heldOf [(0x40, NK)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [m₀, heldOf_ne h]
  committed := RunState.committed_of_nil rfl (fun q => by
    show m₀ q + 0 ≤ heldOf [(0x40, NK)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [m₀, heldOf_ne h]) rfl (fun q => by simp [st, gK])
  pendWF := GState.PendingWF.nil rfl (fun a => by simp [st, gK])
  pendPublic := GState.pendPublic_nil
  ledgerWF := ledgerWF_K
  sharedClosed := GState.sharedClosed_of_ofList (lw SD gx)
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [st, gK])
  pendingEdge := .of_nil rfl fun _ _ => by simp [st, gK]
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

/-- **Parking at `LEAN_RC_STICKY_DROP` breaks `LedgerWF`**: from the
discipline's state `discK`, the call's reference parked as a check would
park it (the record in flight, the call holding none) leaves one more
release in flight than the tight bound allows, so the check's band (a
count above `LEAN_RC_STICKY_DROP`, `OwnRel`'s `no_check_band`) is what
keeps it (`OwnRel.check_disc`'s ledger case). -/
theorem park_SD_ledger :
    DisciplineS (fun _ => False) (fun _ => False) hf [] (st (gK []) m₀) ∧
      ¬ ({ gK [] with pend := [.release 0 0x40] } : GState).LedgerWF := by
  refine ⟨(DisciplineS.iff_nil rfl).mpr discK, fun h => ?_⟩
  have := h.bound 0x40 (RelySteps.box SD) rfl (.inl (by simp [gK]))
  revert this; decide

end LeanObjectModelTests.OwnRelDisc
