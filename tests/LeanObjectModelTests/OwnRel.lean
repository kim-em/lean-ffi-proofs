/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GetSplit
import LeanObjectModelTests.StaleInc

/-!
# Tests for `OwnRel` (OPSPLIT 3, OP3-5 S1b)

The box at `0x40` of `GetSplit`'s views, multi-threaded, the call holding
one reference of three (`st`, `g`):
- **The race at `LEAN_RC_STICKY_DROP + 1`** (`checkR`, `commitR`): the
  call's test reads `LEAN_RC_STICKY_DROP + 1` and passes (`OwnRel.check`,
  its index the count read, `checkR_read`), moving its reference into the
  record (`checkR_mine`, `checkR_callRel`); another thread's retain then
  moves the count to `LEAN_RC_STICKY_DROP` (here a state, the edge itself
  is S1b′'s); the add still lands, back to `LEAN_RC_STICKY_DROP + 1`,
  writing the count, spending the record's reference (`commitR_held`,
  `commitR_callRel`), the ledger unchanged (`commitR_ledger`: no skip).
  The counts balance at each cut (`inv_checkR`, `inv_commitR`,
  `inv_afterR`: `GlobalInv` with the ledger's correction). The whole drop
  at `LEAN_RC_STICKY_DROP`, for contrast, is a `PrimX.decRefLive` step
  that leaves the view and the count and records one `skippedDrop`
  (`whole_SD`).
- **No check without a reference of the call's** (`no_check_callerOnly`):
  the call holding none of the box and its caller one, no check.
- **No check where the drop is whole** (`no_check_band`): at or below
  `LEAN_RC_STICKY_DROP`, or at a non-negative count.
- **No landing without the record** (`no_commit`, `no_commit_other`,
  `no_final`): with no release in flight, or the call's record on another
  object, no `commit` or `final` on the box.
- **No closed entry with a deletion releasing for the call**
  (`not_closed_del`).
- **A check beside the call's open increment check** (`check_stale`,
  `stale_rejected`): the release check is available (`OwnRel.check`), but
  it fails `GRunS.Seq`'s `seqCheck` guard: the increment check's count is
  not lowered.
- **Edges that touch the call's releases break `RelFrame`**
  (`frame_open`, `frame_spend`, `frame_delTag`, `frame_markTag`,
  `frame_delSet`, `frame_markSet`): opening or spending its record,
  starting a deletion or adding a cleanup releasing for it, or tagging an
  existing deletion or failed marking in place (`DelStep.scanCheck`,
  `MarkCleanup.spendCheck`).
- **The final landing** (`final_ok`, `final_no_rec`): a leaf box at `-1`
  whose one reference is the call's record, in the drop's domain with the
  record's unit as the drop's reference (`preF`), freed by
  `lean_dec_ref_cold` (`coldF`): the step erases the record, lowers `held`
  by one and leaves `mine` as it is; the same state without the record
  has no `final` step.
- **No release step at an open window of the call's** (`not_checkR_win`,
  `not_checkR_opens`, `not_checkR_closes`, GETWIN-2): each arm runs with
  the call's window closed before and after it (`noWin`, `callWin`); the
  tests above run with it closed (`noWin` by `rfl`). Without the closed
  window as a premise, each availability lemma is false
  (`check_avail_needs_noWin`, `commit_avail_needs_noWin`,
  `final_avail_needs_noWin`).
-/

namespace LeanObjectModelTests.OwnRel

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw setRc_Vw gx gx_extent lw)
open LeanObjectModelTests.StaleInc (LS)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)

private abbrev A : AddrProfile := .aarch64_va48

abbrev hf : Nat → Nat := fun _ => 0

/-- The box at `rc`, three references held, the operations `pend` in
flight. -/
def g (rc : Int) (pend : List PendingOp) : GState :=
  ⟨Vw rc gx, rdR rc, heldOf [(0x40, 3)], [], [], [], [], [], [], pend⟩

/-- A state with the call holding `m`. -/
def st (g : GState) (m : Nat → Nat) : RunState := ⟨g, m, fun _ => False, fun _ => False, none⟩

/-- The call's one reference to the box. -/
def m₀ : Nat → Nat := heldOf [(0x40, 1)]

/-- The call's references after its check: none. -/
def m₁ : Nat → Nat := fun q => m₀ q - single 0x40 q

theorem word (rc : Int) (h : RcRange rc) : CountWordAt A (g rc []).V (g rc []).rd 0x40 :=
  countWord_Vw rc gx gx_extent h

/-! ## The race at `LEAN_RC_STICKY_DROP + 1` -/

/-- `LEAN_RC_STICKY_DROP`. -/
abbrev SD : Int := Layout.rcStickyDrop

/-- The race's states: the box at `rc`, `n` references held, `gx`'s slot
an edge to it, and the ledger's correction for the count
`LEAN_RC_STICKY_DROP + 1` (`StaleInc.LS`), so that the counts balance at
every cut. -/
def gR (rc : Int) (n : Nat) (pend : List PendingOp) : GState :=
  ⟨Vw rc gx, rdR rc, heldOf [(0x40, n)], LS (SD + 1), [], [], [], [], [], pend⟩

/-- At the check, the call's one reference and `gx`'s edge. -/
theorem inv_checkR : (gR (SD + 1) 1 []).Inv :=
  ⟨globalCount_of_check (l := lw (SD + 1) gx) (hl := [(0x40, 1)]) (L := LS (SD + 1)) (by decide),
    fun _ h => by cases h⟩

/-- At the landing, after another thread's retain: two references held
(the call's, parked in its record, and that thread's new one), the count
at `LEAN_RC_STICKY_DROP`. -/
theorem inv_commitR : (gR SD 2 [.release 0 0x40]).Inv :=
  ⟨globalCount_of_check (l := lw SD gx) (hl := [(0x40, 2)]) (L := LS (SD + 1)) (by decide),
    fun _ h => by cases h⟩

/-- **The call's check at `LEAN_RC_STICKY_DROP + 1`**: the test passes. -/
theorem checkR : OwnRel A 0 hf [] (.check 0x40 (SD + 1)) (fun _ => 0) (fun _ => 0)
    (st (gR (SD + 1) 1 []) m₀)
    ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁,
        fun _ => False, fun _ => False, none⟩ :=
  OwnRel.check_avail (o := RelySteps.box (SD + 1)) (by decide) (by simp [GState.releasers, st, gR])
    List.not_mem_nil rfl (countWord_Vw (SD + 1) gx gx_extent (by unfold RcRange; decide))
    (by decide) (by decide) (by decide) (.root (.inl (by simp [st, m₀, heldOf])))
    (GState.callIdle_nil rfl) (fun _ _ => List.not_mem_nil) rfl

/-- The check's index is the count its test read. -/
theorem checkR_read : ∃ o, (gR (SD + 1) 1 []).V.heap 0x40 = some o ∧ o.1.rc = SD + 1 :=
  let ⟨o, ho, hr, _⟩ := checkR.check_range; ⟨o, ho, hr⟩

theorem checkR_mine : m₁ 0x40 + 1 = m₀ 0x40 := (OwnRel.check_mine checkR).1

theorem checkR_callRel :
    callRel 0 { gR (SD + 1) 1 [] with pend := [.release 0 0x40] } 0x40 =
      callRel 0 (gR (SD + 1) 1 []) 0x40 + 1 :=
  OwnRel.check_callRel checkR 0x40

/-- The landing's count update, `LEAN_RC_STICKY_DROP` to one above. -/
theorem updR : RcUpdate (fun rc => rc + 1) 0x40 (Vw SD gx) (rdR SD) (Vw (SD + 1) gx)
    (setRcBytes (rdR SD) (SD + 1)) :=
  ⟨RelySteps.box SD, rfl, by
      show Vw (SD + 1) gx = { Vw SD gx with
        heap := (Vw SD gx).heap.setRc 0x40 ((RelySteps.box SD).1.rc + 1) }
      rw [show (RelySteps.box SD).1.rc + 1 = SD + 1 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ _ (rcBytes ((RelySteps.box SD).1.rc + 1))
      rw [show (RelySteps.box SD).1.rc + 1 = SD + 1 by decide]
      exact setRcBytes_at _ _⟩

/-- **The landing at `LEAN_RC_STICKY_DROP`**, after another thread's retain
moved the count there from the `LEAN_RC_STICKY_DROP + 1` the check read
(here a state; the retain as another thread's edge is S1b′'s): the add
lands, back to `LEAN_RC_STICKY_DROP + 1`, writing the count, the ledger
unchanged. -/
theorem commitR : OwnRel A 0 hf [] (.commit 0x40) (single 0x40) (fun _ => 0)
    (st (gR SD 2 [.release 0 0x40]) m₁)
    ⟨{ gR SD 2 [.release 0 0x40] with V := Vw (SD + 1) gx, rd := setRcBytes (rdR SD) (SD + 1),
                                      held := (fun q => heldOf [(0x40, 2)] q - single 0x40 q),
                                      pend := [] },
      m₁, fun _ => False, fun _ => False, none⟩ :=
  OwnRel.commit_avail (o := RelySteps.box SD) (List.mem_singleton_self _) (by decide)
    List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw SD gx gx_extent (by unfold RcRange; decide))
    (apart_Vw _ _ gx_extent) updR (GState.callIdle_nil rfl) rfl

/-- The landing records no skip: the ledger is the one before it. -/
theorem commitR_ledger :
    ({ gR SD 2 [.release 0 0x40] with V := Vw (SD + 1) gx, rd := setRcBytes (rdR SD) (SD + 1),
                                      held := (fun q => heldOf [(0x40, 2)] q - single 0x40 q),
                                      pend := [] } : GState).L = (gR SD 2 [.release 0 0x40]).L := rfl

/-- After the landing the counts balance again (`OwnRel.commit_inv`): one
reference held, the count `LEAN_RC_STICKY_DROP + 1`. -/
theorem inv_afterR :
    ({ gR SD 2 [.release 0 0x40] with V := Vw (SD + 1) gx, rd := setRcBytes (rdR SD) (SD + 1),
                                      held := (fun q => heldOf [(0x40, 2)] q - single 0x40 q),
                                      pend := [] } : GState).Inv :=
  OwnRel.commit_inv commitR inv_commitR

theorem commitR_held : heldOf [(0x40, 2)] 0x40 - single 0x40 0x40 + 1 = heldOf [(0x40, 2)] 0x40 :=
  (OwnRel.commit_held commitR).1

theorem commitR_callRel : callRel 0 (gR SD 2 []) 0x40 + 1 = callRel 0 (gR SD 2 [.release 0 0x40]) 0x40 :=
  OwnRel.commit_callRel commitR 0x40

/-- `lean_dec_ref`'s drop at `LEAN_RC_STICKY_DROP`: the count stays. -/
theorem decSD : DecRefLive 0x40 (gR SD 2 []).V (gR SD 2 []).rd (.ok (Vw SD gx, setRcBytes (rdR SD) SD)) :=
  ⟨RelySteps.box SD, SD, rfl, by decide, RelySteps.box SD, rfl, by
      show Vw SD gx = { Vw SD gx with heap := (Vw SD gx).heap.setRc 0x40 SD }
      rw [setRc_Vw],
    setRcBytes_writes _ _, setRcBytes_at _ _⟩

/-- **The whole drop at `LEAN_RC_STICKY_DROP`** (no split: the never-freed
test holds): a `PrimX.decRefLive` step, the view unchanged, the count's
bytes rewritten to the same count, and one `skippedDrop` on the ledger. -/
theorem whole_SD : PrimX A (single 0x40) (fun _ => 0) (gR SD 2 []) (Vw SD gx)
    (setRcBytes (rdR SD) SD) ((gR SD 2 []).L ++ [.skippedDrop 0x40]) := by
  have hp := PrimX.decRefLive (A := A) (s := gR SD 2 []) (a := 0x40) (o := RelySteps.box SD)
    (by show 1 ≤ heldOf [(0x40, 2)] 0x40; decide) rfl
    (show decRef (RelySteps.box SD).1.rc = some SD by decide)
    (countWord_Vw (rd := fun _ => none) SD gx gx_extent (by unfold RcRange; decide)) decSD
  rwa [show (if (rawCount (RelySteps.box SD).1.rc).isSome ∧ SD = (RelySteps.box SD).1.rc then
    [InFlight.skippedDrop 0x40] else []) = [InFlight.skippedDrop 0x40] by decide] at hp

/-! ## Rejections -/

/-- **No check without a reference of the call's**, the caller holding
one (`hf = 1`): the caller's reference is not the call's to drop. -/
theorem no_check_callerOnly {rcT : Int} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 (heldOf [(0x40, 1)]) [] (.check 0x40 rcT) c p (st (g (-4) []) (fun _ => 0)) s₁ :=
  fun h => by
  have := h.check_mine_pos
  simp [st] at this

/-- **No check at or below `LEAN_RC_STICKY_DROP`, nor at a non-negative
count**: at or below `LEAN_RC_STICKY_DROP`, `lean_is_never_freed` holds,
so `lean_dec_ref_cold` does no `fetch_add` and the drop is whole (it
skips); a non-negative count is not `lean_dec_ref_cold`'s split path. -/
theorem no_check_band {rc rcT : Int} {c p : Nat → Nat} {s₁ : RunState}
    (hrc : rc ≤ Layout.rcStickyDrop ∨ 0 ≤ rc) :
    ¬ OwnRel A 0 hf [] (.check 0x40 rcT) c p (st (g rc []) m₀) s₁ := fun h => by
  obtain ⟨o, ho, hr, lo, hi⟩ := h.check_range
  have e : (st (g rc []) m₀).g.V.heap 0x40 = some (RelySteps.box rc) := rfl
  rw [e] at ho
  cases ho
  have : (RelySteps.box rc).1.rc = rc := rfl
  omega

/-- **No nonfinal landing without the record.** -/
theorem no_commit {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.commit 0x40) c p (st (g (-3) []) m₀) s₁ := fun h => by
  have := h.commit_rec
  simp [st, g] at this

/-- **No landing on another target's record**: the call's record is on
`0x100`, the landing on the box. -/
theorem no_commit_other {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.commit 0x40) c p (st (g (-3) [.release 0 0x100]) m₀) s₁ := fun h => by
  have := h.commit_rec
  simp [st, g] at this

/-- **No final landing without the record.** -/
theorem no_final {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.final 0x40) c p (st (g (-1) []) m₀) s₁ := fun h => by
  have := h.final_rec
  simp [st, g] at this

/-- **A deletion releasing for the call is no closed entry.** -/
theorem not_closed_del :
    ¬ ClosedEntry 0 { g (-3) [] with dels := [⟨none, [], some (0, 0x40)⟩] } := fun h =>
  h (by simp [GState.releasers, g, DelRun.releaser?])

/-- The call's check beside its open increment check of the box. -/
theorem check_stale : OwnRel A 0 hf [] (.check 0x40 (-4)) (fun _ => 0) (fun _ => 0)
    (st (g (-4) [.staleCheck 0 0x40]) m₀)
    ⟨{ g (-4) [.staleCheck 0 0x40] with pend := [.release 0 0x40, .staleCheck 0 0x40] }, m₁,
      fun _ => False, fun _ => False, none⟩ :=
  OwnRel.check_avail (o := RelySteps.box (-4)) (by decide)
    (by simp [GState.releasers, st, g, PendingOp.releaser?]) List.not_mem_nil rfl
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide)) (by decide) (by decide)
    (by decide) (.root (.inl (by simp [st, m₀, heldOf]))) (GState.callIdle_nil rfl)
    (fun _ _ => List.not_mem_nil) rfl

/-- **That check fails `seqCheck`**: the increment check's count stays. -/
theorem stale_rejected :
    ¬ ∀ a, 0 < (st (g (-4) [.staleCheck 0 0x40]) m₀).g.pend.count (.staleCheck 0 a) →
      ({ g (-4) [.staleCheck 0 0x40] with pend := [.release 0 0x40, .staleCheck 0 0x40] } :
          GState).pend.count (.staleCheck 0 a) <
        (st (g (-4) [.staleCheck 0 0x40]) m₀).g.pend.count (.staleCheck 0 a) :=
  check_stale.not_seqCheck (b := 0x40) (by simp [st, g])

/-- **An edge opening the call's release breaks `RelFrame`.** -/
theorem frame_open :
    ¬ RelFrame 0 (st (g (-4) []) m₀)
      ⟨{ g (-4) [] with pend := [.release 0 0x40] }, m₁, fun _ => False, fun _ => False, none⟩ :=
  RelFrame.not_open rfl

/-- **An edge spending the call's release breaks `RelFrame`.** -/
theorem frame_spend :
    ¬ RelFrame 0 (st (g (-4) [.release 0 0x40]) m₁)
      ⟨{ g (-3) [.release 0 0x40] with pend := [] }, m₁, fun _ => False, fun _ => False, none⟩ :=
  RelFrame.not_spend (List.mem_singleton_self _) rfl

/-- **An edge starting a deletion that releases for the call breaks
`RelFrame`.** -/
theorem frame_delTag :
    ¬ RelFrame 0 (st (g (-4) []) m₀)
      ⟨{ g (-4) [] with dels := [⟨none, [], some (0, 0x40)⟩] }, m₀, fun _ => False, fun _ => False, none⟩ :=
  RelFrame.not_delTag (d := ⟨none, [], some (0, 0x40)⟩) rfl rfl

/-- **An edge tagging a failed marking's cleanup to release for the call
breaks `RelFrame`.** -/
theorem frame_markTag (r : Marking) (hr : r.rel = some (0, 0x40)) :
    ¬ RelFrame 0 (st (g (-4) []) m₀)
      ⟨{ g (-4) [] with marks := [r] }, m₀, fun _ => False, fun _ => False, none⟩ :=
  RelFrame.not_markTag hr rfl

/-- A failed marking with no cleanup release yet. -/
def rM : Marking := ⟨0x40, [], [], 0, [], [], true, fun _ => 0, false, none⟩

/-- **An edge tagging an existing deletion in place to release for the
call breaks `RelFrame`** (`DelStep.scanCheck`'s shape). -/
theorem frame_delSet :
    ¬ RelFrame 0 (st { g (-4) [] with dels := [⟨some (0x50, 0), [], none⟩] } m₀)
      ⟨{ g (-4) [] with dels := [⟨some (0x50, 0), [], none⟩].set 0 ⟨some (0x50, 0), [], some (0, 0x40)⟩ },
        m₀, fun _ => False, fun _ => False, none⟩ :=
  RelFrame.not_delSet (i := 0) rfl (by simp) rfl rfl

/-- **An edge tagging an existing failed marking's cleanup in place to
release for the call breaks `RelFrame`** (`MarkCleanup.spendCheck`'s
shape). -/
theorem frame_markSet :
    ¬ RelFrame 0 (st { g (-4) [] with marks := [rM] } m₀)
      ⟨{ g (-4) [] with marks := [rM].set 0 { rM with rel := some (0, 0x40) } },
        m₀, fun _ => False, fun _ => False, none⟩ :=
  RelFrame.not_markSet (i := 0) rfl (by simp [rM]) rfl rfl

/-! ## The final landing -/

namespace Final

/-- A leaf box at `-1`. -/
def lF : List (Nat × Obj) := [(0x40, RelySteps.box (-1))]

def VF : AllocView := ⟨.ofList lF, [], [(0x40, 16)]⟩

/-- Its one reference, the call's record's. -/
def heldF : Nat → Nat := heldOf [(0x40, 1)]

theorem wfF : ∃ rd, VF.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lF) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [VF], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ VF.blocks, ((LeanHeap.ofList lF b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lF, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList lF b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [VF] at hq

theorem own_le (q : Nat) : single 0x40 q ≤ heldF q := by
  simp only [single, heldF, heldOf, List.lookup]
  by_cases h : q = 0x40
  · subst h; decide
  · have e : (q == 0x40) = false := beq_false_of_ne h
    simp [e, h]

/-- What the drop can exhaust: the box alone. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts VF.heap 0x40 c) : c = 0x40 := by
  cases h with
  | @mk c _ _ _ ho _ _ _ _ =>
    by_cases e : c = 0x40
    · exact e
    · have hm := mem_of_lookup ho
      simp only [lF, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      exact absurd hm.1 e

theorem preF {rd : ByteReader} (hV : VF.WF A rd) : DropPreGlobal A heldF (single 0x40) [] [] 0x40 VF rd := by
  refine ⟨⟨globalCount_of_check (by decide), fun _ h => by cases h⟩, own_le, by decide,
    DropLedgerOK.nil _ _, hV.dropCountWords rfl, hV.dropFrees fun c hc o ho => ?_⟩
  obtain rfl := exhausts_eq hc
  cases ho
  exact ⟨⟨16, by simp [VF]⟩, by unfold Packable; decide, fun _ _ => by simp [RelySteps.box]⟩

/-- After the drop: nothing. -/
def HF : LeanHeap := .ofList []

theorem delF : Deletion VF.heap 0x40 [0x40] HF where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨RelySteps.box (-1), rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c _
    rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [lF, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    exact absurd (List.mem_singleton.mpr hm.1) hcF
  absent := fun _ _ => rfl

def VF' : AllocView := { VF with heap := HF, blocks := VF.blocks.filter fun b => b.1 ∉ [0x40] }

theorem bytesF (rd : ByteReader) : DeletionBytes VF.blocks VF.heap HF [0x40] rd rd :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ hc' _ => by simp [HF, LeanHeap.ofList] at hc'⟩

theorem coldF (rd : ByteReader) : DecRefCold 0x40 VF rd (.ok (VF', rd)) :=
  ⟨RelySteps.box (-1), rfl, ⟨[0x40], HF, delF, rfl, bytesF rd⟩⟩

/-- The call's record in flight, the call holding nothing. -/
def sF (rd : ByteReader) (pend : List PendingOp) : RunState :=
  ⟨⟨VF, rd, heldF, [], [], [], [], [], [], pend⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **The final landing**: the record erased, `held` one lower, `mine` as
it is, the box freed. -/
theorem final_ok : ∃ rd, VF.WF A rd ∧ ∃ L₂, OwnRel A 0 hf [] (.final 0x40) (single 0x40) (fun _ => 0)
    (sF rd [.release 0 0x40])
    ⟨{ (sF rd [.release 0 0x40]).g with V := VF', rd := rd, held := (fun q => heldF q - single 0x40 q),
                                        L := [] ++ L₂, pend := [] }, fun _ => 0, fun _ => False, fun _ => False, none⟩ := by
  obtain ⟨rd, hV⟩ := wfF
  exact ⟨rd, hV, OwnRel.final_avail (o := RelySteps.box (-1)) (List.mem_singleton_self _) rfl
    (by decide) (preF hV) (coldF rd) (GState.callIdle_nil rfl) rfl⟩

/-- **Without the record, no final landing**, the domain and the outcome
as they are. -/
theorem final_no_rec {rd : ByteReader} {c p : Nat → Nat} {s₁ : RunState} :
    ¬ OwnRel A 0 hf [] (.final 0x40) c p (sF rd []) s₁ := fun h => by
  have := h.final_rec
  simp [sF] at this

end Final

/-! ## The call's window across a release step (`OwnRel`'s `noWin`) -/

/-- **No release step runs at an open window of the call's**
(`OwnRel.callWin_none`): `checkR`'s check, from and to states naming the
call's window on `0x500`, is no `OwnRel` step. -/
theorem not_checkR_win : ¬ OwnRel A 0 hf [] (.check 0x40 (SD + 1)) (fun _ => 0) (fun _ => 0)
    { st (gR (SD + 1) 1 []) m₀ with callWin := some 0x500 }
    ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁,
        fun _ => False, fun _ => False, some 0x500⟩ := fun h => by
  have h0 := h.callWin_none.1
  cases h0

/-- **No release step opens a window of the call's** (`OwnRel.callWin_eq`):
`checkR`'s check to a state naming a window is no `OwnRel` step. -/
theorem not_checkR_opens : ¬ OwnRel A 0 hf [] (.check 0x40 (SD + 1)) (fun _ => 0) (fun _ => 0)
    (st (gR (SD + 1) 1 []) m₀)
    ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁,
        fun _ => False, fun _ => False, some 0x500⟩ := fun h => by
  have := h.callWin_eq
  simp [st] at this

/-- **No release step closes a window of the call's.** -/
theorem not_checkR_closes : ¬ OwnRel A 0 hf [] (.check 0x40 (SD + 1)) (fun _ => 0) (fun _ => 0)
    { st (gR (SD + 1) 1 []) m₀ with callWin := some 0x500 }
    ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁,
        fun _ => False, fun _ => False, none⟩ := fun h => by
  have := h.callWin_eq
  simp at this

/-! ## The availability lemmas' window premise

Each of `OwnRel.check_avail`, `commit_avail` and `final_avail` takes the
call's window closed (`noWin`). Without it each is false: at its test's
state with the call's window open on `0x500`, every other premise holds,
discharged as the test discharges it (none reads the window), and no
release step leaves that state (`OwnRel.callWin_none`). -/

/-- **`OwnRel.check_avail` needs `noWin`.** -/
theorem check_avail_needs_noWin :
    ¬ ∀ {s : RunState} {a : Nat} {o : Obj}, 0 < threadBound → 0 ∉ s.g.releasers → a ∉ s.g.D →
      s.g.V.heap a = some o → CountWordAt A s.g.V s.g.rd a → Layout.rcStickyDrop < o.1.rc →
      o.1.rc < 0 → 1 ≤ s.mine a → CallAccessible hf s a → s.g.CallIdle →
      (∀ w ∈ s.g.writers, w.dst ∉ ([] : List Nat)) →
      OwnRel A 0 hf [] (.check a o.1.rc) (fun _ => 0) (fun _ => 0) s
        ⟨{ s.g with pend := .release 0 a :: s.g.pend }, fun q => s.mine q - single a q,
          s.mineTok, s.hfTok, s.callWin⟩ := fun h => by
  have h1 := h (s := { st (gR (SD + 1) 1 []) m₀ with callWin := some 0x500 }) (a := 0x40)
    (o := RelySteps.box (SD + 1)) (by decide) (by simp [GState.releasers, st, gR])
    List.not_mem_nil rfl (countWord_Vw (SD + 1) gx gx_extent (by unfold RcRange; decide))
    (by decide) (by decide) (by decide) (.root (.inl (by simp [st, m₀, heldOf])))
    (GState.callIdle_nil rfl) (fun _ _ => List.not_mem_nil)
  have h0 := h1.callWin_none.1
  cases h0

/-- **`SeqR.open_progress` needs `noWin`**: main's statement fails at
`check_avail_needs_noWin`'s state. Every premise holds (no release of the
thread in flight, no writer, no increment check), but the one-step stretch
it concludes would open with `OwnRel`'s check (`SeqR.head_check`), which
starts at no open window (`OwnRel.callWin_none`). Main's anonymous
constructor for the endpoint has four fields; the witness covers every
completion by a token `cw`, as `MainTextWitness.eq_mk_needs_h14` does. -/
theorem open_progress_needs_noWin (cw : Option Nat) :
    ¬ ∀ {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
      {s : RunState} {a : Nat} {rcT : Int} {o : Obj}, ∀ (t : Bool), tid < threadBound →
      tid ∉ s.g.releasers → a ∉ s.g.D → s.g.V.heap a = some o →
      o.1.rc = rcT → CountWordAt A s.g.V s.g.rd a → Layout.rcStickyDrop < rcT →
      rcT < 0 → 1 ≤ s.mine a → s.g.CallIdle →
      (∀ w ∈ s.g.writers, w.dst ∉ W) →
      (∀ b, s.g.pend.count (.staleCheck tid b) = 0) →
      SeqR A Ψ Q₀ Q P tid hf W .idle s
        [⟨true, fun _ => 0, fun _ => 0, ⟨{ s.g with pend := .release tid a :: s.g.pend },
          fun q => s.mine q - single a q, s.mineTok, s.hfTok, cw⟩⟩] (.rel a rcT t) :=
  fun h => by
  have h1 := h (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
    (tid := 0) (hf := hf) (W := []) (s := { st (gR (SD + 1) 1 []) m₀ with callWin := some 0x500 })
    (a := 0x40) (rcT := SD + 1) (o := RelySteps.box (SD + 1)) false (by decide)
    (by simp [GState.releasers, st, gR]) List.not_mem_nil rfl rfl
    (countWord_Vw (SD + 1) gx gx_extent (by unfold RcRange; decide))
    (by decide) (by decide) (by decide) (GState.callIdle_nil rfl) (fun _ _ => List.not_mem_nil)
    (fun _ => rfl)
  have h2 := (SeqR.head_check h1 (fun _ h => absurd h List.not_mem_nil)).1
  have h0 := h2.callWin_none.1
  cases h0

/-- **`OwnRel.commit_avail` needs `noWin`.** -/
theorem commit_avail_needs_noWin :
    ¬ ∀ {s : RunState} {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader},
      .release 0 a ∈ s.g.pend → 1 ≤ s.g.held a → a ∉ s.g.D → s.g.V.heap a = some o →
      Layout.rcStuckSt < o.1.rc → o.1.rc < -1 → CountWordAt A s.g.V s.g.rd a →
      s.g.V.CountApart a → RcUpdate (fun rc => rc + 1) a s.g.V s.g.rd V' rd' → s.g.CallIdle →
      OwnRel A 0 hf [] (.commit a) (single a) (fun _ => 0) s
        ⟨{ s.g with V := V', rd := rd', held := (fun q => s.g.held q - single a q),
                    pend := s.g.pend.erase (.release 0 a) }, s.mine, s.mineTok, s.hfTok,
          s.callWin⟩ := fun h => by
  have h1 := h (s := { st (gR SD 2 [.release 0 0x40]) m₁ with callWin := some 0x500 }) (a := 0x40)
    (o := RelySteps.box SD) (List.mem_singleton_self _) (by decide)
    List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw SD gx gx_extent (by unfold RcRange; decide))
    (apart_Vw _ _ gx_extent) updR (GState.callIdle_nil rfl)
  have h0 := h1.callWin_none.1
  cases h0

/-- **`OwnRel.final_avail` needs `noWin`.** -/
theorem final_avail_needs_noWin :
    ¬ ∀ {s : RunState} {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader},
      .release 0 a ∈ s.g.pend → s.g.V.heap a = some o → o.1.rc = -1 →
      DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd →
      DecRefCold a s.g.V s.g.rd (.ok (V', rd')) → s.g.CallIdle →
      ∃ L₂, OwnRel A 0 hf [] (.final a) (single a) (fun _ => 0) s
        ⟨{ s.g with V := V', rd := rd', held := (fun q => s.g.held q - single a q),
                    L := s.g.L ++ L₂, pend := s.g.pend.erase (.release 0 a) }, s.mine, s.mineTok,
          s.hfTok, s.callWin⟩ := fun h => by
  obtain ⟨rd, hV⟩ := Final.wfF
  obtain ⟨_, h1⟩ := h (s := { Final.sF rd [.release 0 0x40] with callWin := some 0x500 }) (a := 0x40)
    (o := RelySteps.box (-1)) (List.mem_singleton_self _) rfl (by decide) (Final.preF hV) (Final.coldF rd)
    (GState.callIdle_nil rfl)
  have h0 := h1.callWin_none.1
  cases h0

end LeanObjectModelTests.OwnRel
