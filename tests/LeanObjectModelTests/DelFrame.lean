/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelSeq
import LeanObjectModelTests.OwnDelRun
import LeanObjectModelTests.DelRecord

/-!
# Tests for `DelFrame`: the call's own deletion edges at the moving cursor

On sequenced runs from cuts reached from an entry, each run from the entry
built: `OwnDelSeq`'s (`seqFull`, and `seqFin`, which ends in the call's
exit after the other thread's start of `Z`), and `DelRecord`'s
(`prefixQ₃`) extended back to an entry with the call's test of the root
(`prefixE`, its entry `e₀` with the discipline and the cut invariant,
`discE₀`, `cutR₀`):
- **The frame of the call's free** (`frame_freeY`), at `OwnDelSeq`'s run:
  the call frees `Y` at its run `0` beside the other thread's emptied run
  at `1`; the step sets the list at `0` only, so the other thread's run is
  kept, the heap loses `Y`, and the byte just past `Y`'s block is kept
  (`DelStepAt.rd_off`).
- **Another thread's edges are outside the own frame** (`env_push_changes`):
  the other thread's start of `Z` changes the deletion list, which no own
  frame says anything about.
- **The cursor moves with the edit** (`cursor_push`): from the cut before
  that start, at phase `del Y 0`, the edge's edit is a push, the cursor
  moves to `1`, and the call's run is there after it.
- **The own edge is the loop step at the cursor** (`own_freeY`): from the
  cut after the call's start, `SeqRD.ownFrame` gives the call's free as a
  loop step at `0`.
- **The own edge after a push is at the moved cursor** (`cursor_own`):
  after the other thread's start of `Z`, the call's exit is at `1`, `Z`'s
  run at `0`.
- **Equal lists do not identify the erased run** (`identity_boundary`):
  at the boundary of `OwnDelSeq`, two empty runs, the other thread's
  finish leaves the list either erase would leave (`boundary_same`) and
  is no erase of the call's run (`boundary_erase0`); the call's run after it
  is fixed by the cursor (`SeqRD.delCursor`), not by the lists, and the
  only edit with a cursor there is the erase at `1`.
- **The add after a passed test is not a fresh drop** (`landing_sticky`),
  on `DelRecord`'s sequenced run: the call tests the child at
  `LEAN_RC_STICKY_DROP + 1`, another thread's split increment takes it to
  `LEAN_RC_STICKY_DROP`, and the call's next own edge is the add
  (`OwnDelLoop.landing`): `commit`, the count becoming
  `LEAN_RC_STICKY_DROP + 1`, which a fresh `decRef` would not give
  (`landing_not_decRef`). The commit writes the child's count word and no
  byte outside it (`commit_bytes`).
-/

namespace LeanObjectModelTests.DelFrame

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-! ## `OwnDelSeq`'s run -/

section Seq

open LeanObjectModelTests.OwnDelSeq

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- The policy and predicates the uses below instantiate the traces at. -/
private abbrev T : Nat → Prop := fun _ => True

/-- `Y`'s block is `16` bytes at `0x40`, so `0x50` is no byte the free
writes. -/
theorem notWrites_freeY : ¬ (DelAct.free 0 tid 0x40).WritesAt V₁ 0x50 := by
  rintro ⟨n, hn, -, h2⟩
  have : n = 16 := by
    simp [V₁, V₀, AllocView.freeObj] at hn
    exact hn
  omega

/-- **The frame of the call's free of `Y`**: the list set at the call's
run `0` only, so the other thread's emptied run at `1` kept; `Y` erased
from the heap; the byte past `Y`'s block kept. -/
theorem frame_freeY (rd : ByteReader) (hV : V₀.WF A rd) :
    (σ₅ rd).g.dels[1]? = (σ₄ rd).g.dels[1]? ∧
      (σ₅ rd).g.V.heap = (σ₄ rd).g.V.heap.erase 0x40 ∧
      (σ₅ rd).g.rd 0x50 = (σ₄ rd).g.rd 0x50 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨x, hx⟩, hh, hb⟩ := OwnDelLoop.frameAt (freeY rd hV)
  refine ⟨by rw [hx, List.getElem?_set_ne (by decide)], ?_, hb 0x50 notWrites_freeY⟩
  rcases hh with ⟨⟨hnf, -⟩, -⟩ | ⟨b, o, ⟨_, _, hact⟩, -, -, -, h, -⟩
  · exact (hnf _ _ _ rfl).elim
  · cases hact
    exact h

/-- **Another thread's edge is outside the own frame**: its start of `Z`
pushes a run. -/
theorem env_push_changes (rd : ByteReader) : (σ₈ rd).g.dels ≠ (σ₇ rd).g.dels := by
  simp [σ₇, σ₈, e]

/-- The trace from the cut before the other thread's start of `Z`, at
phase `del Y 0`: `seqRun`'s last three edges. -/
theorem tailPush (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x40 0) (σ₇ rd)
      [⟨false, single 0x80, fun _ => 0, σ₈ rd⟩, ⟨false, fun _ => 0, fun _ => 0, σ₉ rd⟩,
        ⟨false, fun _ => 0, fun _ => 0, σ₁₀ rd⟩] (.del 0x40 0) :=
  .env (envStartZ rd hV) (.inr ⟨_, edgePush rd⟩) <|
  .env (envFreeZ rd hV) (.inr ⟨_, edgeTouch0 rd⟩) <|
  .env (envFinZ rd) (.inr ⟨_, edgeErase0 rd⟩) <|
  .done _ _ _

/-- **The cursor moves with the push**: the edit's cursor is `1`, and the
call's run, empty, is there after it. -/
theorem cursor_push (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ (ed : DelsEdit) (i₁ : Nat), ed.cursor 0 = some i₁ ∧ i₁ = 1 ∧ (σ₈ rd).g.dels[i₁]? = some e := by
  obtain ⟨-, -, ed, i₁, hc, -, hr, -⟩ := SeqRD.delCursor (tailPush (Ψ := []) (Q₀ := T) (Q := T) (P := T) rd hV)
    (show (σ₇ rd).g.dels[0]? = some e from rfl)
  refine ⟨ed, i₁, hc, ?_, hr⟩
  have hlen : i₁ < 2 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [σ₈] using this
  rcases (show i₁ = 0 ∨ i₁ = 1 by omega) with rfl | rfl
  · simp [σ₈, e] at hr
  · rfl

/-- The trace from the cut after the call's start, at phase `del Y 0`:
the call's free. -/
theorem tailFree (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x40 0) (σ₄ rd)
      [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩] (.del 0x40 0) :=
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) (.done _ _ _)

/-- **The call's own edge at phase `del Y 0` is its loop step at `0`**: not
its exit, since the call's run is not empty there. -/
theorem own_freeY (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ act, OwnDelLoop A tid 0 act (σ₄ rd) (σ₅ rd) := by
  rcases SeqRD.ownFrame (tailFree (Ψ := []) (Q₀ := T) (Q := T) (P := T) rd hV) with
    ⟨act, h, -⟩ | ⟨h, -⟩
  · exact ⟨act, h⟩
  · have := (OwnDelFinish.frameAt h).1
    simp [σ₄] at this

/-- After the other thread's start of `Z`, the call's exit at its run,
moved to `1`, `Z`'s run left at `0`. -/
def σ₈f (rd : ByteReader) : RunState :=
  ⟨{ (σ₈ rd).g with dels := [⟨some (0x80, 0), [], none⟩] }, mine₁, fun _ => False, fun _ => False, none⟩

theorem finY₈ (rd : ByteReader) : OwnDelFinish A tid 1 (σ₈ rd) (σ₈f rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace from the cut before the other thread's start of `Z`: the
start (a push), then the call's exit at the moved cursor. -/
theorem tailFin (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x40 0) (σ₇ rd)
      [⟨false, single 0x80, fun _ => 0, σ₈ rd⟩, ⟨true, fun _ => 0, fun _ => 0, σ₈f rd⟩]
      (.base .idle) :=
  .env (envStartZ rd hV) (.inr ⟨_, edgePush rd⟩) <|
  .own (.inr (.inr (.inr ⟨0x40, 1, rfl, rfl, rfl, rfl, finY₈ rd⟩)))
    (fun _ h => by simp [σ₈] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₈] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₈] at hw) (.done _ _ _)

/-- **`tailFin`'s run from the entry** (`SeqRD`): `seqFull`'s steps to the
cut before the other thread's start of `Z`, then `tailFin`. -/
theorem seqFin (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base .idle) (σ₀ rd)
      [⟨true, fun _ => 0, fun _ => 0, σ₁ rd⟩, ⟨false, single 0x400, fun _ => 0, σ₂ rd⟩,
        ⟨false, fun _ => 0, fun _ => 0, σ₃ rd⟩, ⟨true, single 0x40, fun _ => 0, σ₄ rd⟩,
        ⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, fun _ => 0, fun _ => 0, σ₆ rd⟩,
        ⟨false, fun _ => 0, fun q => if q = 0x100 then 1 else 0, σ₇ rd⟩,
        ⟨false, single 0x80, fun _ => 0, σ₈ rd⟩, ⟨true, fun _ => 0, fun _ => 0, σ₈f rd⟩]
      (.base .idle) :=
  .own (.inl ⟨.idle, .rel 0x40 (-1) false, rfl, rfl, .inr (.inl ⟨0x40, -1, false, rfl, rfl, checkY rd hV⟩)⟩)
    (fun _ h => by simp [σ₀] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₀] at hw) <|
  .env (envStartX rd hV) (.inl ⟨_, _, rfl, rfl, rfl,
      relFrameK rfl rfl rfl (by simp [σ₁, σ₀]) (by simp [σ₂])⟩) <|
  .env (envFreeX rd hV) (.inl ⟨_, _, rfl, rfl, rfl,
      relFrameK rfl rfl rfl (by simp [σ₂]) (by simp [σ₃, e])⟩) <|
  .own (.inr (.inl ⟨0x40, -1, false, rfl, rfl, startY rd hV⟩))
    (fun _ h => by simp [σ₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₃, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₃, PendingOp.writer?] at hw) <|
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) <|
  .env (envFinX rd) (.inr ⟨_, edgeErase1 rd⟩) <|
  .env (envKeep rd hV) (.inr ⟨_, edgeKeep rd⟩) <|
  tailFin rd hV

/-- **The own edge after the push is at the moved cursor**: `SeqRD.delCursor`
moves the call's run to `1`, and `SeqRD.ownFrame` at the cut after the push
gives the call's exit at `1`, not at `0`, where `Z`'s run is; `tailFin` is
the end of `seqFin`'s run from the entry. -/
theorem cursor_own (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ (ed : DelsEdit) (i₁ : Nat), ed.cursor 0 = some i₁ ∧ i₁ = 1 ∧
      OwnDelFinish A tid i₁ (σ₈ rd) (σ₈f rd) := by
  obtain ⟨-, -, ed, i₁, hc, -, hr, rest⟩ :=
    SeqRD.delCursor (tailFin (Ψ := []) (Q₀ := T) (Q := T) (P := T) rd hV)
      (show (σ₇ rd).g.dels[0]? = some e from rfl)
  have h1 : i₁ = 1 := by
    have hlen : i₁ < 2 := by
      have := (List.getElem?_eq_some_iff.mp hr).1
      simpa [σ₈] using this
    rcases (show i₁ = 0 ∨ i₁ = 1 by omega) with rfl | rfl
    · simp [σ₈, e] at hr
    · rfl
  subst h1
  refine ⟨ed, 1, hc, rfl, ?_⟩
  rcases SeqRD.ownFrame rest with ⟨_, -, rest'⟩ | ⟨h, -⟩
  · cases rest'
  · exact h

/-- **Equal lists do not identify the erased run**: the other thread's
finish at the boundary is no erase of the call's run `0` and leaves the
list either erase would leave; along the boundary's `SeqRD` run the call's
run after it is the call's run before, at the edit's cursor, and every edit
explaining the edge with a cursor is the erase at `1`, the cursor kept at
`0`. -/
theorem identity_boundary (rd : ByteReader) :
    (∀ φ₁, ¬ EnvE_RDAt tid (.erase 0) (.del 0x40 0) (σ₅ rd) (σ₆ rd) φ₁) ∧
      (σ₅ rd).g.dels.eraseIdx 0 = (σ₅ rd).g.dels.eraseIdx 1 ∧
      (∃ (ed : DelsEdit) (i₁ : Nat), ed.cursor 0 = some i₁ ∧
        ed.Apply (σ₅ rd).g.dels (σ₆ rd).g.dels ∧ (σ₆ rd).g.dels[i₁]? = some e) ∧
      ∀ (ed : DelsEdit) (i₁ : Nat), ed.cursor 0 = some i₁ → ed.Apply (σ₅ rd).g.dels (σ₆ rd).g.dels →
        ed = .erase 1 ∧ i₁ = 0 := by
  refine ⟨(boundary_erase0 (Ψ := []) (Q := T) (P := T) rd).2, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, -⟩ := boundary_same rd
    exact h0.trans h1.symm
  · obtain ⟨-, -, ed, i₁, hc, happ, hr, -⟩ :=
      SeqRD.delCursor (boundary_erase1 (Ψ := []) (Q₀ := T) (Q := T) (P := T) rd).2.2.2
        (show (σ₅ rd).g.dels[0]? = some e from rfl)
    exact ⟨ed, i₁, hc, happ, hr⟩
  · intro ed i₁ hc happ
    cases ed with
    | keep => simp [DelsEdit.Apply, σ₅, σ₆] at happ
    | push =>
      obtain ⟨r, h⟩ := happ
      simp [σ₅, σ₆] at h
    | touch j =>
      obtain ⟨-, r, h⟩ := happ
      have := congrArg List.length h
      simp [σ₅, σ₆] at this
    | erase j =>
      obtain ⟨hj, -⟩ := happ
      have hj2 : j < 2 := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simpa [σ₅] using this
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp [DelsEdit.cursor] at hc
      · simp [DelsEdit.cursor] at hc
        exact ⟨rfl, hc.symm⟩

end Seq

/-! ## `DelRecord`'s run: the add after a passed test -/

section Rec

open LeanObjectModelTests.OwnDelRun LeanObjectModelTests.DelRecord
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check)

/-! ### The entry before `DelRecord`'s open release -/

/-- **The entry**: `OwnDelRun`'s view and threads' references, no release
in flight, the call holding its one reference to the root `0x400`. -/
def e₀ (rd : ByteReader) : RunState :=
  ⟨{ m₀ rd with pend := [] }, single 0x400, fun _ => False, fun _ => False, none⟩

/-- The call's reference to the root is one of the threads'. -/
theorem mineE_le (q : Nat) : single 0x400 q ≤ heldOf ((0x400, 1) :: hA) q := by
  by_cases h : q = 0x400
  · subst h; decide
  · simp [single, h]

/-- **The discipline at the entry**: the global invariant, no release in
flight, the call holding the root, the children the other threads'. -/
theorem discE₀ (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (e₀ rd) where
  inv := ⟨globalCount_of_check (l := lM (-1) SD1 (-2)) (hl := (0x400, 1) :: hA) (L := []) (D := [])
    (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => mineE_le q
  committed q := by
    rw [GState.markHeld_nil rfl, GState.pendHeld_nil rfl]
    show single 0x400 q + 0 + 0 + 0 + 0 ≤ heldOf ((0x400, 1) :: hA) q
    have := mineE_le q
    omega
  pendWF := ⟨fun a => by simp [e₀, m₀, GState.pendAcq], fun op h => by simp [e₀] at h,
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [e₀, m₀] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lM (-1) SD1 (-2))
  threadLocal := (RunState.threadLocal_of_ofList (s := e₀ fun _ => none) (hf := fun _ => 0)
    (lM (-1) SD1 (-2))).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [e₀, m₀])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [e₀, m₀]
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
  noCallLoan _ h := by simp [e₀] at h

/-- **The cut invariant at the entry** (`PhaseCut.of_idle`), no array
exempt, as `OwnDelSeq`'s entry has it (`DelPhase`'s `cutE₀`). -/
theorem cutR₀ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] [] (.base .idle) (e₀ rd) :=
  PhaseCut.of_idle ((DisciplineS.iff_nil rfl).mpr (discE₀ rd))
    (RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid)) (fun _ h => nomatch h)
    ⟨List.nodup_nil, by simp [e₀, m₀], by simp [e₀, m₀], by simp [e₀, m₀, Va, VM]⟩

/-- **The call's test of the root at `-1`** (`OwnRel.check`, as `OwnDelSeq`'s
`checkY`): the release opens, reaching `DelRecord`'s open release. -/
theorem checkR {rd : ByteReader} (hV : Va.WF A rd) :
    OwnRel A tid (fun _ => 0) [] (.check 0x400 (-1)) (fun _ => 0) (fun _ => 0) (e₀ rd) (σ (m₀ rd)) := by
  have h : OwnRel A tid (fun _ => 0) [] (.check 0x400 (R (-1)).1.rc) (fun _ => 0) (fun _ => 0) (e₀ rd)
      ⟨{ (e₀ rd).g with pend := .release tid 0x400 :: (e₀ rd).g.pend },
        fun q => (e₀ rd).mine q - single 0x400 q, (e₀ rd).mineTok, (e₀ rd).hfTok, (e₀ rd).callWin⟩ :=
    OwnRel.check_avail (o := R (-1)) (by decide) (by simp [GState.releasers, e₀, m₀])
      (by simp [e₀, m₀]) rfl (hV.countWordAt rfl) (by decide) (by decide)
      (show 1 ≤ single 0x400 0x400 by decide) (.root (.inl (by simp [e₀, single])))
      (GState.callIdle_nil rfl) (fun _ h => by simp [GState.writers, e₀, m₀] at h) rfl
  have hm : (fun q => (e₀ rd).mine q - single 0x400 q) = fun _ => 0 :=
    funext fun q => Nat.sub_self _
  rw [hm] at h
  exact h

/-- The call's test, as a trace step. -/
def stE (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₀ rd)⟩

/-- **`DelRecord`'s run from the entry** (`SeqRD`): the call's test of the
root, then `prefixQ₃`. -/
theorem prefixE {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} (rd : ByteReader) (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base .idle) (e₀ rd) (stE rd :: trQ₃ rd) (.del 0x400 0) :=
  .own (.inl ⟨.idle, .rel 0x400 (-1) false, rfl, rfl, .inr (.inl ⟨0x400, -1, false, rfl, rfl, checkR hV⟩)⟩)
    (fun _ h => by simp [e₀, m₀] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, e₀, m₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, e₀, m₀] at hw) (prefixQ₃ rd hV)

/-- **The add after the passed test is not a fresh drop**, on `DelRecord`'s
sequenced run (`prefixQ₃`) extended back to the entry `e₀` (`prefixE`): the
call tests the root, then, after its start and two skips, tests the child
`0xC0` at `LEAN_RC_STICKY_DROP + 1`, the record opens, another thread's split
increment (its test, then its landing) takes the count to
`LEAN_RC_STICKY_DROP`, and the call's own edge from there, split off
`prefixE` at its last cut (`GRunS.SeqOn.append_iff`), is, by
`OwnDelLoop.landing`, a `commit` at the record's slot (the root `0x400`'s
slot `2`) at that count making it `LEAN_RC_STICKY_DROP + 1`; a fresh
`decRef` there would not. -/
theorem landing_sticky {rd : ByteReader} (hV : Va.WF A rd) :
    (∃ i' t' ow, (m₅ rd).V.heap 0xC0 = some ow ∧ ow.1.rc = Layout.rcStickyDrop ∧
        OwnDelLoop A tid 0 (.commit i' t' 0x400 2 0xC0) (σ (m₅ rd)) (σ (m₆ rd)) ∧
        RcUpdate (fun rc => rc + 1) 0xC0 (m₅ rd).V (m₅ rd).rd (m₆ rd).V (m₆ rd).rd) ∧
      decRef Layout.rcStickyDrop ≠ some (Layout.rcStickyDrop + 1) := by
  obtain ⟨act, hl⟩ : ∃ act, OwnDelLoop A tid 0 act (σ (m₅ rd)) (σ (m₆ rd)) := by
    have hq := prefixE (Ψ := []) (Q₀ := T) (Q := T) (P := T) rd hV
    have htr : stE rd :: trQ₃ rd = (stE rd :: tr₄ rd ++ [stChk rd, stLand rd]) ++ [stCommit rd] := by
      simp [trQ₃]
    rw [htr] at hq
    obtain ⟨φₘ, -, hs⟩ := GRunS.SeqOn.append_iff.mp hq
    have hlast : RunStep.last (e₀ rd) (stE rd :: tr₄ rd ++ [stChk rd, stLand rd]) = σ (m₅ rd) := rfl
    rw [hlast] at hs
    unfold stCommit at hs
    cases hs with
    | own step _ _ _ rest =>
      cases rest
      rcases step with ⟨_, _, -, e, -⟩ | ⟨_, _, _, -, -, hst⟩ | ⟨_, i, act, -, -, -, -, h⟩ |
          ⟨_, _, -, e, -⟩
      · cases e
      · have := (OwnDelStart.frameAt hst).1
        simp [σ, m₅, m₆] at this
      · have hi : i = 0 := by
          obtain ⟨-, -, -, -, -, -, -, -, -, ⟨x, hx⟩, -⟩ := OwnDelLoop.frameAt h
          refine Classical.byContradiction fun hne => ?_
          rw [List.set_eq_of_length_le (by simp [σ, m₅]; omega)] at hx
          simp [σ, m₅, m₆] at hx
        subst hi
        exact ⟨act, h⟩
      · cases e
  have h0 : (σ (m₅ rd)).g.V.heap 0xC0 = some (LeanObjectModelTests.RelySteps.box SD) := rfl
  refine ⟨?_, landing_not_decRef (Int.le_refl _)⟩
  rcases OwnDelLoop.landing hl
      (show (m₅ rd).dels[0]? = some ⟨some (0x400, 2), [], some (tid, 0xC0)⟩ from rfl) rfl with
    ⟨a, k, o, ha, -, -, ⟨i', t', ow, hact, hwo, -, -, hup⟩ | ⟨_, _, ow, -, hwo, h1, -⟩⟩
  · simp at ha
    obtain ⟨rfl, rfl⟩ := ha
    subst hact
    refine ⟨i', t', ow, hwo, ?_, hl, hup⟩
    rw [h0] at hwo
    cases hwo
    rfl
  · rw [h0] at hwo
    cases hwo
    exact absurd h1 (by decide)

/-- **The commit writes the child's count word only**: its first byte
changed, every byte outside `[0xC0, 0xC4)` kept (`DelStepAt.rd_off`). -/
theorem commit_bytes {rd : ByteReader} (hV : Va.WF A rd) :
    (m₆ rd).rd 0xC0 ≠ (m₅ rd).rd 0xC0 ∧
      ∀ x, ¬ (0xC0 ≤ x ∧ x < 0xC4) → (m₆ rd).rd x = (m₅ rd).rd x := by
  refine ⟨?_, fun x hx => DelStepAt.rd_off (commitS hV) (by simp only [DelAct.WritesAt]; omega)⟩
  have h6 : (m₆ rd).rd 0xC0 = (rcBytes SD1)[0]? := by simp [m₆, rd₃, wr, rcBytes]
  have h5 : (m₅ rd).rd 0xC0 = (rcBytes SD)[0]? := by simp [m₅, rd₂, wr, rcBytes]
  rw [h6, h5]
  decide

end Rec

end LeanObjectModelTests.DelFrame
