/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelSeq
import LeanObjectModelTests.OwnDelRun

/-!
# Tests for `DelFrame`: the call's own deletion edges at the moving cursor

On the merged sequenced runs from entry:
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
- **Equal lists do not identify the erased run** (`identity_boundary`):
  at the boundary of `OwnDelSeq`, two empty runs, the other thread's
  finish leaves the list either erase would leave (`boundary_same`) and
  is no erase of the call's run (`boundary_erase0`); the call's run after it
  is fixed by the cursor (`SeqRD.delCursor`), not by the lists.
- **The add after a passed test is not a fresh drop** (`landing_sticky`),
  at `OwnDelRun`'s run: the call tests the child at
  `LEAN_RC_STICKY_DROP + 1`, another thread's split increment takes it to
  `LEAN_RC_STICKY_DROP`, and the call's next step is the add
  (`OwnDelLoop.landing`): `commit`, the count becoming
  `LEAN_RC_STICKY_DROP + 1`, where a fresh `decRef` would leave it
  (`landing_not_decRef`). The commit writes the child's count word and not
  the byte after it (`commit_bytes`).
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
  rcases hh with ⟨hbl, -⟩ | ⟨b, h, -, hD, -⟩
  · exact absurd hbl (show ¬ V₂.blocks = V₁.blocks by decide)
  · have hb' : b = 0x40 := Classical.byContradiction fun hne => by
      change ([] : List Nat) = [0x40].erase b at hD
      simp [List.erase_cons, Ne.symm hne] at hD
    rw [h, hb']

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
  obtain ⟨ed, i₁, hc, -, hr, -⟩ := SeqRD.delCursor (tailPush (Ψ := []) (Q₀ := T) (Q := T) (P := T) rd hV)
    (show (σ₇ rd).g.dels[0]? = some e from rfl)
  refine ⟨ed, i₁, hc, ?_, hr⟩
  have hlen : i₁ < 2 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [σ₈] using this
  rcases (show i₁ = 0 ∨ i₁ = 1 by omega) with rfl | rfl
  · simp [σ₈, e] at hr
  · rfl

/-- The trace from the cut after the call's start, at phase `del Y 0`:
the call's free, then the other threads' edges. -/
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

/-- **Equal lists do not identify the erased run**: the other thread's
finish at the boundary is no erase of the call's run `0`, leaves the list
either erase would leave, and the call's run after it is the call's run
before, at the edit's cursor. -/
theorem identity_boundary (rd : ByteReader) :
    (∀ φ₁, ¬ EnvE_RDAt tid (.erase 0) (.del 0x40 0) (σ₅ rd) (σ₆ rd) φ₁) ∧
      (σ₅ rd).g.dels.eraseIdx 0 = (σ₅ rd).g.dels.eraseIdx 1 ∧
      ∃ (ed : DelsEdit) (i₁ : Nat), ed.cursor 0 = some i₁ ∧ (σ₆ rd).g.dels[i₁]? = some e := by
  refine ⟨(boundary_erase0 (Ψ := []) (Q := T) (P := T) rd).2, ?_, ?_⟩
  · obtain ⟨h0, h1, -⟩ := boundary_same rd
    exact h0.trans h1.symm
  · obtain ⟨ed, i₁, hc, -, hr, -⟩ :=
      SeqRD.delCursor (boundary_erase1 (Ψ := []) (Q₀ := T) (Q := T) (P := T) rd).2.2.2
        (show (σ₅ rd).g.dels[0]? = some e from rfl)
    exact ⟨ed, i₁, hc, hr⟩

end Seq

/-! ## `OwnDelRun`'s run: the add after a passed test -/

section Rec

open LeanObjectModelTests.OwnDelRun

/-- **The add after the passed test is not a fresh drop**: at the call's
step after the other thread's split increment, the record open on the
child `0xC0`, the step is `commit` at the count `LEAN_RC_STICKY_DROP`,
which it makes `LEAN_RC_STICKY_DROP + 1`; a fresh `decRef` there would
leave it. -/
theorem landing_sticky {rd : ByteReader} (hV : Va.WF A rd) :
    (∃ ow, (m₅ rd).V.heap 0xC0 = some ow ∧ ow.1.rc = Layout.rcStickyDrop ∧
        RcUpdate (fun rc => rc + 1) 0xC0 (m₅ rd).V (m₅ rd).rd (m₆ rd).V (m₆ rd).rd) ∧
      decRef Layout.rcStickyDrop ≠ some (Layout.rcStickyDrop + 1) := by
  have hl : OwnDelLoop A tid 0 (.commit 0 tid 0x400 2 0xC0) (σ (m₅ rd)) (σ (m₆ rd)) :=
    (runMT hV).2.2.2.2.2.1
  refine ⟨?_, landing_not_decRef (Int.le_refl _)⟩
  rcases OwnDelLoop.landing hl
      (show (m₅ rd).dels[0]? = some ⟨some (0x400, 2), [], some (tid, 0xC0)⟩ from rfl) rfl with
    ⟨_, _, _, _, ow, -, hwo, -, -, hup⟩ | ⟨_, _, _, _, _, he, -⟩
  · refine ⟨ow, hwo, ?_, hup⟩
    have h0 : (m₅ rd).V.heap 0xC0 = some (LeanObjectModelTests.RelySteps.box SD) := rfl
    rw [h0] at hwo
    cases hwo
    rfl
  · cases he

/-- **The commit writes the child's count word only**: its first byte
changed, the byte after it kept (`DelStepAt.rd_off`). -/
theorem commit_bytes {rd : ByteReader} (hV : Va.WF A rd) :
    (m₆ rd).rd 0xC0 ≠ (m₅ rd).rd 0xC0 ∧ (m₆ rd).rd 0xC4 = (m₅ rd).rd 0xC4 := by
  refine ⟨?_, DelStepAt.rd_off (commitS hV) (by simp only [DelAct.WritesAt]; omega)⟩
  have h6 : (m₆ rd).rd 0xC0 = (rcBytes SD1)[0]? := by simp [m₆, rd₃, wr, rcBytes]
  have h5 : (m₅ rd).rd 0xC0 = (rcBytes SD)[0]? := by simp [m₅, rd₂, wr, rcBytes]
  rw [h6, h5]
  decide

end Rec

end LeanObjectModelTests.DelFrame
