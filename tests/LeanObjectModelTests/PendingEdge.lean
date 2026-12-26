/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.ArrayGlobal

/-!
# A pending increment for a written edge, and an in-place update, in a run

Non-vacuity of `Discipline.pendingEdge` and `GRun.callMut`. The caller
holds the multi-threaded box `B` (`0x40`, count `-2`), protected, and a
single-threaded ref `S` (`0x200`, count 1, holding `lean_box(0)`), which
it lends to the call to set in place. Another thread is paused in
`lean_copy_expand_array` on a shared source `SA` (`0x500`, its slot to
`B` counted): its fresh array `R` (`0x100`) has its slot to `B` written
and the increment pending. `B`'s count is the caller's reference and
`SA`'s slot. A third thread holds a box `E` (`0x300`) alone.

- The pending increment, attributed to its edge (`edgeInc 0x100 0x40`),
  is in the discipline (`discipline₀`, through `pendingEdge`);
  unattributed (`incPending 0x40`, the same count by
  `GlobalCount.settleEdge`), the state is outside it (`not_discipline`):
  the caller's protected `B` would count it among the acquisitions in
  progress. That is this state's: `committed` rejects an unattributed
  increment only when the threads' references leave no room for it,
  as here, where the caller's is the only one.
- The run: the third thread rewrites `E`'s scalars in place
  (`EnvStepP.update`, an `OtherStep`), then the call sets `S` to
  `lean_box(1)` (`OwnStepM.update`, `Ref.set` (`lean_st_ref_swap`) on a borrowed
  ref). `GRun.callMut` gives the discipline at the end, a `Rely` step on
  `B` (the pending increment covered), and `S`'s in-place run, while no
  `Rely` step on `S` holds (`not_rely`).
-/

namespace LeanObjectModelTests.PendingEdge

open LeanObjectModel LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-- The paused copy's fresh array, its one slot written to the box. -/
def R : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [0x40])

/-- The copy's shared source, whose slot to the box owns a counted
reference until the source is dropped after the loop
(`lean_copy_expand_array`, object.cpp). -/
def SA : Obj := (⟨-1, 0, 0, Layout.tagArray⟩, .array 1 [0x40])

/-- A single-threaded ref holding the word `w`. -/
def S (w : Nat) : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [w])

/-- A single-threaded box of `v`. -/
def E (v : Nat) : Obj := (⟨1, 16, 0, 0⟩, .ctor [] (leBytes 8 v))

def l : List (Nat × Obj) :=
  [(0x40, RelySteps.box (-2)), (0x100, R), (0x200, S 1), (0x300, E 7), (0x500, SA)]

/-- The threads' references: the caller's to the box and to the ref, the
paused copier's to its array and its source, the third thread's to its
box. The box's count, 2, is the caller's reference and the source's
slot; the fresh array's slot waits for its increment. -/
def hl : List (Nat × Nat) := [(0x40, 1), (0x100, 1), (0x200, 1), (0x300, 1), (0x500, 1)]

/-- The caller's references. -/
def hf : Nat → Nat := heldOf [(0x40, 1), (0x200, 1)]

/-- The caller protects the box and the ref, -/
abbrev Q : Nat → Prop := fun a => a = 0x40 ∨ a = 0x200

/-- and lets the call update the ref in place: its own steps protect the box. -/
abbrev Q₀ : Nat → Prop := (· = 0x40)

def V₀ : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x100, 32), (0x200, 16), (0x300, 16), (0x500, 32)]⟩

/-- The heaps after the third thread's update and after the call's, as
lists: their readers lay the objects out. -/
def l₁ : List (Nat × Obj) :=
  [(0x40, RelySteps.box (-2)), (0x100, R), (0x200, S 1), (0x300, E 9), (0x500, SA)]

def l₂ : List (Nat × Obj) :=
  [(0x40, RelySteps.box (-2)), (0x100, R), (0x200, S 3), (0x300, E 9), (0x500, SA)]

/-- Each state's bytes encode its heap, every block the size of its
object. -/
theorem enc₀ : EncodesList A l (readerOf l) := by decide
theorem enc₁ : EncodesList A l₁ (readerOf l₁) := by decide
theorem enc₂ : EncodesList A l₂ (readerOf l₂) := by decide
example : V₀.blocks = l.map fun q => (q.1, q.2.extent) := by decide

/-- The increment pending for `R`'s edge, attributed to it. -/
def L₀ : List InFlight := [.edgeInc 0x100 0x40]

/-- The copier's record: copying `SA` into `R` (one slot, stored, its
increment outstanding), parking its references to both. -/
def W : EdgeWriter := ⟨0x100, .copy 0x500, 1, 1, [0]⟩

/-- The operations in flight: the copier's. -/
def P : List PendingOp := [.writer W]

def g₀ : GState := ⟨V₀, readerOf l, heldOf hl, L₀, [], [], [], [], [], P⟩

def s₀ : RunState := ⟨g₀, fun _ => 0, fun _ => False, fun _ => False, none⟩

def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x300 (E 9) }

def s₁ : RunState := ⟨{ g₀ with V := V₁, rd := readerOf l₁ }, fun _ => 0, fun _ => False, fun _ => False, none⟩

def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x200 (S 3) }

def s₂ : RunState := ⟨{ g₀ with V := V₂, rd := readerOf l₂ }, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-! ## The shape of the run's heaps -/

structure Shape (H : LeanHeap) : Prop where
  at40 : H 0x40 = some (RelySteps.box (-2))
  at100 : H 0x100 = some R
  at200 : H 0x200 = some (S 1) ∨ H 0x200 = some (S 3)
  at300 : H 0x300 = some (E 7) ∨ H 0x300 = some (E 9)
  at500 : H 0x500 = some SA
  off : ∀ x, x ≠ 0x40 → x ≠ 0x100 → x ≠ 0x200 → x ≠ 0x300 → x ≠ 0x500 → H x = none

theorem shape₀ : Shape V₀.heap where
  at40 := rfl
  at100 := rfl
  at200 := .inl rfl
  at300 := .inl rfl
  at500 := rfl
  off x h1 h2 h3 h4 h5 := by
    simp [V₀, l, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
      beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5]

theorem shape₁ : Shape V₁.heap where
  at40 := rfl
  at100 := rfl
  at200 := .inl rfl
  at300 := .inr rfl
  at500 := rfl
  off x h1 h2 h3 h4 h5 := by
    simp only [V₁, LeanHeap.set, h4, ↓reduceIte]; exact shape₀.off x h1 h2 h3 h4 h5

theorem shape₂ : Shape V₂.heap where
  at40 := rfl
  at100 := rfl
  at200 := .inr rfl
  at300 := .inr rfl
  at500 := rfl
  off x h1 h2 h3 h4 h5 := by
    simp only [V₂, LeanHeap.set, h3, ↓reduceIte]; exact shape₁.off x h1 h2 h3 h4 h5

/-- The references in the heaps: `R`'s and the source's slots to the box. -/
theorem refs_only {H : LeanHeap} (hS : Shape H) {w x : Nat} {ow : Obj} (h : H w = some ow)
    (hx : 0 < ow.2.refs.count x) : (w = 0x100 ∨ w = 0x500) ∧ x = 0x40 := by
  by_cases e1 : w = 0x40
  · subst e1; rw [hS.at40] at h; cases h; simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hx
  by_cases e2 : w = 0x100
  · subst e2; rw [hS.at100] at h; cases h
    refine ⟨.inl rfl, Classical.byContradiction fun e => ?_⟩
    simp [R, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm e] at hx
  by_cases e3 : w = 0x200
  · subst e3
    rcases hS.at200 with h' | h' <;> rw [h'] at h <;> cases h <;>
      simp [S, ObjBody.refs, IsScalar] at hx
  by_cases e4 : w = 0x300
  · subst e4
    rcases hS.at300 with h' | h' <;> rw [h'] at h <;> cases h <;>
      simp [E, ObjBody.refs, ObjBody.fields] at hx
  by_cases e5 : w = 0x500
  · subst e5; rw [hS.at500] at h; cases h
    refine ⟨.inr rfl, Classical.byContradiction fun e => ?_⟩
    simp [SA, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm e] at hx
  rw [hS.off w e1 e2 e3 e4 e5] at h; cases h

theorem hf_eq (q : Nat) : hf q = (if q = 0x40 then 1 else 0) + if q = 0x200 then 1 else 0 := by
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x200
    · subst h2; decide
    · simp [hf, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, h1, h2]

theorem held_eq (q : Nat) : heldOf hl q =
    (if q = 0x40 then 1 else 0) + (if q = 0x100 then 1 else 0) + (if q = 0x200 then 1 else 0) +
      (if q = 0x300 then 1 else 0) + if q = 0x500 then 1 else 0 := by
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x100
  · subst h2; decide
  by_cases h3 : q = 0x200
  · subst h3; decide
  by_cases h4 : q = 0x300
  · subst h4; decide
  by_cases h5 : q = 0x500
  · subst h5; decide
  simp [heldOf, hl, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h4, beq_false_of_ne h5, h1, h2, h3, h4, h5]

theorem hf_le (q : Nat) : hf q ≤ heldOf hl q := by
  rw [hf_eq, held_eq]; split <;> split <;> split <;> split <;> split <;> omega

/-- The caller's references and the copier's parked ones are held. -/
theorem hfW_le (q : Nat) : hf q + W.parked q ≤ heldOf hl q := by
  by_cases a : q = 0x40
  · subst a; decide
  by_cases b : q = 0x100
  · subst b; decide
  by_cases c : q = 0x200
  · subst c; decide
  by_cases d : q = 0x300
  · subst d; decide
  by_cases e : q = 0x500
  · subst e; decide
  simp only [W, EdgeWriter.parked]
  rw [hf_eq, held_eq]; simp [a, b, c, d, e]

/-- The states of the run: the heaps of `Shape`, the threads' references
and the ledger of the entry, the call holding nothing. -/
structure St (s : RunState) : Prop where
  shape : Shape s.g.V.heap
  held : s.g.held = heldOf hl
  mine : s.mine = fun _ => 0
  L : s.g.L = L₀
  D : s.g.D = []
  dels : s.g.dels = []
  marks : s.g.marks = []
  mineTok : s.mineTok = fun _ => False
  hfTok : s.hfTok = fun _ => False
  pend : s.g.pend = P

theorem st₀ : St s₀ := ⟨shape₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem st₁ : St s₁ := ⟨shape₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem st₂ : St s₂ := ⟨shape₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No increment is pending in the run: the ledger is the edge's. -/
theorem noInc {s : RunState} (hs : St s) (q : Nat) : s.g.L.count (.incPending q) = 0 := by
  rw [hs.L]; simp [L₀]

/-- The only edge writer is the copier. -/
theorem writers {s : RunState} (hs : St s) : s.g.writers = [W] := by
  rw [GState.writers, hs.pend]; rfl

/-- The copier parks its references to `R` and `SA`. -/
theorem pendHeld {s : RunState} (hs : St s) (q : Nat) : s.g.pendHeld q = W.parked q := by
  simp [GState.pendHeld, hs.pend, P, PendingOp.parked]

/-- What the call sees: the box, the ref and the shared source. -/
theorem visible_only {s : RunState} (hs : St s) {x : Nat} (h : Visible hf s x) :
    x = 0x40 ∨ x = 0x200 ∨ x = 0x500 := by
  induction h with
  | @root r hr =>
    rw [hs.mine] at hr
    rcases hr with hr | ⟨⟨o, ho, hu, -⟩, -⟩
    · rw [hf_eq] at hr
      by_cases h1 : r = 0x40
      · exact .inl h1
      · by_cases h2 : r = 0x200
        · exact .inr (.inl h2)
        · simp [h1, h2] at hr
    · have hS := hs.shape
      by_cases e1 : r = 0x40
      · exact .inl e1
      by_cases e2 : r = 0x100
      · subst e2; rw [hS.at100] at ho; cases ho; simp [R, isUnshared] at hu
      by_cases e3 : r = 0x200
      · exact .inr (.inl e3)
      by_cases e4 : r = 0x300
      · subst e4; rcases hS.at300 with h' | h' <;> rw [h'] at ho <;> cases ho <;>
          simp [E, isUnshared] at hu
      by_cases e5 : r = 0x500
      · exact .inr (.inr e5)
      rw [hS.off r e1 e2 e3 e4 e5] at ho; cases ho
  | @edge y z o _ ho hlt _ ih =>
    exact .inl (refs_only hs.shape ho (by omega)).2

/-- What the other threads reach is not the ref: the caller holds its
one reference. -/
theorem accessible_not {s : RunState} (hs : St s) {x : Nat} (h : Accessible hf s x) :
    x ≠ 0x200 := by
  induction h with
  | @root r hr =>
    rintro rfl
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · rw [hs.mine, hs.held] at hr; exact absurd hr (by decide)
    · rcases hs.shape.at200 with h' | h' <;> rw [h'] at ho <;> cases ho <;> simp [S] at h0
  | @edge y z o _ ho hlt _ ih =>
    rw [(refs_only (x := z) hs.shape ho (by omega)).2]; decide

/-- Nothing is being deleted. -/
theorem not_delAccess {s : RunState} (hs : St s) {x : Nat} : ¬ DelAccess s x := by
  intro h
  induction h with
  | root hr => rw [hs.D] at hr; cases hr
  | edge _ _ _ _ ih => exact ih

theorem not_visible_R {s : RunState} (hs : St s) : ¬ Visible hf s 0x100 := fun h => by
  rcases visible_only hs h with h | h | h <;> cases h

/-- A step keeping the copy's source, the copier's lender, as it was keeps
the lenders' objects. -/
theorem pendKept_of {s s' : RunState} (hp : s.g.pend = P) (h5 : s.g.V.heap 0x500 = some SA)
    (h5' : s'.g.V.heap 0x500 = some SA) (hD : s'.g.D = []) (hL : s'.g.L = s.g.L) :
    s.g.PendKept s'.g := by
  intro op hop y hy o ho
  rw [hp, P, List.mem_singleton] at hop; subst hop
  simp only [PendingOp.keptAt, PendingOp.nodes, EdgeWriter.nodes, W, List.mem_singleton] at hy
  subst hy
  rw [h5] at ho; cases ho
  exact ⟨⟨SA, h5', rfl, id, fun _ => id⟩, by rw [hD]; exact List.not_mem_nil, fun z => by rw [hL]⟩

/-- The discipline, in every state of the run. -/
theorem discipline {s : RunState} (hs : St s) (hinv : s.g.Inv) : Discipline Q hf s where
  noCallLoan _ h := by rw [hs.pend, P, List.mem_singleton] at h; subst h; rfl
  inv := hinv
  markHeld_le := RunState.markHeld_le_of_nil hs.marks fun q => by
    rw [hs.mine, hs.held]; have := hf_le q; simp only; omega
  committed q := by
    rw [GState.markHeld_nil hs.marks, pendHeld hs, noInc hs, hs.mine, hs.held]
    have := hfW_le q; simp only; omega
  pendWF := ⟨fun a => by simp [noInc hs, GState.pendAcq, hs.pend, P, PendingOp.acquires],
    (fun op h => by
      rw [hs.pend, P, List.mem_singleton] at h; subst h
      intro y hy
      simp only [EdgeWriter.nodes, W, List.mem_singleton] at hy
      subst hy
      exact ⟨by rw [hs.D]; exact List.not_mem_nil, _, _, _, hs.shape.at500⟩),
    by rw [GState.releasers, hs.pend, hs.dels, hs.marks]; exact List.nodup_nil,
    by rw [hs.dels]; exact fun _ h => (nomatch h), by rw [hs.marks]; exact fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks hs.marks
  ledgerWF := GState.ledgerWF_of_clean (by rw [hs.L]; rfl)
  winNotQ _ _ _ _ h := by rw [hs.pend, P] at h; simp at h
  sharedClosed y oy x hy hu _ _ hlt := by
    -- the shared objects are the box, with no references, and the copy's
    -- source, whose one reference is to the box
    have hS := hs.shape
    have hx : 0 < oy.2.refs.count x := by omega
    by_cases e5 : y = 0x500
    · subst e5; rw [hS.at500] at hy; cases hy
      have : x = 0x40 := by simp [SA, ObjBody.refs, ObjBody.fields] at hx; exact hx.1
      subst this; exact ⟨_, hS.at40, by decide⟩
    · exfalso
      by_cases e4 : y = 0x40
      · subst e4; rw [hS.at40] at hy; cases hy; simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hx
      by_cases e1 : y = 0x100
      · subst e1; rw [hS.at100] at hy; cases hy; exact absurd hu (by decide)
      by_cases e2 : y = 0x200
      · subst e2; rcases hS.at200 with h | h <;> rw [h] at hy <;> cases hy <;>
          exact absurd hu (by decide)
      by_cases e3 : y = 0x300
      · subst e3; rcases hS.at300 with h | h <;> rw [h] at hy <;> cases hy <;>
          exact absurd hu (by decide)
      rw [hS.off y e4 e1 e2 e3 e5] at hy; cases hy
  present a ha := by
    rcases ha with rfl | rfl
    · rw [hs.shape.at40]; rfl
    · rcases hs.shape.at200 with h | h <;> rw [h] <;> rfl
  notDeleting _ _ h := by rw [hs.D] at h; cases h
  retained a o ha ho hrc := by
    rcases ha with rfl | rfl
    · exact .root (by decide)
    · rcases hs.shape.at200 with h | h <;> rw [h] at ho <;> cases ho <;> simp [S] at hrc
  threadLocal x o hca ho hu := by
    -- what the call reaches unshared is `S`, which the other threads do not reach
    refine ⟨fun h => ?_, not_delAccess hs⟩
    rcases visible_only hs (CallAccessible.visible hca) with rfl | rfl | rfl
    · rw [hs.shape.at40] at ho; cases ho; exact absurd hu (by decide)
    · exact accessible_not hs h rfl
    · rw [hs.shape.at500] at ho; cases ho; exact absurd hu (by decide)
  owned a o ha ho hpos := by
    rcases ha with rfl | rfl
    · rw [hs.shape.at40] at ho; cases ho; exact absurd hpos (by decide)
    · exact ⟨fun h => accessible_not hs h rfl, not_delAccess hs⟩
  staleSource _ _ h := absurd h (by rw [hs.L]; simp [L₀])
  deletions := .empty hs.D hs.dels
  tokens := ⟨fun _ h => by rw [hs.mineTok] at h; exact h.elim,
    fun _ h => by rw [hs.mineTok, hs.hfTok] at h; rcases h with h | h <;> exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil hs.marks _)
  marked _ h := by rw [hs.marks] at h; exact absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil hs.marks _)
  disjoint := by rw [hs.marks]; exact List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil hs.marks _)
  markedShared _ h := absurd h (GState.not_marked_nil hs.marks _)
  markedHidden _ h := absurd h (GState.not_marked_nil hs.marks _)
  callParked := (GState.callIdle_nil hs.marks).callParked_le _
  callMark := (GState.callIdle_nil hs.marks).callMark
  callOne := (GState.callIdle_nil hs.marks).callOne
  pendingEdge := by
    have hsw : s.g.slotWord 0x100 0 = 0x40 := by simp [GState.slotWord, hs.shape.at100, R, ObjBody.elems]
    refine ⟨fun r a => ?_, by rw [writers hs]; decide, fun w hw => ?_, fun w hw => ?_⟩
    · simp only [GState.writerEntries, writers hs, W, List.flatMap_cons, List.flatMap_nil,
        List.map_cons, List.map_nil, List.append_nil, hsw, hs.L]
      rfl
    · rw [writers hs, List.mem_singleton] at hw
      subst hw
      refine ⟨⟨_, 1, [0x40], hs.shape.at100, rfl, by decide, by decide⟩,
        by rw [hs.D]; exact List.not_mem_nil, GState.not_reserved_nil hs.marks _,
        fun z => by rw [hs.L]; simp [L₀], by decide,
        fun k hk => by
          simp only [W, List.mem_singleton] at hk
          subst hk; exact ⟨by decide, by show ¬ IsScalar (s.g.slotWord 0x100 0); rw [hsw]; decide⟩,
        by rw [hs.held]; rfl,
        fun o ho => by
          change s.g.V.heap 0x100 = some o at ho
          rw [hs.shape.at100] at ho; cases ho; rfl,
        by rw [hs.L]; exact (by decide : ∀ x ∈ L₀, x.target = 0x100 → x.src.isSome ∨ 0 ≤ x.weight),
        fun y hy => by
          cases hy
          exact ⟨by rw [hs.shape.at500]; rfl, fun z => by rw [hs.L]; simp [L₀]⟩,
        (fun v h => nomatch h), fun k hk => ?_⟩
      -- the copy's source owns its slot to the box
      simp only [W, List.mem_singleton] at hk
      subst hk
      refine ⟨0x500, .inr rfl, _, hs.shape.at500, ?_⟩
      show s.g.L.count _ + s.g.L.count _ < List.count (s.g.slotWord 0x100 0) [0x40]
      rw [hsw, hs.L]
      simp [L₀]
    · rw [writers hs, List.mem_singleton] at hw
      subst hw
      exact not_visible_R hs

/-! ## The pending increment, attributed and not -/

theorem inv₀ : s₀.g.Inv :=
  ⟨globalCount_of_check (l := l) (hl := hl) (L := L₀) (by decide), fun _ h => by cases h⟩

theorem discipline₀ : Discipline Q hf s₀ := discipline st₀ inv₀

/-! ### The ledger premise at the call's entry, with the attributed increment

`Discipline.callReads` at `s₀`, the call reading the box from its global
(the caller's reference): the attributed increment's target is kept
(`hedge`): the copier's slot from `R` gives no witness, its entry
discounting it (`R`'s one slot is not more than its one `edgeInc`), but
the source `SA`'s counted slot is an owning edge from `SA`, kept by the
copier's reference to it, and the box's own balance, the caller's
reference less the increment with its edge added back, is one. -/

/-- The discounted slot is no owning edge. -/
example : ¬ s₀.g.OwnsEdge 0x100 0x40 := fun ⟨o, ho, hlt⟩ => by
  have ho : V₀.heap 0x100 = some o := ho
  rw [shape₀.at100] at ho; cases ho; revert hlt; decide

/-- `SA`'s slot is one, from an object kept by its holder's reference. -/
example : Kept (fun q => s₀.g.held q - s₀.mine q) s₀.g.L s₀.g.D s₀.g.V.heap 0x40 :=
  .edge (y := 0x500) (oy := SA) (.root (by simp [s₀, g₀]) (by decide)) shape₀.at500 (by decide)
    (by simp [s₀, g₀]) (by decide)

/-- **The bridge admits the attributed increment** (`Discipline.callReads`,
premise-free but for the globals' roots: the attributed increment's target
is kept by the writer's lender record, `Discipline.hedge_kept`, and no
object is undercounted, `Discipline.ledgerWF`). -/
example : CallReads (· = 0x40) (fun q => s₀.g.held q - s₀.mine q) s₀.g.L s₀.g.D
    (CallState.entry [] s₀.g.V s₀.g.rd) :=
  discipline₀.callReads (G := (· = 0x40)) (xs := []) (funext fun q => by simp [s₀, argRefs])
    (fun g hg => .inl (by subst hg; decide))

/-- **`hedge` from the writer's lender record** (`Discipline.hedge_of_writers`):
the attributed increment's target is kept by the copy source `SA`'s owning
edge (`EdgeWriter.WF.lend`), given only that neither the box nor the writer's
node `SA` has a negative correction; nothing about the increment itself is
asked. `Discipline.hedge_kept` derives that from `Discipline.ledgerWF`. -/
example : ∀ r c o, InFlight.edgeInc r c ∈ s₀.g.L →
    (CallState.entry [] s₀.g.V s₀.g.rd).Reads (· = 0x40) c → s₀.g.V.heap c = some o →
    (rcKind o.1.rc).logical.isSome →
    Kept (fun q => s₀.g.held q - s₀.mine q) s₀.g.L s₀.g.D s₀.g.V.heap c :=
  have hm : s₀.mine = argRefs [] := funext fun q => by simp [s₀, argRefs]
  have hroots : ∀ g, g = 0x40 → 0 < hf g ∨ (∃ o, s₀.g.V.heap g = some o ∧ o.1.rc = 0) ∧
      g ∉ s₀.g.D := fun g hg => .inl (by subst hg; decide)
  discipline₀.hedge_of_writers (K := []) (List.append_nil _).symm rfl hm.symm hroots
    fun _ _ _ _ _ => ⟨by simp [s₀, g₀, L₀], resetDown_eq_zero fun _ h => by simp [s₀, g₀, L₀] at h⟩

/-- The same, premise-free (`Discipline.hedge_kept`). -/
example : ∀ r c o, InFlight.edgeInc r c ∈ s₀.g.L →
    (CallState.entry [] s₀.g.V s₀.g.rd).Reads (· = 0x40) c → s₀.g.V.heap c = some o →
    (rcKind o.1.rc).logical.isSome →
    Kept (fun q => s₀.g.held q - s₀.mine q) s₀.g.L s₀.g.D s₀.g.V.heap c :=
  discipline₀.hedge_kept (K := []) (List.append_nil _).symm rfl
    (funext fun q => by simp [s₀, CallState.entry, argRefs]) fun g hg => .inl (by subst hg; decide)

/-- The same state with the increment left unattributed. -/
def sU : RunState := ⟨{ g₀ with L := [.incPending 0x40] }, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- It is a state of the global invariant, the same count either way
(`GlobalInv.settleEdge`), -/
theorem invU : sU.g.Inv := GlobalInv.settleEdge (L := []) inv₀

/-- but outside the discipline: the caller's protected box counts the
pending increment among the acquisitions in progress. -/
theorem not_discipline : ¬ Discipline Q hf sU := fun hd =>
  absurd (hd.committed 0x40) (by decide)

/-- Attributed, the edge backs the entry: `R` holds the slot. -/
example : s₀.g.L.count (.stale 0x100 0x40) + s₀.g.L.count (.edgeInc 0x100 0x40) ≤
    R.2.refs.count 0x40 := by decide

/-! ## The run -/

theorem off₁ {x : Nat} (hx : x ≠ 0x300) : V₁.heap x = V₀.heap x := by
  show (if x = 0x300 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h hx

theorem off₂ {x : Nat} (hx : x ≠ 0x200) : V₂.heap x = V₁.heap x := by
  show (if x = 0x200 then _ else _) = _
  exact ite_eq_right_iff.mpr fun h => absurd h hx

/-- The third thread's update writes only its box's storage. -/
theorem writes₁ : WritesOnly (readerOf l) (readerOf l₁) 0x300 (E 7).extent := by
  intro x hx
  have h7 : (E 7).encode.length = 16 := by decide
  have h9 : (E 9).encode.length = 16 := by decide
  have he : (E 7).extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x300 ≤ x ∧ x < 0x300 + 16) := by omega
  simp only [readerOf, l, l₁, List.find?_cons, h7, h9, hn, decide_false]

/-- The call's update writes only the ref's storage. -/
theorem writes₂ : WritesOnly (readerOf l₁) (readerOf l₂) 0x200 (S 1).extent := by
  intro x hx
  have h1 : (S 1).encode.length = 16 := by decide
  have h3 : (S 3).encode.length = 16 := by decide
  have he : (S 1).extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x200 ≤ x ∧ x < 0x200 + 16) := by omega
  simp only [readerOf, l₁, l₂, List.find?_cons, h1, h3, hn, decide_false]

/-- The third thread's in-place update of its box: its scalars rewritten
(`lean_ctor_set_uint64` on an exclusive cell). -/
theorem upd₁ : UpdateStep A Q (fun _ => 0) (fun _ => 0) s₀.g s₁.g 0x300 (E 7) (E 9) where
  obj := rfl
  act := .layout (objs := []) (sc := leBytes 8 7) (tag := 0) rfl (by decide) (by decide)
  guard := by simp [Obj.UpdateGuard, E]
  notQ := by decide
  notD := List.not_mem_nil
  noStale z := by simp [s₀, g₀, L₀]
  consumed_le _ := Nat.zero_le _
  recv := .inl (by decide)
  view := rfl
  held := funext fun _ => by simp [s₀, s₁, g₀]
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writes₁
  objAt _ := enc₁.1 (0x300, E 9) (by simp [l₁])
  padded _ objs sc h x h1 h2 := by
    simp only [E, ObjBody.ctor.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have he : (E 9).extent = 16 := by decide
    have hl : (leBytes 8 9).length = 8 := by decide
    simp only [he, hl, List.length_nil, Layout.ctorObjsOff] at h1 h2; omega

/-- The update changes only its box (`GState.Changed`): its heap entry
and its bytes, which are its own storage. -/
theorem changed₁ {x : Nat} (hx : s₀.g.Changed s₁.g x) : x = 0x300 :=
  hx.elim (fun h => Classical.byContradiction fun e => h (off₁ e)) fun hb =>
    hb.eq_of_writes writes₁ fun z o hz e => by
      have hm := mem_of_lookup (l := l) hz
      simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact absurd rfl e

/-- The third thread's update is another thread's step: it changes only
its own box, which it alone holds. -/
theorem step₁ {Ψ : RetPolicy} : OtherStep A Ψ Q hf (fun _ => 0) (fun _ => 0) s₀ s₁ := by
  refine ⟨.update upd₁ (upd₁.updateKeeps_of_keepQ rfl (UpdateAct.keepQ_of_refs upd₁.act fun _ hu => absurd hu (Nat.lt_irrefl 0))), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho _ hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun w hw _ => ?_, rfl, .inl rfl,
    pendKept_of rfl st₀.shape.at500 st₁.shape.at500 rfl rfl, fun _ _ => rfl⟩
  · show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  · rw [GState.markHeld_nil rfl, pendHeld st₁, noInc st₀]
    show 0 + 0 + hf q + 0 + W.parked q + 0 ≤ heldOf hl q; have := hfW_le q; omega
  · rcases hx with hx | hx
    · obtain rfl : x = 0x300 := changed₁ hx
      exact .inr (.inl (.root (.inl (by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x300
    · subst e; cases hx; simp [E, ObjBody.refs, ObjBody.fields] at hy
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from off₁ e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x300 := changed₁ hne
    decide
  · by_cases e : x = 0x300
    · subst e; cases ho'; simp [E, ObjBody.refs, ObjBody.fields] at hlt
    · rw [show s₁.g.V.heap x = s₀.g.V.heap x from off₁ e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)
  · rw [writers st₀, List.mem_singleton] at hw
    subst hw
    exact ⟨rfl, List.not_mem_nil, GState.not_reserved_nil rfl _, fun _ => rfl⟩

/-- **The ledger premise again after the other thread's step**
(`Discipline.callReads_lift`): the discipline the step keeps
(`OtherStep.discipline`), at the state it reaches re-anchored as a lift
of the call's state there (`RunState.lift_entry`), gives the premise at
that state, the attributed increment's target kept by the box's balance,
with nothing asked of the step. -/
example : CallReads (· = 0x40) (fun q => s₁.g.held q - s₁.mine q) s₁.g.L s₁.g.D
    (CallState.entry [] s₁.g.V s₁.g.rd) := by
  have e : s₁.lift [] (CallState.entry [] s₁.g.V s₁.g.rd) = s₁ :=
    RunState.lift_entry (funext fun q => by simp [s₁, argRefs]) (fun _ => Nat.zero_le _)
      (fun _ h => h)
  have hd₁ : Discipline Q hf (s₁.lift [] (CallState.entry [] s₁.g.V s₁.g.rd)) := by
    rw [e]; exact (step₁.discipline (Ψ := []) discipline₀).2.1
  exact Discipline.callReads_lift (G := (· = 0x40)) hd₁ (fun g hg => .inl (by subst hg; decide))

/-- The ref's store, `lean_box(0)` replaced by `lean_box(1)`: a scalar
exchanged, no reference moving. -/
theorem act₂ : UpdateAct (S 1) (S 3) (fun _ => 0) (fun _ => 0) := by
  have h := UpdateAct.store (o := S 1) (SlotStore.ref (size := 16) (u := 1) (v := 3))
  simpa [S, ObjBody.refWord, IsScalar] using h

/-- The call's in-place update of the ref its caller lent it. -/
theorem upd₂ : UpdateStep A Q₀ (fun _ => 0) (fun _ => 0) s₁.g s₂.g 0x200 (S 1) (S 3) where
  obj := rfl
  act := act₂
  guard := by simp [Obj.UpdateGuard, S]
  notQ := by decide
  notD := List.not_mem_nil
  noStale z := by simp [s₁, g₀, L₀]
  consumed_le _ := Nat.zero_le _
  recv := .inl (by decide)
  view := rfl
  held := funext fun _ => by simp [s₁, s₂, g₀]
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writes₂
  objAt _ := enc₂.1 (0x200, S 3) (by simp [l₂])
  padded _ _ _ h := nomatch h

/-- **The call's in-place update as its own step**, on a borrowed
single-threaded ref (`Ref.set`, `lean_st_ref_swap`): the ref is outside the own
steps' `Q₀`, the call's thread's alone. -/
theorem own₂ {Ψ : RetPolicy} : OwnStepM A Ψ Q₀ Q hf (fun _ => 0) (fun _ => 0) s₁ s₂ :=
  .update upd₂ (.inr (.inl ⟨16, [1], .inl rfl, by decide⟩))
    ⟨fun h => accessible_not st₁ h rfl, not_delAccess st₁⟩ (fun _ => Nat.zero_le _) rfl rfl rfl
    (GState.callIdle_nil rfl)
    (upd₂.updateKeeps_of_keepQ rfl (UpdateAct.keepQ_of_refs upd₂.act fun _ hu => absurd hu (Nat.lt_irrefl 0)))

theorem run {Ψ : RetPolicy} : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) (fun q => (fun _ => 0) q + (fun _ => 0) q)
    (fun q => (fun _ => 0) q + (fun _ => 0) q) s₀ s₂ :=
  .env step₁ (.own own₂ (.done _))

/-- **The caller's conclusion** (`GRun.callMut`): the discipline at the
end, the pending increment still attributed; a `Rely` step on the box,
whose increment is pending for `R`'s edge throughout; and the ref, the
one object the call updated, related by a lent run (`LentRun`), its value
changed. -/
example : Discipline Q hf s₂ ∧ 0 < s₂.g.L.count (.edgeInc 0x100 0x40) ∧
    Rely Q₀ hf V₀.heap V₂.heap ∧
    ∃ o o', V₀.heap 0x200 = some o ∧ V₂.heap 0x200 = some o' ∧ LentRun (hf 0x200) o o' ∧
      o ≠ o' := by
  obtain ⟨hd, -, -, -, hr, hin⟩ := run.callMut (Ψ := []) discipline₀ (fun _ h => .inl h)
    fun a hq hq₀ => by
      rcases hq with rfl | rfl
      · exact absurd rfl hq₀
      · decide
  obtain ⟨o, o', ho, ho', hrun⟩ := hin 0x200 (.inr rfl) (by decide)
  cases ho; cases ho'
  exact ⟨hd, by decide, hr, _, _, rfl, rfl, hrun, by simp [S]⟩

/-- The ref changed: no `Rely` step on all of `Q` holds, so `GRun.call`'s
frame, which the call's own steps on `Q` would give, does not. -/
theorem not_rely : ¬ Rely Q hf V₀.heap V₂.heap := fun h =>
  absurd (h 0x200 (.inr rfl)).1 (by simp [SameShape, V₂, V₁, V₀, l, LeanHeap.set, LeanHeap.ofList,
    List.lookup, S])

/-- The run is accounted (`GRun.accounting`), its own step from a state
of the global invariant. -/
example : ∃ tr d, ARun (OwnStepM A [] Q₀ Q hf) (OtherStep A [] Q hf) tr
    (fun q => (fun _ => 0) q + (fun _ => 0) q) (fun q => (fun _ => 0) q + (fun _ => 0) q) d s₀ s₂ :=
  GRun.accounting (.env step₁ (.own ⟨own₂, (step₁.discipline (Ψ := []) discipline₀).2.2⟩ (.done _)))

/-! ## The copier's record: what it admits and what it rejects -/

/-- The entry's bytes lay out the view. -/
theorem wf₀ : V₀.WF A (readerOf l) := by
  have hok : HeapListOK A l := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

/-- Another thread's `mi_malloc` of a fresh block, the copier paused. -/
def sA : RunState :=
  ⟨{ g₀ with V := { V₀ with pending := [(0x600, 16)] }, raw := [(0x600, 16)] }, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

/-- **The allocation is another thread's step** (`AllocStep.otherStep`), the
copier's record in flight: the wrapper derives the writer's frame from the
discipline's record (`PendingEdgesWF`) and its byte premise
(`AllocStep.not_byteChanged`, from the laid-out view: the block is apart from
`R`). -/
theorem alloc_admitted : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀ sA := by
  have hal : AllocStep A (fun _ => 0) (fun _ => 0) s₀.g sA.g :=
    .alloc (p := 0x600) (n := 16) (by decide) (by decide)
      ⟨fun a o h => (by decide : ∀ p ∈ l, 0x600 + 16 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x600) _
          (mem_of_lookup h),
        fun b hb => by simp [s₀, g₀, V₀] at hb,
        fun b hb => (by decide : ∀ b ∈ V₀.blocks, 0x600 + 16 ≤ b.1 ∨ b.1 + b.2 ≤ 0x600) b hb⟩
      rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
  refine hal.otherStep inv₀ (hal.not_byteChanged (wf₀.laid.laidOff (X := fun _ => False)))
    (fun q => ?_) (fun q => ?_) rfl rfl rfl
    (fun b hb => by rcases hb with h | h <;> exact h.elim) rfl
    (fun _ h => absurd h (GState.not_reserved_nil rfl _))
    (fun _ h => absurd h (GState.not_reserved_nil rfl _)) discipline₀.pendingEdge rfl
    (pendKept_of rfl st₀.shape.at500 rfl rfl rfl)
  · show 0 + 0 + hf q + s₀.g.markHeld q ≤ heldOf hl q
    rw [GState.markHeld_nil rfl]; have := hf_le q; omega
  · show 0 + 0 + hf q + s₀.g.markHeld q + s₀.g.pendHeld q + s₀.g.L.count (.incPending q) ≤ heldOf hl q
    rw [GState.markHeld_nil rfl, pendHeld st₀, noInc st₀]; have := hfW_le q; omega

/-- The copier's record is in the state after the step too. -/
theorem W_mem {s : RunState} (hs : s.g.pend = P) : W ∈ s.g.writers := by
  rw [GState.writers, hs]; exact List.mem_singleton_self _

/-- A step storing `R` into the third thread's box: an edge to the copier's
fresh array, `stale` (its count, its holders and its heap entry unchanged), so
the state after it is count-consistent (`sS_count`). -/
def lS : List (Nat × Obj) :=
  [(0x40, RelySteps.box (-2)), (0x100, R), (0x200, S 1), (0x300, (⟨1, 8, 0, 0⟩, .ctor [0x100] [])),
    (0x500, SA)]

def sS : RunState :=
  ⟨{ g₀ with V := { V₀ with heap := .ofList lS }, L := L₀ ++ [.stale 0x300 0x100] }, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

/-- The state after the store is count-consistent: the new edge is `stale`. -/
theorem sS_count : GlobalCount sS.g.V.heap sS.g.held sS.g.L sS.g.D :=
  globalCount_of_check (l := lS) (hl := hl) (by decide)

/-- **Storing the destination into another object is no other thread's step**:
`R` is the copier's fresh object, private to it until `finish`, so no object
gains a slot to it (`OtherStep.stores`: it is no other thread's to reach,
`Discipline.dst_not_otherAccessible`, and with the operations in flight
unchanged no operation's step acts), even one whose count the ledger balances. -/
theorem store_dst_rejected {c p : Nat → Nat} : ¬ OtherStep A [] Q hf c p s₀ sS := fun h => by
  rcases h.stores 0x300 _ 0x100 rfl (by decide) with h0 | ha | ⟨-, op, -, hne, -⟩
  · exact absurd h0 (by decide)
  · exact discipline₀.dst_not_otherAccessible (W_mem rfl) ha
  · exact hne rfl

/-- **An operation's step touches only what it reaches** (`OtherStep.access`,
its disjunct tied to the acting record, `GState.OpReach`): from `s₀`, no step
changes the caller's ref `S` at `0x200`, the copier's own (`PendStep`, its
record `W` the one in flight) included. `S` is reached from none of the
copier's roots (its parked array and source, the source its lender's node),
nor through any reference the other threads use: the caller holds its one
reference. -/
theorem op_touch_rejected {c p : Nat → Nat} {s' : RunState} (h : OtherStep A [] Q hf c p s₀ s')
    (hne : s'.g.V.heap 0x200 ≠ s₀.g.V.heap 0x200) : False := by
  rcases h.access 0x200 (.inl (.inl hne)) with h0 | ho | ⟨-, hd⟩ | ⟨-, hr⟩ | ⟨-, hp⟩ |
      ⟨-, op, hop, -, hx⟩
  · rcases st₀.shape.at200 with h' | h' <;> rw [h'] at h0 <;> cases h0
  · exact accessible_not st₀ ho.accessible rfl
  · exact not_delAccess st₀ hd
  · exact GState.not_reserved_nil rfl _ hr
  · exact accessible_not st₀ (hp.trans_roots fun r hr => .root (.inl (by
      have := discipline₀.markHeld_le r; omega))) rfl
  · -- the acting record is the copier's: what it reaches the threads reach, not `S`
    exact accessible_not st₀ (discipline₀.opAccessible hop hx) rfl

/-! ### Two writers: one's step touches the other's destination

A second writer `W2` in flight, filling its fresh array at `0x600`
(its one reference parked): a step changing `0x600` that leaves `W2`'s
record as it is (the step is `W`'s, if any operation's) is rejected, the
access rule's disjunct being tied to the acting record: `0x600` is `W2`'s
to reach, not `W`'s. -/

/-- `W2`'s fresh array. -/
def D2 : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [])

def W2 : EdgeWriter := ⟨0x600, .fill 1, 1, 0, []⟩

def l2 : List (Nat × Obj) := l ++ [(0x600, D2)]

def s2 : RunState :=
  ⟨⟨{ V₀ with heap := .ofList l2 }, readerOf l, heldOf (hl ++ [(0x600, 1)]), L₀, [], [], [], [], [],
    [.writer W, .writer W2]⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- No object holds a slot to `0x600`. -/
theorem s2_unref {y : Nat} {o : Obj} (h : s2.g.V.heap y = some o) : o.2.refs.count 0x600 = 0 :=
  (by decide : ∀ p ∈ l2, p.2.2.refs.count 0x600 = 0) _ (mem_of_lookup h)

/-- So owning edges reach `0x600` only from it. -/
theorem s2_reach {roots : Nat → Prop} (hr : ∀ r, roots r → r ≠ 0x600) {x : Nat}
    (h : OwnedReach s2.g.V.heap s2.g.L (fun _ => True) roots x) : x ≠ 0x600 := by
  induction h with
  | root h => exact hr _ h
  | @edge y z o _ ho hlt _ _ => rintro rfl; rw [s2_unref ho] at hlt; omega

/-- **One operation's step leaves another's objects alone**: a step from
`s2` changing `W2`'s destination is rejected unless it changes `W2`'s
record, even one changing `W`'s (`OtherStep.access`'s disjunct is the acting
record's reach, `GState.OpReach`, and `W`'s roots reach no slot to `0x600`). -/
theorem other_op_rejected {c p : Nat → Nat} {s' : RunState} (h : OtherStep A [] Q hf c p s2 s')
    (hne : s'.g.V.heap 0x600 ≠ s2.g.V.heap 0x600)
    (hW2 : s'.g.pend.count (.writer W2) = s2.g.pend.count (.writer W2)) : False := by
  have h600 : s2.g.V.heap 0x600 = some D2 := rfl
  rcases h.access 0x600 (.inl (.inl hne)) with h0 | ho | ⟨-, hd⟩ | ⟨-, hr⟩ | ⟨-, hp⟩ |
      ⟨-, op, hop, hc, hx⟩
  · rw [h600] at h0; cases h0
  · refine s2_reach (fun r hr => ?_) ho rfl
    rintro rfl
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · revert hr; decide
    · rw [h600] at ho; cases ho; exact absurd h0 (by decide)
  · exact s2_reach (fun r hr => by intro; cases hr) hd rfl
  · exact GState.not_reserved_nil rfl _ hr
  · exact s2_reach (fun r hr => absurd hr (by rw [GState.markHeld_nil rfl]; exact Nat.lt_irrefl 0))
      hp rfl
  · simp only [s2, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · refine s2_reach (fun r hr => ?_) hx rfl
      rintro rfl; revert hr; unfold PendingOp.Root; decide
    · exact hc hW2

/-! The ledger's entries are the copier's record's keys: an entry for an edge
no writer's record names, for a word the named slot does not hold, or a slot's
entry missing, is no state of the discipline. -/

/-- An entry for `SA`'s edge to the box, `SA` no writer's destination. -/
example : ¬ PendingEdgesWF hf ⟨{ g₀ with L := [.edgeInc 0x500 0x40] }, fun _ => 0, fun _ => False,
    fun _ => False, none⟩ := fun h => absurd (h.ledger 0x500 0x40) (by decide)

/-- An entry for `R`'s edge to `E`, not the word `R`'s outstanding slot holds. -/
example : ¬ PendingEdgesWF hf ⟨{ g₀ with L := [.edgeInc 0x100 0x300] }, fun _ => 0, fun _ => False,
    fun _ => False, none⟩ := fun h => absurd (h.ledger 0x100 0x300) (by decide)

/-- The entry with the record owing no slot (`out = []`). -/
example : ¬ PendingEdgesWF hf ⟨{ g₀ with pend := [.writer { W with out := [] }] }, fun _ => 0,
    fun _ => False, fun _ => False, none⟩ := fun h => absurd (h.ledger 0x100 0x40) (by decide)

/-- Two slots holding the same pointer are two keys: a copy of a two-slot
source, both slots the box, owes two entries, -/
def g₂₂ : GState :=
  { g₀ with V := { V₀ with heap := V₀.heap.set 0x100 (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [0x40, 0x40]) },
            pend := [.writer ⟨0x100, .copy 0x500, 2, 2, [0, 1]⟩] }

example : g₂₂.writerEntries = [.edgeInc 0x100 0x40, .edgeInc 0x100 0x40] := by decide

/-- so one entry for both is no state of the discipline. -/
example : ¬ PendingEdgesWF hf ⟨g₂₂, fun _ => 0, fun _ => False, fun _ => False, none⟩ := fun h =>
  absurd (h.ledger 0x100 0x40) (by decide)

/-! ## The copier's own steps: its increment, then its finish (`PendStep`) -/

/-! ## The copier's store of its slot

Before it, `R` holds no slot (`R₀`, its slot's bytes unwritten) and the
copier's record no outstanding one (`W₀`); the store writes the source's
slot word, the box, into `R`'s first slot and owes its increment, whose
lender is the source's own slot to the box (`PendStep.store`'s lender
premise). -/

/-- The fresh array with no slot stored. -/
def R₀ : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [])

/-- The record before the store. -/
def W₀ : EdgeWriter := ⟨0x100, .copy 0x500, 1, 0, []⟩

def VS₀ : AllocView := { V₀ with heap := V₀.heap.set 0x100 R₀ }

def VS₁ : AllocView := { VS₀ with heap := VS₀.heap.set 0x100 (R₀.1, .array 1 [0x40]) }

/-- The bytes before the store: `readerOf l` but the slot's eight bytes. -/
def rdS : ByteReader := fun x => if 0x118 ≤ x ∧ x < 0x120 then none else readerOf l x

def gS₀ : GState := ⟨VS₀, rdS, heldOf hl, [], [], [], [], [], [], [.writer W₀]⟩

def gS₁ : GState := ⟨VS₁, readerOf l, heldOf hl, L₀, [], [], [], [], [], [.writer (W₀.stored 0x40)]⟩

/-- The store is the copy's `W` after it. -/
example : W₀.stored 0x40 = W := by decide

/-- **The copier's store is its step** (`PendStep.store`): the source's
slot word written into `R`'s first slot, its `edgeInc` entry added, lent
by the source's slot to the box (an owning edge: no `stale` entry or
attributed increment from `SA`). -/
theorem store_step : PendStep A (fun q => if W₀.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0)
    gS₀ gS₁ :=
  .store (w := W₀) (h := R₀.1) (cap := 1) (xs := []) (a := 0x40) (List.mem_singleton_self _)
    (by decide) rfl rfl (fun _ e => by cases e; exact ⟨rfl, _, _, _, rfl, rfl⟩)
    (fun _ e => by cases e) (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun h => absurd h (by decide)) rfl
    (funext fun q => by simp [gS₀, gS₁, EdgeWriter.movesIn, W₀]) (by decide) rfl rfl rfl rfl rfl
    (by decide)
    (fun x hx => by
      simp only [W₀, Layout.arrayDataOff] at hx
      show readerOf l x = rdS x
      unfold rdS
      rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)])
    (by decide) List.not_mem_nil rfl (by decide)
    (fun _ => ⟨0x500, .inr rfl, SA, rfl, by decide⟩)

/-- With the source's slot to the box `stale` (its edge not owning), the
store's lender premise fails: neither the empty destination nor the source
owns an edge to the box, so the store is no `PendStep.store`, though every
other premise is as in `store_step`. -/
example : ¬ ∃ y, (y = W₀.dst ∨ W₀.op = .copy y) ∧
    ({ gS₀ with L := [.stale 0x500 0x40] } : GState).OwnsEdge y 0x40 := by
  rintro ⟨y, hy | hy, o, ho, hlt⟩
  · subst hy; cases ho; exact absurd hlt (by decide)
  · cases hy; cases ho; exact absurd hlt (by decide)

/-- After the copier's `lean_inc(*it)` of the box: its count `-3`. -/
def VR : AllocView := { V₀ with heap := V₀.heap.setRc 0x40 (incRefN (RelySteps.box (-2)).1.rc 1) }

def rdR : ByteReader := RelySteps.setRcBytes (readerOf l) (incRefN (RelySteps.box (-2)).1.rc 1)

/-- The record with its slot resolved. -/
def WR : EdgeWriter := { W with out := [] }

def gR : GState :=
  ⟨VR, rdR, heldOf hl, [] ++ List.replicate (incSkipped (RelySteps.box (-2)).1.rc 1) (.skippedInc 0x40),
    [], [], [], [], [], [.writer WR]⟩

/-- After the copier's finish: its record gone. -/
def gF : GState := { gR with pend := [] }

/-- The box's count word, readable and apart. -/
theorem countWord₀ : CountWordAt A V₀ (readerOf l) 0x40 :=
  ArrayGlobal.countWordAt_ofList rfl (by decide) (by unfold RcRange; decide)
    (enc₀.1 (0x40, RelySteps.box (-2)) (by simp [l])).rcBytes (by decide) (by decide) (by decide)
    (by decide)

/-- **The copier's increment of its outstanding slot is its step**
(`PendStep.resolve`): `lean_inc(*it)` of the box, its `edgeInc` entry gone. -/
theorem resolve_step : PendStep A (fun _ => 0) (fun _ => 0) g₀ gR :=
  .resolve (w := W) (a := 0x40) (o := RelySteps.box (-2)) (L₀ := []) (t := 0) (List.mem_singleton_self _)
    (List.cons_ne_nil _ _) (fun k hk => by simp only [W, List.mem_singleton] at hk; subst hk; rfl)
    (fun _ h => by cases h) List.not_mem_nil rfl (by unfold RcRange; decide) countWord₀
    (fun _ _ _ => ArrayGlobal.countApart_ofList (by decide) (by decide) (by decide)) (by decide)
    ⟨RelySteps.box (-2), rfl, rfl, RelySteps.setRcBytes_writes _ _, RelySteps.setRcBytes_at _ _⟩
    (List.Perm.refl _) .refl rfl rfl rfl rfl rfl rfl

/-- **Its finish**, every slot stored and resolved and `R` encoded
(`PendStep.finish`): the record goes. -/
theorem finish_step : PendStep A (fun _ => 0) (fun _ => 0) gR gF :=
  .finish (w := WR) (o := R) (List.mem_singleton_self _) rfl rfl rfl
    (ObjAt.frame (Agree.of_writesOnly (RelySteps.setRcBytes_writes _ _) (.inl (by decide)))
      (enc₀.1 (0x100, R) (by simp [l])))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- The operations in flight stay well formed along both. -/
example : gF.PendingWF :=
  finish_step.pendWF (resolve_step.pendWF discipline₀.pendWF fun _ _ _ h => nomatch h)
    fun _ _ _ h => nomatch h

def sR : RunState := ⟨gR, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **The writer's records stay attributed through its own step**
(`PendStep.pendingEdges`, from the discipline at `s₀`): before the resolve,
`R`'s slot is outstanding with its `edgeInc` entry; after it, the record owes
nothing and the ledger has no `edgeInc` entry, still the writers' keys. -/
theorem pendingEdges_R : PendingEdgesWF hf sR :=
  resolve_step.pendingEdges (s := s₀) (s' := sR) discipline₀.pendingEdge rfl
    (fun q => by
      have h := hfW_le q
      have e : WR.parked q = W.parked q := rfl
      show 0 + hf q + (WR.parked q + 0) ≤ heldOf hl q
      omega)
    (fun q => by rw [pendHeld st₀]; have := hfW_le q; show W.parked q ≤ heldOf hl q; omega)
    (fun op hop y hy o ho => by
      rw [show s₀.g.pend = P from rfl, P, List.mem_singleton] at hop; subst hop
      simp only [PendingOp.keptAt, PendingOp.nodes, EdgeWriter.nodes, W, List.mem_singleton] at hy; subst hy
      rw [st₀.shape.at500] at ho; cases ho
      exact ⟨⟨SA, rfl, rfl, id, fun _ => id⟩, List.not_mem_nil, fun z => by
        simp only [sR, gR, s₀, g₀, L₀, List.nil_append]
        rw [List.count_replicate]; simp⟩)
    inv₀.1

example : s₀.g.L.count (.edgeInc 0x100 0x40) = 1 ∧ s₀.g.writerEntries = [.edgeInc 0x100 0x40] ∧
    sR.g.L.count (.edgeInc 0x100 0x40) = 0 ∧ sR.g.writerEntries = [] := by decide


/-! ## A start over a stale slot naming the destination's reused address

`lean_alloc` may hand out an address some object still names in a slot
whose ownership went elsewhere (a `stale` entry: `lean_array_uswap`'s middle
state, or a child dropped before its slot is cleared), the object at that
address since freed. A writer's start at that address is admitted: its
destination is unreferenced but for such slots, which own nothing
(`EdgeWriter.WF.unref`: each object's slots to it are its `stale` entries for
them), and its record is well formed. -/

/-- The fresh array at the reused address, its one reference the thread's. -/
def DT : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [])

/-- A box whose slot still names `0x100`, the slot's ownership given up. -/
def BT : Obj := (⟨1, 8, 0, 0⟩, .ctor [0x100] [])

def lT : List (Nat × Obj) := [(0x100, DT), (0x300, BT)]

def hlT : List (Nat × Nat) := [(0x100, 1), (0x300, 1)]

def LT : List InFlight := [.stale 0x300 0x100]

/-- The writer filling `DT` with the scalar `lean_box(0)`, at size 0. -/
def WT : EdgeWriter := ⟨0x100, .fill 1, 0, 0, []⟩

def gT : GState :=
  ⟨⟨.ofList lT, [], [(0x100, 32), (0x300, 16)]⟩, readerOf lT, heldOf hlT, LT, [], [], [], [], [], []⟩

def gT' : GState := { gT with pend := [.writer WT] }

/-- The state before the start is count-consistent: `BT`'s slot is `stale`. -/
theorem gT_count : GlobalCount gT.V.heap gT.held gT.L gT.D :=
  globalCount_of_check (l := lT) (hl := hlT) (by decide)

/-- **The start is admitted** with `BT`'s stale slot naming `0x100`. -/
theorem start_stale_admitted : PendStep A (fun _ => 0) (fun _ => 0) gT gT' :=
  .start (w := WT) (h := DT.1) (cap := 1) rfl rfl rfl
    ⟨gT.rd, fun _ _ => rfl, by decide⟩ rfl (by decide) (by decide)
    (fun h => GState.not_reserved_nil rfl _ h) (by decide) (fun z => by simp [gT, LT, WT]) (by decide)
    (by decide) (fun _ h => nomatch h)
    (fun v hv h => by cases hv; exact absurd h (by decide))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (by decide)

/-- **Its record is well formed after it**, the stale slot owning nothing. -/
theorem start_stale_wf : WT.WF gT' :=
  ⟨⟨DT.1, 1, [], rfl, rfl, by decide, by decide⟩, by decide,
    fun h => GState.not_reserved_nil rfl _ h, fun z => (by simp [gT', gT, LT, WT]), List.nodup_nil,
    nofun, by decide, fun o ho => (by
      have e : gT'.V.heap 0x100 = some DT := rfl
      rw [show WT.dst = 0x100 from rfl, e] at ho; cases ho; rfl),
    by decide, fun _ h => (nomatch h), fun _ _ k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk List.not_mem_nil⟩

/-- So no object has an owning edge to it: `BT`'s one slot to it is its
`stale` entry. -/
example : ∀ y o, gT'.V.heap y = some o → o.2.refs.count WT.dst = gT'.L.count (.stale y WT.dst) :=
  start_stale_wf.unref gT_count

end LeanObjectModelTests.PendingEdge
