/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps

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
  (`EnvStep.update`, an `OtherStep`), then the call sets `S` to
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

def g₀ : GState := ⟨V₀, readerOf l, heldOf hl, L₀, [], [], [], [], [], []⟩

def s₀ : RunState := ⟨g₀, fun _ => 0, fun _ => False, fun _ => False⟩

def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x300 (E 9) }

def s₁ : RunState := ⟨{ g₀ with V := V₁, rd := readerOf l₁ }, fun _ => 0, fun _ => False, fun _ => False⟩

def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x200 (S 3) }

def s₂ : RunState := ⟨{ g₀ with V := V₂, rd := readerOf l₂ }, fun _ => 0, fun _ => False, fun _ => False⟩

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
  pend : s.g.pend = []

theorem st₀ : St s₀ := ⟨shape₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem st₁ : St s₁ := ⟨shape₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem st₂ : St s₂ := ⟨shape₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No increment is pending in the run: the ledger is the edge's. -/
theorem noInc {s : RunState} (hs : St s) (q : Nat) : s.g.L.count (.incPending q) = 0 := by
  rw [hs.L]; simp [L₀]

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

/-- The discipline, in every state of the run. -/
theorem discipline {s : RunState} (hs : St s) (hinv : s.g.Inv) : Discipline Q hf s where
  inv := hinv
  markHeld_le := RunState.markHeld_le_of_nil hs.marks fun q => by
    rw [hs.mine, hs.held]; have := hf_le q; simp only; omega
  committed := RunState.committed_of_nil hs.marks (fun q => by
    rw [hs.mine, hs.held]; have := hf_le q; simp only; omega) hs.pend (noInc hs)
  pendWF := GState.PendingWF.nil hs.pend (noInc hs)
  pendPublic := GState.pendPublic_nil hs.pend
  present a ha := by
    rcases ha with rfl | rfl
    · rw [hs.shape.at40]; rfl
    · rcases hs.shape.at200 with h | h <;> rw [h] <;> rfl
  notDeleting _ _ h := by rw [hs.D] at h; cases h
  skipped _ _ _ _ h := absurd h (by rw [hs.L]; simp [L₀])
  undercount _ _ _ _ _ h := by rw [hs.L] at h; simp [L₀] at h
  retained a o ha ho hrc := by
    rcases ha with rfl | rfl
    · exact .root (by decide)
    · rcases hs.shape.at200 with h | h <;> rw [h] at ho <;> cases ho <;> simp [S] at hrc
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
  pendingEdge r a h := by
    rw [hs.L] at h ⊢
    have h' := List.count_pos_iff.mp h
    simp only [L₀, List.mem_singleton, InFlight.edgeInc.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨by rw [hs.D]; exact List.not_mem_nil, GState.not_reserved_nil hs.marks _,
      not_visible_R hs, R, hs.shape.at100, by decide⟩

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

/-- **The bridge admits the attributed increment** (`hedge` discharged by
the box's balance). -/
example : CallReads (· = 0x40) (fun q => s₀.g.held q - s₀.mine q) s₀.g.L s₀.g.D
    (CallState.entry [] s₀.g.V s₀.g.rd) :=
  discipline₀.callReads (G := (· = 0x40)) (xs := []) (funext fun q => by simp [s₀, argRefs])
    (fun g hg => .inl (by subst hg; decide))
    (fun _ _ _ _ _ => ⟨by simp [s₀, g₀, L₀], resetDown_eq_zero fun _ h => by simp [s₀, g₀, L₀] at h⟩)
    (fun _ _ h _ _ _ => by simp [s₀, g₀, L₀] at h)
    (fun r c o h _ _ _ => by
      simp only [s₀, g₀, L₀, List.mem_singleton, InFlight.edgeInc.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .root (by simp [s₀, g₀]) (by decide))

/-- The same state with the increment left unattributed. -/
def sU : RunState := ⟨{ g₀ with L := [.incPending 0x40] }, fun _ => 0, fun _ => False, fun _ => False⟩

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

theorem edgeInc_src {s : RunState} (hs : St s) {r a : Nat} (h : 0 < s.g.L.count (.edgeInc r a)) :
    r = 0x100 ∧ a = 0x40 := by
  rw [hs.L] at h
  have h' := List.count_pos_iff.mp h
  simpa only [L₀, List.mem_singleton, InFlight.edgeInc.injEq] using h'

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
  keepQ _ hu := absurd hu (Nat.lt_irrefl 0)
  consumed_le _ := Nat.zero_le _
  recv := by decide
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
  refine ⟨.update upd₁, RunState.notCall_of_nil rfl rfl fun q => ?_,
    RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho _ hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun r a h => ?_, rfl, rfl,
    GState.PendKept.of_nil rfl⟩
  · show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  · show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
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
  · obtain ⟨rfl, rfl⟩ := edgeInc_src st₀ h
    exact ⟨off₁ (by decide), List.not_mem_nil, GState.not_reserved_nil rfl _, fun _ => rfl⟩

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
    (fun _ _ _ _ _ => ⟨by simp [s₁, g₀, L₀], resetDown_eq_zero fun _ h => by simp [s₁, g₀, L₀] at h⟩)
    (fun _ _ h _ _ _ => by simp [s₁, g₀, L₀] at h)
    (fun r c o h _ _ _ => by
      simp only [s₁, g₀, L₀, List.mem_singleton, InFlight.edgeInc.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .root (by simp [s₁, g₀]) (by decide))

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
  keepQ _ hu := absurd hu (Nat.lt_irrefl 0)
  consumed_le _ := Nat.zero_le _
  recv := by decide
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
  .update upd₂ (.inr ⟨16, [1], .inl rfl, by decide⟩)
    ⟨fun h => accessible_not st₁ h rfl, not_delAccess st₁⟩ (fun _ => Nat.zero_le _) rfl rfl rfl
    (GState.callIdle_nil rfl)

theorem run {Ψ : RetPolicy} : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) (fun q => (fun _ => 0) q + (fun _ => 0) q)
    (fun q => (fun _ => 0) q + (fun _ => 0) q) s₀ s₂ :=
  .env step₁ (.own own₂ (.done _))

/-- **The caller's conclusion** (`GRun.callMut`): the discipline at the
end, the pending increment still attributed; a `Rely` step on the box,
whose increment is pending for `R`'s edge throughout; and the ref, the
one object the call updated, related by an in-place run, its value
changed. -/
example : Discipline Q hf s₂ ∧ 0 < s₂.g.L.count (.edgeInc 0x100 0x40) ∧
    Rely Q₀ hf V₀.heap V₂.heap ∧
    ∃ o o', V₀.heap 0x200 = some o ∧ V₂.heap 0x200 = some o' ∧ InPlaceRun (hf 0x200) o o' ∧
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

end LeanObjectModelTests.PendingEdge
