/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.GetWindow

/-!
# The call's own window, lent along a chain (`Lender.call`)

The call holds the private constructor `b` (`0x200`, count 1), whose one
field is the multi-threaded ref `x` (`0x100`), whose slot holds the
multi-threaded box `0x40`. The call's own `lean_st_ref_get` on `x`, its
receiver borrowed from `b` (`p.1.get` of an owned `p`), opens a window
lent by the call's loan along the chain `[b]` (`Lender.call [b]`).

- Before the get, the discipline holds (`disc₀`). The call's opening is an
  own get step (`openX`), so `DisciplineS.ownGetOpen` gives the split
  discipline with the window open (`discW`), and with it `DisciplineB`
  (`discBW`): the state `σW`, with its call-lent record, is in the
  discipline.
- `σW` falsifies the statements, as merged before `Lender.call`, that a
  record's reach is the records' reach (`pendReach_needs_hnc`), is
  accessible (`opAccessible_needs_hnc`, `lender_accessible_needs_hnc`,
  `accessibleX_needs_hnc`, `of_roots_needs_hnc`), and that
  `DisciplineB` with the owned and thread-local facts is `DisciplineP`
  (`ofB_needs_hnc`): each now takes the record not call-lent (`hnc`).
  So do the step lemmas: from `σ₀` to `σW` every premise of
  `DisciplineP.step`, `DisciplineP.stepHf` and `Discipline.step` but
  `hnc` holds and their conclusion fails (`stepP_needs_hnc`,
  `stepHf_needs_hnc`, `step_needs_hnc`).
- From `σW`, the call's store of a scalar into `b`'s field is its own
  in-place update (`stepU`, with its facts `factsU`). It leaves `b` owning
  no edge to `x`, so the window's record is not well formed
  (`not_pendingWF_U`). This falsifies the merged statements that an own
  step keeps the records well formed (`pendWFB_needs_hnc`), keeps their
  lenders' objects (`pendKeptB_needs_hnc`) and keeps `DisciplineB`
  (`discipline_mutX_needs_hnc`).
- With the call's own marking of `b` in progress (`σM`, a state of
  `DisciplineB`: `discBM`), the chain's head is reserved, which falsifies
  the merged statement that what a record reaches is neither marked nor
  reserved (`opPublic_needs_hnc`).
- With the window closed, a state of `DisciplineP` naming a window with
  no record is no state of `DisciplineS` (`iff_nil_needs_hw`): the
  premise `DisciplineS.iff_nil` now takes.
- The window's one record is the call's: at `σW` it is lent by the
  call's loan, which `b` funds (`discW_callWin`); a state of
  `DisciplineP` whose token names a ref with one get record, another
  thread's, lent by its parked reference, is no state of `DisciplineS`
  (`parked_not_discS`).
- At the open window, the record keeps the chain's head (`head_keptAt`).
  So the merged statement that an object no operation in flight parks
  and no edge owns is kept by none is false at it (`b`, live, parked by
  nothing, owned by no edge: `notKept_of_alone_needs_hmh`), the premise
  `DisciplineS.notKept_of_alone` now takes (the window closed, or the
  object held by neither the call nor its caller) failing there
  (`not_hmh_b`).
- With the call holding `b` twice (`σW₂`, `discW₂`), dropping one of its
  references exhausts no node of the window's chain (`drop_keeps_chain`:
  `DisciplineS.callChain_not_exhausts` with its premises discharged).
- A temporary's run whose one step is the call's get (`runX`, `seqX`,
  the get `getX`) keeps the discipline at the open window
  (`TempRunS.invAny`), its last own step the get (`TempRunS.ownWin`).
-/

namespace LeanObjectModelTests.CallLoanWitness

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps

private abbrev A : AddrProfile := .aarch64_va48

/-- `x`, the ref, reached by `b`'s field alone (count `-1`). -/
def xHdr : ObjHdr := ⟨-1, 16, 0, Layout.tagRef⟩

/-- `x` holding the box. -/
def xb : Obj := (xHdr, .sealed .ref 16 [0x40])

/-- `x` with its slot taken by the window. -/
def x0 : Obj := (xHdr, .sealed .ref 16 [0])

/-- `b`, the call's private constructor, its one field `x`. -/
def bo : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x100, xb), (0x200, bo)]

def lW : List (Nat × Obj) := [(0x40, box (-1)), (0x100, x0), (0x200, bo)]

def hf : Nat → Nat := fun _ => 0

def mine : Nat → Nat := heldOf [(0x200, 1)]

/-- Before the get: the call holds `b`. -/
def g₀ : GState :=
  ⟨⟨.ofList l, [], [(0x40, 16), (0x100, 16), (0x200, 16)]⟩, readerOf l, heldOf [(0x200, 1)], [],
    [], [], [], [], [], []⟩

/-- The window open: `x`'s slot null, the box's reference parked by the
window, the record lent by the call's loan along `[b]`. -/
def gW : GState :=
  { g₀ with
    V := { g₀.V with heap := g₀.V.heap.set 0x100 x0 }
    rd := readerOf lW
    held := heldOf [(0x40, 1), (0x200, 1)]
    pend := [.refGet 0x100 0x40 .open (.call [0x200])] }

def σ₀ : RunState := ⟨g₀, mine, fun _ => False, fun _ => False, none⟩

def σW : RunState := ⟨gW, mine, fun _ => False, fun _ => False, some 0x100⟩

/-- The window's record. -/
def op : PendingOp := .refGet 0x100 0x40 .open (.call [0x200])

theorem mine_eq (q : Nat) : mine q = if q = 0x200 then 1 else 0 := by
  by_cases e : q = 0x200
  · subst e; decide
  · simp [mine, heldOf, List.lookup, beq_false_of_ne e, e]

theorem held₀_eq (q : Nat) : g₀.held q = if q = 0x200 then 1 else 0 := by
  by_cases e : q = 0x200
  · subst e; decide
  · simp [g₀, heldOf, List.lookup, beq_false_of_ne e, e]

/-- **Before the get, a state of the discipline protecting nothing**: the
call holds `b`, and nothing is in flight. -/
theorem disc₀ : Discipline (fun _ => False) hf σ₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := [(0x200, 1)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine q + 0 ≤ g₀.held q
    rw [mine_eq, held₀_eq]; split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine q + 0 ≤ g₀.held q
    rw [mine_eq, held₀_eq]; split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σ₀, g₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ₀, g₀]) fun _ _ => by simp [σ₀, g₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The opening writes only `x`'s storage. -/
theorem writesX : WritesOnly g₀.rd gW.rd 0x100 (Obj.extent xb) := by
  intro y hy
  have hb : (box (-1)).encode.length = 16 := by decide
  have h1 : xb.encode.length = 16 := by decide
  have h2 : x0.encode.length = 16 := by decide
  have h3 : bo.encode.length = 16 := by decide
  have he : xb.extent = 16 := by decide
  rw [he] at hy
  have hn : ¬ (0x100 ≤ y ∧ y < 0x100 + 16) := by omega
  simp only [g₀, gW, readerOf, l, lW, List.find?_cons, hb, h1, h2, h3, hn, decide_false]

/-- **`b`'s field lends the call's window** (`Lender.WinOK`'s call case):
`b` owns its field's edge to `x`. -/
theorem winOK : Lender.WinOK g₀ 0x100 (.call [0x200]) :=
  .inr (.inr ⟨[0x200], rfl, .inr ⟨by simp, fun y hy => by simp at hy; subst hy; simp [g₀],
    fun k y x _ h => by cases k <;> simp at h, 0x200, rfl, bo, rfl, by decide⟩⟩)

/-- **The call's opening of `x`'s window**, a step of the split relation
(`PendStepX.getOpen`). -/
theorem openX :
    PendStepX A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) g₀ gW := by
  refine PendStepX.getOpen (x := 0x100) (w := 0x40) (h := xHdr) (size := 16) (l := .call [0x200])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨winOK, fun y hy => ?_, by decide, fun y hy => ?_⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesX (fun _ => by decide)
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
    rw [show g₀.V.heap 0x200 = some bo from rfl] at ho; cases ho; cases hb
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size w ho hb
    rw [show g₀.V.heap 0x200 = some bo from rfl] at ho; cases ho; cases hb
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [gW, g₀, heldOf, List.lookup, e, beq_false_of_ne e]

/-- **With the window open, the split discipline holds** (`DisciplineS.ownGetOpen`
from `disc₀`). -/
theorem discW : DisciplineS (fun _ => False) (fun _ => False) hf [] σW :=
  (DisciplineS.ownGetOpen (Q := fun _ => False) (s' := σW) ((DisciplineS.iff_nil rfl).mpr disc₀) openX
    rfl rfl rfl
    (show 0 < mine 0x200 + hf 0x200 by decide) rfl rfl rfl id (GState.callIdle_nil rfl)).1

/-- **`σW`, with its call-lent record, is a state of `DisciplineB`.** -/
theorem discBW : DisciplineB (fun _ => False) (fun _ => False) hf σW := discW.toB

theorem op_mem : op ∈ σW.g.pend := List.mem_singleton_self _

theorem op_reach : σW.g.OpReach op 0x200 := .root (.inr (.inr (by simp [op, PendingOp.nodes, Lender.nodes])))

/-- What owning edges reach from a root set reaching only the box is the
box: the box has no fields. -/
theorem reach_box {R : Nat → Prop} (hR : ∀ r, R r → r = 0x40) {y : Nat}
    (h : OwnedReach σW.g.V.heap σW.g.L (fun _ => True) R y) : y = 0x40 := by
  induction h with
  | root hr => exact hR _ hr
  | edge _ ho hlt _ ih =>
    subst ih
    rw [show σW.g.V.heap 0x40 = some (RelySteps.box (-1)) from rfl] at ho; cases ho
    simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt

theorem heldW_eq (q : Nat) : gW.held q = (if q = 0x40 then 1 else 0) + if q = 0x200 then 1 else 0 := by
  by_cases e₁ : q = 0x40
  · subst e₁; decide
  · by_cases e₂ : q = 0x200
    · subst e₂; decide
    · simp [gW, heldOf, List.lookup, beq_false_of_ne e₁, beq_false_of_ne e₂, e₁, e₂]

theorem heapW_rc {r : Nat} {o : Obj} (h : σW.g.V.heap r = some o) : o.1.rc ≠ 0 := by
  by_cases e₁ : r = 0x100
  · subst e₁; rw [show σW.g.V.heap 0x100 = some x0 from rfl] at h; cases h; decide
  · have h' : g₀.V.heap r = some o := by simpa [σW, gW, LeanHeap.set, e₁] using h
    have hm := mem_of_lookup (l := l) h'
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The other threads reach the box alone: the window parks it, and the
call holds all of `b`'s references. -/
theorem roots_box (r : Nat)
    (h : mine r + hf r < gW.held r ∨ (∃ o, gW.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ gW.D) :
    r = 0x40 := by
  rcases h with h | ⟨⟨o, ho, h0⟩, -⟩
  · rw [mine_eq, heldW_eq] at h; simp only [hf] at h
    by_cases e : r = 0x40
    · exact e
    · split at h <;> simp_all
  · exact absurd h0 (heapW_rc ho)

theorem not_accessible_b : ¬ Accessible hf σW 0x200 := fun h => by
  have := reach_box (fun r hr => roots_box r hr) h; cases this

set_option linter.unusedVariables false in
/-- **`GState.OpReach.pendReach` needs the record not call-lent**: the
call's loan is no root of the records' reach (`GState.PendRoot`), so what
its chain reaches is not the records' reach. -/
theorem pendReach_needs_hnc :
    ¬ ∀ {g : GState} {op : PendingOp}, op ∈ g.pend → ∀ {x : Nat}, g.OpReach op x → g.PendReach x :=
  fun h => by
    have hr := h op_mem op_reach
    have hR : ∀ r, σW.g.PendRoot r → r = 0x40 := fun r hr => by
      rcases hr with hr | hr | ⟨op', hop', hnc, -⟩
      · by_cases e : r = 0x40
        · exact e
        · simp [σW, gW, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e] at hr
      · simp [σW, gW, GState.pendAcq, PendingOp.acquires] at hr
      · simp only [σW, gW, List.mem_singleton] at hop'; subst hop'; cases hnc
    have := reach_box hR hr; cases this

set_option linter.unusedVariables false in
/-- **`DisciplineB.opAccessible` needs the record not call-lent**: what the
call's chain reaches is the call's, not the other threads'. -/
theorem opAccessible_needs_hnc :
    ¬ ∀ {s : RunState}, DisciplineB (fun _ => False) (fun _ => False) hf s → ∀ {op : PendingOp},
      op ∈ s.g.pend → ∀ {x : Nat}, s.g.OpReach op x → Accessible hf s x :=
  fun h => not_accessible_b (h discBW op_mem op_reach)

set_option linter.unusedVariables false in
/-- **`DisciplineB.lender_accessible` needs the record not call-lent.** -/
theorem lender_accessible_needs_hnc :
    ¬ ∀ {s : RunState}, DisciplineB (fun _ => False) (fun _ => False) hf s → ∀ {op : PendingOp},
      op ∈ s.g.pend → ∀ {y : Nat}, y ∈ op.nodes → Accessible hf s y :=
  fun h => not_accessible_b (h discBW op_mem (by simp [op, PendingOp.nodes, Lender.nodes]))

set_option linter.unusedVariables false in
/-- **`GState.OpReach.of_roots` needs the record not call-lent**: with
roots the record's parked and acquired references and the persistent
objects, the chain's head is reached by none. -/
theorem of_roots_needs_hnc :
    ¬ ∀ {g : GState} {op : PendingOp} {Rt : Nat → Prop}, g.PendingWF → op ∈ g.pend →
      (∀ r, 0 < op.parked r → Rt r) → (∀ r, 0 < op.acquires r → Rt r) →
      (∀ r o, g.V.heap r = some o → o.1.rc = 0 → r ∉ g.D → Rt r) → ∀ {x : Nat}, g.OpReach op x →
      OwnedReach g.V.heap g.L (fun _ => True) Rt x :=
  fun h => by
    have hr := h (Rt := (· = 0x40)) discBW.pendWF op_mem
      (fun r hr => by
        by_cases e : r = 0x40
        · exact e
        · simp [op, PendingOp.parked, Lender.parkedAt, e] at hr)
      (fun r hr => by simp [op, PendingOp.acquires] at hr)
      (fun r o ho h0 _ => absurd h0 (heapW_rc ho)) op_reach
    have := reach_box (fun r hr => hr) hr; cases this

set_option linter.unusedVariables false in
/-- **`GState.OpReach.accessibleX` needs the record not call-lent.** -/
theorem accessibleX_needs_hnc :
    ¬ ∀ {hf : Nat → Nat} {s : RunState} {W : List Nat} {op : PendingOp}, s.g.PendingWF →
      (∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
        s.g.held q) →
      op ∈ s.g.pend → (∀ w, op = .writer w → w.dst ∉ W) → ∀ {x : Nat}, s.g.OpReach op x →
      AccessibleX hf (s.g.callPark (· ∈ W)) s x :=
  fun h => by
    have hr := h (hf := hf) (W := []) discBW.pendWF discBW.committed op_mem (fun _ h => by cases h)
      op_reach
    have hX : ∀ q, σW.g.callPark (· ∈ []) q = 0 := fun _ => rfl
    have := reach_box (fun r hr => roots_box r (by
      rcases hr with hr | hr
      · rw [hX, Nat.add_zero] at hr; exact .inl hr
      · exact .inr hr)) hr
    cases this

set_option linter.unusedVariables false in
/-- **`PendingOp.OK.lender_or`'s call disjunct is needed along a chain that
is not empty**: `σW`'s call-lent record `op` is well formed
(`PendingWF.lender`), yet none of main's four disjuncts holds. Its nodes
are `[0x200]`, so the only `Lender.OK` lenders that could fit are a slot or
a persistent chain `[0x200]`; a slot parks the chain's head `b`, which the
window does not park (it parks its word `0x40`), and `b` is not at count 0.
It is no edge writer, its lender is not the persistent self-lender, and it
is no increment check. The empty chain: `GetWindow.lender_or_needs_call`. -/
theorem lender_or_needs_call_chain :
    op.OK σW.g ∧
      ¬ ((∃ (a : Nat) (l : Lender), l.OK σW.g a ∧ op.nodes = l.nodes ∧ ∀ q, l.parkedAt q ≤ op.parked q) ∨
        (∃ w, op = .writer w) ∨ (∃ x w b, op = .refGet x w b (.persistent [])) ∨
          ∃ t a, op = .staleCheck t a) := by
  refine ⟨discBW.pendWF.lender op op_mem, ?_⟩
  rintro (⟨a, l, hok, hnl, hpk⟩ | ⟨w, hw⟩ | ⟨x, w, b, hx⟩ | ⟨t, a, ht⟩)
  · cases l with
    | parked q => simp [op, PendingOp.nodes, Lender.nodes] at hnl
    | slot chain =>
      simp only [op, PendingOp.nodes, Lender.nodes] at hnl; subst hnl
      have := hpk 0x200
      simp [Lender.parkedAt, op, PendingOp.parked] at this
    | persistent chain =>
      simp only [op, PendingOp.nodes, Lender.nodes] at hnl; subst hnl
      obtain ⟨r, o, hr, ho, h0⟩ := hok.2
      simp only [List.head?_cons, Option.some.injEq] at hr; subst hr
      rw [show σW.g.V.heap 0x200 = some bo from rfl] at ho; cases ho
      exact absurd h0 (by decide)
    | call chain => simp [Lender.OK] at hok
  · simp [op] at hw
  · simp [op] at hx
  · simp [op] at ht

/-- **`DisciplineP.ofB` needs the records not call-lent**: `σW` meets
`DisciplineB` and the owned and thread-local facts, yet no state of
`DisciplineP` holds a call-lent record (`noCallLoan`). -/
theorem ofB_needs_hnc :
    ¬ ∀ {s : RunState}, DisciplineB (fun _ => False) (fun _ => False) hf s →
      (∀ a o, (fun _ => False) a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
        ¬ Accessible hf s a ∧ ¬ DelAccess s a) → s.ThreadLocal hf →
      DisciplineP (fun _ => False) (fun _ => False) hf s :=
  fun h => by
    have hp := h discBW (fun _ _ h => h.elim) (RunState.threadLocalS_nil.mp discW.threadLocal)
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

/-! ## `DisciplineP.step`, `DisciplineP.stepHf` and `Discipline.step` need the
records not call-lent

Each lemma's statement on main (the present one less `hnc`), at `Q = Q₀ =
Pw = ⊥`: from `σ₀` (a state of `Discipline`) to `σW`, every premise holds,
the post-state's from `discBW`'s fields and `discW`'s thread-local fact, the
pre/post relations vacuous at `Q = ⊥`; the conclusion's `DisciplineP` at `σW`
fails at `noCallLoan` (`op`, lent `.call`). -/

set_option linter.unusedVariables false in
/-- **`DisciplineP.step` needs `hnc`**: its statement without it fails from `σ₀` to `σW`. -/
theorem stepP_needs_hnc :
    ¬ ∀ {Q : Nat → Prop} {hf : Nat → Nat} {Pw : Nat → Prop} {Q₀ : Nat → Prop} {s s' : RunState}
      (hd : DisciplineP Q Pw hf s)
      (hQ₀ : ∀ a, Q₀ a → Q a)
      (hM : ∀ a, Q a → ¬ Q₀ a → (∃ o', s'.g.V.heap a = some o') ∧
      ∀ o o', s.g.V.heap a = some o → s'.g.V.heap a = some o' → ¬ o.1.rc < 0 → o'.1.rc < 0 →
      StableReach hf s'.g a)
      (hinv' : s'.g.Inv)
      (hQD : ∀ a, Q a → a ∉ s'.g.D)
      (hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
      s'.g.held q)
      (hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      (CountMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0)) ∨ (¬ Q₀ a ∧ LentMark (hf a) o o'))
      (hshape : ∀ a o o', Q₀ a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2))
      (hkeep : ∀ a o, Q₀ a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
      (hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a)
      (howned : ∀ a o, Q a → s'.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ Accessible hf s' a ∧ ¬ DelAccess s' a)
      (hsrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y)
      (hsh' : s'.g.DelShape)
      (htok : (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv)
      (hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧
      (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D)
      (hmkd : ∀ r ∈ s'.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res)
      (hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome)
      (hdisj : (s'.g.marks.flatMap Marking.res).Nodup)
      (hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q)
      (hpriv : ∀ x, s'.g.Reserved x → ¬ OtherAccessible hf s' x ∧ ¬ DelAccess s' x)
      (hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
      (hpend : PendingEdgesWF hf s')
      (hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D ∧ ¬ OtherAccessible hf s' x)
      (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q)
      (hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
      (hone : (s'.g.marks.filter (·.byCall)).length ≤ 1)
      (hpw : s'.g.PendingWF) (hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x)
      (hlw : s'.g.LedgerWF) (hwq : ∀ x w b l, .refGet x w b l ∈ s'.g.pend → Q x → Pw x)
      (hsc : s'.g.SharedClosed) (htl : s'.ThreadLocal hf),
      Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ DisciplineP Q Pw hf s' ∧
        ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc ∨
        (¬ Q₀ a ∧ LentMark (hf a) o o' ∧ ¬ CountMove o.1.rc o'.1.rc) :=
  fun h => by
    have hp := (h (Q := fun _ => False) (hf := hf) (Q₀ := fun _ => False) (Pw := fun _ => False)
      (s := σ₀) (s' := σW) (hd := disc₀) (hQ₀ := fun _ h => h) (hM := fun _ h => h.elim)
      (hinv' := discBW.inv) (hQD := fun _ h => h.elim) (hcom := discBW.committed)
      (hmv := fun _ _ _ h => h.elim) (hshape := fun _ _ _ h => h.elim)
      (hkeep := fun _ _ h => h.elim) (hret := fun _ _ h => h.elim)
      (howned := fun _ _ h => h.elim) (hsrc := discBW.staleSource) (hsh' := discBW.deletions)
      (htok := discBW.tokens) (hres := discBW.reserved) (hmkd := discBW.marked)
      (hlive := discBW.reservedLive) (hdisj := discBW.disjoint)
      (hmh := fun q => by have := discBW.committed q; omega)
      (hpriv := discBW.reservedPrivate) (hmsh := discBW.markedShared)
      (hpend := discBW.pendingEdge) (hmhid := discBW.markedHidden) (hcp := discBW.callParked)
      (hcmk := discBW.callMark) (hone := discBW.callOne) (hpw := discBW.pendWF)
      (hpp := discBW.pendPublic) (hlw := discBW.ledgerWF) (hwq := discBW.winNotQ)
      (hsc := discBW.sharedClosed) (htl := RunState.threadLocalS_nil.mp discW.threadLocal)).2.1
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

set_option linter.unusedVariables false in
/-- **`DisciplineP.stepHf` needs `hnc`**: its statement without it fails from `σ₀` to `σW`. -/
theorem stepHf_needs_hnc :
    ¬ ∀ {Q : Nat → Prop} {hf : Nat → Nat} {Pw Q₀ : Nat → Prop} {s s' : RunState}
      (hd : DisciplineP Q Pw hf s)
      (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hinv' : s'.g.Inv)
      (hQD : ∀ a, Q a → a ∉ s'.g.D)
      (hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q)
      (hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
      s'.g.held q)
      (hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      CountMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0))
      (hshape : ∀ a o o', Q₀ a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2))
      (hkeep : ∀ a o, Q₀ a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
      (hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a)
      (howned : ∀ a o, Q a → s'.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ Accessible hf s' a ∧ ¬ DelAccess s' a)
      (hsrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y)
      (hsh' : s'.g.DelShape)
      (htok : (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv)
      (hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧
      (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D)
      (hmkd : ∀ r ∈ s'.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res)
      (hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome)
      (hdisj : (s'.g.marks.flatMap Marking.res).Nodup)
      (hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q)
      (hpriv : ∀ x, s'.g.Reserved x → ¬ OtherAccessible hf s' x ∧ ¬ DelAccess s' x)
      (hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
      (hpend : PendingEdgesWF hf s')
      (hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D ∧ ¬ OtherAccessible hf s' x)
      (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q)
      (hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
      (hone : (s'.g.marks.filter (·.byCall)).length ≤ 1)
      (hpw : s'.g.PendingWF) (hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x)
      (hlw : s'.g.LedgerWF) (hwq : ∀ x w b l, .refGet x w b l ∈ s'.g.pend → Q x → Pw x)
      (hsc : s'.g.SharedClosed) (htl : s'.ThreadLocal hf),
      Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ DisciplineP Q Pw hf s' ∧
        ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc :=
  fun h => by
    have hp := (h (Q := fun _ => False) (hf := hf) (Q₀ := fun _ => False) (Pw := fun _ => False)
      (s := σ₀) (s' := σW) (hd := disc₀) (hQ₀ := fun _ h => h) (hM := fun _ h => h.elim)
      (hinv' := discBW.inv) (hQD := fun _ h => h.elim)
      (hge := fun q => by have := discBW.committed q; omega) (hcom := discBW.committed)
      (hmv := fun _ _ _ h => h.elim) (hshape := fun _ _ _ h => h.elim)
      (hkeep := fun _ _ h => h.elim) (hret := fun _ _ h => h.elim)
      (howned := fun _ _ h => h.elim) (hsrc := discBW.staleSource) (hsh' := discBW.deletions)
      (htok := discBW.tokens) (hres := discBW.reserved) (hmkd := discBW.marked)
      (hlive := discBW.reservedLive) (hdisj := discBW.disjoint)
      (hmh := fun q => by have := discBW.committed q; omega)
      (hpriv := discBW.reservedPrivate) (hmsh := discBW.markedShared)
      (hpend := discBW.pendingEdge) (hmhid := discBW.markedHidden) (hcp := discBW.callParked)
      (hcmk := discBW.callMark) (hone := discBW.callOne) (hpw := discBW.pendWF)
      (hpp := discBW.pendPublic) (hlw := discBW.ledgerWF) (hwq := discBW.winNotQ)
      (hsc := discBW.sharedClosed) (htl := RunState.threadLocalS_nil.mp discW.threadLocal)).2.1
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

set_option linter.unusedVariables false in
/-- **`Discipline.step` needs `hnc`**: its statement without it fails from `σ₀` to `σW`. -/
theorem step_needs_hnc :
    ¬ ∀ {Q : Nat → Prop} {hf : Nat → Nat} {Q₀ : Nat → Prop} {s s' : RunState}
      (hd : Discipline Q hf s)
      (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hinv' : s'.g.Inv)
      (hQD : ∀ a, Q a → a ∉ s'.g.D)
      (hge : ∀ q, s'.mine q + hf q ≤ s'.g.held q)
      (hcom : ∀ q,
      s'.mine q + hf q + s'.g.markHeld q + s'.g.pendHeld q + s'.g.L.count (.incPending q) ≤
      s'.g.held q)
      (hmv : ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      CountMove o.1.rc o'.1.rc ∧ (o.1.rc = 0 → o'.1.rc = 0))
      (hshape : ∀ a o o', Q₀ a → s.g.V.heap a = some o → s'.g.V.heap a = some o' →
      o' = ({ o.1 with rc := o'.1.rc }, o.2))
      (hkeep : ∀ a o, Q₀ a → s.g.V.heap a = some o → 0 ≤ o.1.rc → s'.g.V.heap a = s.g.V.heap a)
      (hret : ∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 →
      (∃ o', s'.g.V.heap a = some o') ∧ StableReach hf s'.g a)
      (howned : ∀ a o, Q a → s'.g.V.heap a = some o → isUnshared o.1.rc = true →
      ¬ Accessible hf s' a ∧ ¬ DelAccess s' a)
      (hsrc : ∀ y x, 0 < s'.g.L.count (.stale y x) → y ∈ s'.g.D ∨ ¬ Visible hf s' y)
      (hsh' : s'.g.DelShape)
      (htok : (∀ b, s'.mineTok b → ¬ s'.hfTok b) ∧
      ∀ b, s'.mineTok b ∨ s'.hfTok b → b ∈ s'.g.raw ++ s'.g.resv)
      (hres : ∀ x, s'.g.Reserved x → (¬ s'.g.CallReserved x → ¬ Visible hf s' x) ∧
      (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D)
      (hmkd : ∀ r ∈ s'.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res)
      (hlive : ∀ x, s'.g.Reserved x → (s'.g.V.heap x).isSome)
      (hdisj : (s'.g.marks.flatMap Marking.res).Nodup)
      (hmh : ∀ q, s'.mine q + hf q + s'.g.markHeld q ≤ s'.g.held q)
      (hpriv : ∀ x, s'.g.Reserved x → ¬ OtherAccessible hf s' x ∧ ¬ DelAccess s' x)
      (hmsh : ∀ x, s'.g.Marked x → ∃ o, s'.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
      (hpend : PendingEdgesWF hf s')
      (hmhid : ∀ x, s'.g.Marked x →
      (¬ s'.g.CallReserved x → ¬ CallAccessible hf s' x) ∧ (¬ s'.g.CallReserved x → ¬ Q x) ∧ x ∉ s'.g.D ∧ ¬ OtherAccessible hf s' x)
      (hcp : ∀ q, s'.g.callParked q ≤ s'.mine q + hf q)
      (hcmk : ∀ r ∈ s'.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res,
      OwnedReach s'.g.V.heap s'.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x)
      (hone : (s'.g.marks.filter (·.byCall)).length ≤ 1)
      (hpw : s'.g.PendingWF) (hpp : ∀ x, s'.g.PendReach x → ¬ s'.g.Marked x ∧ ¬ s'.g.Reserved x)
      (hlw : s'.g.LedgerWF) (hwq : ∀ x w b l, .refGet x w b l ∈ s'.g.pend → ¬ Q x)
      (hsc : s'.g.SharedClosed) (htl : s'.ThreadLocal hf),
      Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ Discipline Q hf s' ∧
        ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc :=
  fun h => by
    have hp := (h (Q := fun _ => False) (hf := hf) (Q₀ := fun _ => False)
      (s := σ₀) (s' := σW) (hd := disc₀) (hQ₀ := fun _ h => h) (hM := fun _ h => h.elim)
      (hinv' := discBW.inv) (hQD := fun _ h => h.elim)
      (hge := fun q => by have := discBW.committed q; omega) (hcom := discBW.committed)
      (hmv := fun _ _ _ h => h.elim) (hshape := fun _ _ _ h => h.elim)
      (hkeep := fun _ _ h => h.elim) (hret := fun _ _ h => h.elim)
      (howned := fun _ _ h => h.elim) (hsrc := discBW.staleSource) (hsh' := discBW.deletions)
      (htok := discBW.tokens) (hres := discBW.reserved) (hmkd := discBW.marked)
      (hlive := discBW.reservedLive) (hdisj := discBW.disjoint)
      (hmh := fun q => by have := discBW.committed q; omega)
      (hpriv := discBW.reservedPrivate) (hmsh := discBW.markedShared)
      (hpend := discBW.pendingEdge) (hmhid := discBW.markedHidden) (hcp := discBW.callParked)
      (hcmk := discBW.callMark) (hone := discBW.callOne) (hpw := discBW.pendWF)
      (hpp := discBW.pendPublic) (hlw := discBW.ledgerWF) (hwq := discBW.winNotQ)
      (hsc := discBW.sharedClosed) (htl := RunState.threadLocalS_nil.mp discW.threadLocal)).2.1
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

/-! ## `DisciplineS.iff_nil` at an open window -/

/-- `σ₀` naming a window on `0x300`, which no record has. -/
def σ₃ : RunState := { σ₀ with callWin := some 0x300 }

/-- **`DisciplineS.iff_nil` needs the window closed**: `σ₃` is a state of
`DisciplineP` (which reads no window), not of `DisciplineS`, whose
`callWin` asks the named window's one record. -/
theorem iff_nil_needs_hw :
    DisciplineP (fun _ => False) (fun _ => False) hf σ₃ ∧
      ¬ DisciplineS (fun _ => False) (fun _ => False) hf [] σ₃ := by
  refine ⟨disc₀.setWin _, fun h => ?_⟩
  have := (h.callWin 0x300 rfl).1
  simp [σ₃, σ₀, g₀, GState.winCount] at this

/-! ## The call's window is the call's record (GETWIN-2) -/

/-- **At the call's opening, the window's one record is one the call's
loan funds**: `σW`, reached from `disc₀` by the call's own opening
(`discW`), has `x`'s one get record lent along `[b]`, which the call
holds (`DisciplineS.callWin`). -/
theorem discW_callWin : σW.g.winCount 0x100 = 1 ∧
    ∀ w b l, .refGet 0x100 w b l ∈ σW.g.pend → σW.CallLoan hf 0x100 l :=
  discW.callWin 0x100 rfl

/-- The record's lender is the call's loan along `[b]`, funded by `b`. -/
example : σW.CallLoan hf 0x100 (.call [0x200]) := discW_callWin.2 0x40 .open (.call [0x200]) op_mem

/-- `GetWindow`'s state after another thread opens `g`'s window
(`GetWindow.discD'`), with the call's window token naming `g`: its one get
record is the other thread's, lent by a parked reference
(`Lender.parked`). -/
def τDw : RunState := { GetWindow.τD with callWin := some 0x100 }

/-- **The call's window token naming another thread's record is no state
of `DisciplineS`**: `τDw` is a state of `DisciplineP` (which reads no
window), its named ref has one get record (the count alone holds), and
that record's lender, another thread's parked reference, is not one the
call's loan funds (`RunState.CallLoan`). -/
theorem parked_not_discS :
    DisciplineP (fun _ => False) (fun _ => False) GetWindow.hf τDw ∧ τDw.g.winCount 0x100 = 1 ∧
      ¬ DisciplineS (fun _ => False) (fun _ => False) GetWindow.hf [] τDw :=
  ⟨GetWindow.discD'.setWin _, by decide, fun h =>
    (h.callWin 0x100 rfl).2 0x40 .open (.parked 0x100) (List.mem_singleton_self _)⟩

/-! ## The call's update of `b` breaks the chain -/

/-- `b` with its field replaced by the scalar `1`. -/
def bo' : Obj := (⟨1, 16, 1, 0⟩, .ctor [1] [])

def lU : List (Nat × Obj) := [(0x40, box (-1)), (0x100, x0), (0x200, bo')]

/-- What the store consumes (a scalar: nothing) and produces (`b`'s
reference to `x`, the call's now). -/
def cU : Nat → Nat := if bo.2.refWord 1 then single 1 else fun _ => 0

def pU : Nat → Nat := if bo.2.refWord 0x100 then single 0x100 else fun _ => 0

theorem cU_eq (q : Nat) : cU q = 0 := by simp [cU, bo, ObjBody.refWord, IsScalar]

theorem pU_eq (q : Nat) : pU q = if q = 0x100 then 1 else 0 := by
  by_cases e : q = 0x100
  · subst e; decide
  · simp [pU, bo, ObjBody.refWord, single, e, IsScalar]

/-- After the call's store into `b`'s field. -/
def gU : GState :=
  { gW with
    V := { gW.V with heap := gW.V.heap.set 0x200 bo' }
    rd := readerOf lU
    held := heldOf [(0x40, 1), (0x100, 1), (0x200, 1)] }

def σU : RunState := ⟨gU, heldOf [(0x100, 1), (0x200, 1)], fun _ => False, fun _ => False, some 0x100⟩

theorem writesU : WritesOnly gW.rd gU.rd 0x200 (Obj.extent bo) := by
  intro y hy
  have hb : (box (-1)).encode.length = 16 := by decide
  have h1 : x0.encode.length = 16 := by decide
  have h2 : bo.encode.length = 16 := by decide
  have h3 : bo'.encode.length = 16 := by decide
  have he : bo.extent = 16 := by decide
  rw [he] at hy
  have hn : ¬ (0x200 ≤ y ∧ y < 0x200 + 16) := by omega
  simp only [gW, gU, readerOf, lW, lU, List.find?_cons, hb, h1, h2, h3, hn, decide_false]

/-- **The call's store of a scalar into `b`'s field**, an in-place update. -/
theorem updU : UpdateStep A (fun _ => False) cU pU gW gU 0x200 bo bo' where
  obj := rfl
  act := .store (.ctor (i := 0) rfl)
  guard := by simp [Obj.UpdateGuard, bo]
  notQ := id
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le q := by rw [cU_eq]; exact Nat.zero_le _
  recv := .inl (by rw [cU_eq]; decide)
  view := rfl
  held := funext fun q => by
    rw [cU_eq, pU_eq]
    by_cases e₁ : q = 0x40
    · subst e₁; decide
    by_cases e₂ : q = 0x100
    · subst e₂; decide
    by_cases e₃ : q = 0x200
    · subst e₃; decide
    simp [gU, gW, heldOf, List.lookup, beq_false_of_ne e₁, beq_false_of_ne e₂, beq_false_of_ne e₃, e₂]
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writesU
  objAt _ := by decide
  padded _ objs sc h y h1 h2 := by
    simp only [bo', ObjBody.ctor.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have he : bo'.extent = 16 := by decide
    simp only [he, List.length_cons, List.length_nil, Layout.ctorObjsOff] at h1 h2; omega

theorem not_delAccess_W {y : Nat} : ¬ DelAccess σW y := fun h => by
  induction h with
  | root hr => exact absurd hr List.not_mem_nil
  | edge _ _ _ _ ih => exact ih

/-- **The update as the call's own step** (`OwnStepM.update`): the call
holds `b`, which no other thread reaches. -/
theorem stepU : OwnStepM A [] (fun _ => False) (fun _ => False) hf cU pU σW σU :=
  .update updU (.inl (by rw [cU_eq]; decide)) ⟨not_accessible_b, not_delAccess_W⟩
    (fun q => by rw [cU_eq]; exact Nat.zero_le _)
    (funext fun q => by
      show heldOf [(0x100, 1), (0x200, 1)] q = mine q + pU q - cU q
      rw [cU_eq, pU_eq, mine_eq]
      by_cases e₁ : q = 0x100
      · subst e₁; decide
      by_cases e₂ : q = 0x200
      · subst e₂; decide
      simp [heldOf, List.lookup, beq_false_of_ne e₁, beq_false_of_ne e₂, e₁, e₂])
    rfl rfl (GState.callIdle_nil rfl)
    (fun P R h _ a _ hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact hp.elim)

/-- **The chain is broken**: `b` no longer owns an edge to `x`, so the
window's record is not well formed. -/
theorem not_pendingWF_U : ¬ gU.PendingWF := fun h => by
  have hok := h.lender _ (List.mem_singleton_self _)
  obtain ⟨-, -, -, -, -, hwin, -⟩ := hok
  rcases hwin with hl | ⟨hl, -⟩ | ⟨ch, hch, hc | ⟨-, -, -, src, hs, o, ho, hlt⟩⟩
  · simp [Lender.OK] at hl
  · cases hl
  · cases hch; cases hc
  · cases hch
    simp only [List.getLast?_singleton, Option.some.injEq] at hs; subst hs
    rw [show gU.V.heap 0x200 = some bo' from rfl] at ho; cases ho
    simp [bo', ObjBody.refs, ObjBody.fields, IsScalar] at hlt

/-- The update is one of the call's own steps with its facts
(`OwnStepM.facts_or`): it is no marking's step. -/
theorem factsU : OwnFacts A [] (fun _ => False) (fun _ => False) hf cU pU σW σU :=
  (stepU.facts_or discBW.inv).resolve_right fun hw => by
    cases hw.step <;> simp_all [σW, σU, gW, gU, g₀]

set_option linter.unusedVariables false in
/-- **`OwnFacts.pendWFB` needs the records not call-lent**: `σW` is a
state of `DisciplineB`, yet the call's update of the chain's head leaves
its record not well formed. -/
theorem pendWFB_needs_hnc :
    ¬ ∀ {c p : Nat → Nat} {s s' : RunState},
      OwnFacts A [] (fun _ => False) (fun _ => False) hf c p s s' →
      DisciplineB (fun _ => False) (fun _ => False) hf s → s'.g.PendingWF :=
  fun h => not_pendingWF_U (h factsU discBW)

set_option linter.unusedVariables false in
/-- **`OwnFacts.pendKeptB` needs the records not call-lent**: the chain's
head changes body. -/
theorem pendKeptB_needs_hnc :
    ¬ ∀ {c p : Nat → Nat} {s s' : RunState},
      OwnFacts A [] (fun _ => False) (fun _ => False) hf c p s s' →
      DisciplineB (fun _ => False) (fun _ => False) hf s → s.g.PendKept s'.g :=
  fun h => by
    have hk := h factsU discBW op op_mem 0x200
      (PendingOp.nodes_keptAt _ (by simp [op, PendingOp.nodes, Lender.nodes])) bo rfl
    obtain ⟨⟨o', ho', hb, -⟩, -⟩ := hk
    rw [show σU.g.V.heap 0x200 = some bo' from rfl] at ho'; cases ho'
    simp [bo, bo'] at hb

set_option linter.unusedVariables false in
/-- **`OwnStepM.discipline_mutX` needs the records not call-lent**: from
`σW`, the update leaves no state of `DisciplineB`. -/
theorem discipline_mutX_needs_hnc :
    ¬ ∀ {c p : Nat → Nat} {s s' : RunState} {X : Nat → Nat} {ρ : Nat → Prop},
      OwnStepM A [] (fun _ => False) (fun _ => False) hf c p s s' →
      DisciplineB (fun _ => False) (fun _ => False) hf s →
      (∀ a o, (fun _ => False) a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
        ¬ AccessibleX hf X s a ∧ ¬ DelAccess s a) → s.ThreadLocalX hf X ρ →
      DisciplineB (fun _ => False) (fun _ => False) hf s' :=
  fun h => not_pendingWF_U
    (h (X := fun _ => 0) (ρ := fun _ => False) stepU discBW (fun _ _ h => h.elim)
      (RunState.threadLocalX_zero.mpr (RunState.threadLocalS_nil.mp discW.threadLocal))).pendWF

/-! ## The chain's head reserved by the call's own marking -/

/-- The call's own `lean_mark_mt` of `b`, in progress: `b` reserved,
parking the call's reference to it. -/
def rM : Marking :=
  { root := 0x200, res := [0x200], todo := [], cap := 0, reqs := [], done := [],
    parked := single 0x200, byCall := true }

def gM : GState := { gW with marks := [rM] }

def σM : RunState := ⟨gM, mine, fun _ => False, fun _ => False, some 0x100⟩

theorem markHeldM (q : Nat) : gM.markHeld q = 0 := by
  simp [GState.markHeld, gM, rM, Marking.foreign]

theorem not_markedM (y : Nat) : ¬ gM.Marked y := by
  rintro ⟨r, hr, hy⟩
  simp only [gM, List.mem_singleton] at hr; subst hr; cases hy

theorem reservedM {y : Nat} (h : gM.Reserved y) : y = 0x200 := by
  obtain ⟨r, hr, hy⟩ := h
  simp only [gM, List.mem_singleton] at hr; subst hr
  simpa [rM] using hy

theorem not_otherAccessibleM (y : Nat) : ¬ OtherAccessible hf σM y := fun h => by
  have hR : ∀ r, ¬ (σM.mine r + hf r + σM.g.parkedHeld r + σM.g.L.count (.incPending r) < σM.g.held r ∨
      (∃ o, σM.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ σM.g.D) := fun r hr => by
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · have hp : σM.g.parkedHeld r = gW.pendHeld r := by
        simp [GState.parkedHeld, markHeldM, σM]; rfl
      rw [hp] at hr
      have hh : σM.g.held r = gW.held r := rfl
      rw [hh, heldW_eq] at hr
      by_cases e₁ : r = 0x40
      · subst e₁; revert hr; decide
      · by_cases e₂ : r = 0x200
        · subst e₂; revert hr; decide
        · simp [e₁, e₂] at hr
    · exact absurd h0 (heapW_rc ho)
  induction h with
  | root hr => exact hR _ hr
  | edge _ _ _ _ ih => exact ih

theorem not_delAccessM {y : Nat} : ¬ DelAccess σM y := fun h => by
  induction h with
  | root hr => exact absurd hr List.not_mem_nil
  | edge _ _ _ _ ih => exact ih

theorem writersM : σM.g.writers = [] := rfl

/-- **`σM` is a state of `DisciplineB`**: `σW` with the call's own marking
of `b` in progress. -/
theorem discBM : DisciplineB (fun _ => False) (fun _ => False) hf σM where
  inv := discBW.inv
  markHeld_le q := by
    have := discBW.markHeld_le q
    rw [show σW.g.markHeld q = 0 from by simp [GState.markHeld, σW, gW, g₀]] at this
    rw [show σM.g.markHeld q = 0 from markHeldM q]; exact this
  committed q := by
    have := discBW.committed q
    rw [show σW.g.markHeld q = 0 from by simp [GState.markHeld, σW, gW, g₀]] at this
    rw [show σM.g.markHeld q = 0 from markHeldM q]; exact this
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σM, gM, gW, g₀])
  deletions := .empty rfl rfl
  tokens := discBW.tokens
  reserved x h := by
    obtain rfl := reservedM h
    exact ⟨fun hc => absurd ⟨rM, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩ hc,
      fun _ h => h.elim, List.not_mem_nil⟩
  marked r hr _ x hx := by
    simp only [σM, gM, List.mem_singleton] at hr; subst hr; cases hx
  reservedLive x h := by obtain rfl := reservedM h; rfl
  disjoint := by
    show ([0x200] : List Nat).Nodup
    exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  reservedPrivate _ _ := ⟨not_otherAccessibleM _, not_delAccessM⟩
  markedShared x h := absurd h (not_markedM x)
  pendingEdge := ⟨discBW.pendingEdge.ledger, discBW.pendingEdge.dsts,
    fun w hw => absurd hw (by rw [writersM]; exact List.not_mem_nil),
    fun w hw => absurd hw (by rw [writersM]; exact List.not_mem_nil)⟩
  markedHidden x h := absurd h (not_markedM x)
  callParked q := by
    have hc : gM.callParked q = single 0x200 q := by simp [GState.callParked, gM, rM]
    show gM.callParked q ≤ mine q + 0
    rw [hc, mine_eq]
    by_cases e : q = 0x200
    · subst e; decide
    · simp [single, e]
  callMark r hr _ := by
    simp only [σM, gM, List.mem_singleton] at hr; subst hr
    refine ⟨rfl, fun x hx => ?_⟩
    simp only [rM, List.mem_singleton] at hx; subst hx
    exact .root ⟨by decide, List.mem_singleton_self _⟩
  callOne := by decide
  pendWF := ⟨discBW.pendWF.ledger, fun op hop => discBW.pendWF.lender op hop, by decide, fun _ h => by simp [σM, gM, gW, g₀] at h,
    fun r hr t a ha => by simp only [σM, gM, List.mem_singleton] at hr; subst hr; cases ha⟩
  pendPublic x hx := by
    have hR : ∀ r, σM.g.PendRoot r → r = 0x40 := fun r hr => by
      rcases hr with hr | hr | ⟨op', hop', hnc, -⟩
      · by_cases e : r = 0x40
        · exact e
        · simp [σM, gM, gW, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e] at hr
      · simp [σM, gM, gW, GState.pendAcq, PendingOp.acquires] at hr
      · simp only [σM, gM, gW, List.mem_singleton] at hop'; subst hop'; cases hnc
    have hx' : x = 0x40 := by
      induction hx with
      | root hr => exact hR _ hr
      | edge _ ho hlt _ ih =>
        subst ih
        rw [show σM.g.V.heap 0x40 = some (RelySteps.box (-1)) from rfl] at ho; cases ho
        simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt
    subst hx'
    exact ⟨not_markedM _, fun h => absurd (reservedM h) (by decide)⟩
  ledgerWF := GState.ledgerWF_of_clean rfl
  winNotQ _ _ _ _ _ h := h.elim
  sharedClosed y oy x hy hu hD _ hlt :=
    discBW.sharedClosed y oy x hy hu hD (GState.not_marked_nil rfl y) hlt

set_option linter.unusedVariables false in
/-- **`DisciplineB.opPublic` needs the record not call-lent**: what the
call's chain reaches the call may reserve and mark. -/
theorem opPublic_needs_hnc :
    ¬ ∀ {s : RunState}, DisciplineB (fun _ => False) (fun _ => False) hf s → ∀ {op : PendingOp},
      op ∈ s.g.pend → ∀ {x : Nat}, s.g.OpReach op x → ¬ s.g.Marked x ∧ ¬ s.g.Reserved x :=
  fun h => (h discBM (op := op) (List.mem_singleton_self _) (x := 0x200)
    (.root (.inr (.inr (by simp [op, PendingOp.nodes, Lender.nodes]))))).2
    ⟨rM, List.mem_singleton_self _, List.mem_singleton_self _⟩

/-! ## The window's holders -/

/-- The chain's head is a holder the record keeps (`PendingOp.keptAt`). -/
theorem head_keptAt : 0x200 ∈ op.keptAt σW.g := by
  simp [op, PendingOp.keptAt, Lender.nodes, σW, gW]

/-- No edge owns `b`: the box has no fields, `x`'s one word is the box's
(or null, at the window), `b`'s one field is `x`. -/
theorem noEdge_b (y : Nat) : y ∉ σW.g.D → ¬ σW.g.OwnsEdge y 0x200 := fun _ ⟨o, ho, hlt⟩ => by
  by_cases e₁ : y = 0x100
  · subst e₁; rw [show σW.g.V.heap 0x100 = some x0 from rfl] at ho; cases ho
    revert hlt; decide
  · have h' : g₀.V.heap y = some o := by simpa [σW, gW, LeanHeap.set, e₁] using ho
    have hm := mem_of_lookup (l := l) h'
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hlt <;> decide

/-- **`DisciplineS.notKept_of_alone` needs `hmh`**, the window closed or the
object held by neither the call nor its caller: against its text before the
call's window (DEL-INTERLEAVED-PHASE), `σW` meets every hypothesis at `b`
(live at count one, parked by nothing, owned by no edge) and the record,
lent by the call's loan along `[b]`, keeps `b` (`head_keptAt`). -/
theorem notKept_of_alone_needs_hmh :
    ¬ ∀ {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState},
      DisciplineS Q P hf W s → ∀ {w : Nat} {ow : Obj}, s.g.V.heap w = some ow → ow.1.rc ≠ 0 →
        s.g.pendHeld w = 0 → (∀ y, y ∉ s.g.D → ¬ s.g.OwnsEdge y w) → ∀ g' : GState,
          ∀ op ∈ s.g.pend, w ∉ op.keptAt g' :=
  fun h => h discW (w := 0x200) (ow := bo) rfl (by decide) (by decide) noEdge_b σW.g op op_mem
    head_keptAt

/-- `σW` fails `hmh` at `b`: the window is open, and the call holds `b`. -/
theorem not_hmh_b : ¬ (σW.callWin = none ∨ σW.mine 0x200 + hf 0x200 = 0) := by decide

/-! ## A drop beside the call's window (`DisciplineS.callChain_not_exhausts`)

The call holds `b` twice (`σW₂`): dropping one of its references
exhausts neither `b` nor `x`, the window's chain. -/

def bo₂ : Obj := (⟨2, 16, 1, 0⟩, .ctor [0x100] [])

def l₂ : List (Nat × Obj) := [(0x40, box (-1)), (0x100, xb), (0x200, bo₂)]

def lW₂ : List (Nat × Obj) := [(0x40, box (-1)), (0x100, x0), (0x200, bo₂)]

def mine₂ : Nat → Nat := heldOf [(0x200, 2)]

def g₂ : GState :=
  ⟨⟨.ofList l₂, [], [(0x40, 16), (0x100, 16), (0x200, 16)]⟩, readerOf l₂, heldOf [(0x200, 2)], [],
    [], [], [], [], [], []⟩

def gW₂ : GState :=
  { g₂ with
    V := { g₂.V with heap := g₂.V.heap.set 0x100 x0 }
    rd := readerOf lW₂
    held := heldOf [(0x40, 1), (0x200, 2)]
    pend := [.refGet 0x100 0x40 .open (.call [0x200])] }

def σ₂ : RunState := ⟨g₂, mine₂, fun _ => False, fun _ => False, none⟩

def σW₂ : RunState := ⟨gW₂, mine₂, fun _ => False, fun _ => False, some 0x100⟩

theorem mine₂_eq (q : Nat) : mine₂ q = if q = 0x200 then 2 else 0 := by
  by_cases e : q = 0x200
  · subst e; decide
  · simp [mine₂, heldOf, List.lookup, beq_false_of_ne e, e]

theorem held₂_eq (q : Nat) : g₂.held q = if q = 0x200 then 2 else 0 := by
  by_cases e : q = 0x200
  · subst e; decide
  · simp [g₂, heldOf, List.lookup, beq_false_of_ne e, e]

theorem disc₂ : Discipline (fun _ => False) hf σ₂ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l₂) (hl := [(0x200, 2)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine₂ q + 0 ≤ g₂.held q
    rw [mine₂_eq, held₂_eq]; split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mine₂ q + 0 ≤ g₂.held q
    rw [mine₂_eq, held₂_eq]; split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₂
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σ₂, g₂])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ₂, g₂]) fun _ _ => by simp [σ₂, g₂]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem writesX₂ : WritesOnly g₂.rd gW₂.rd 0x100 (Obj.extent xb) := by
  intro y hy
  have hb : (box (-1)).encode.length = 16 := by decide
  have h1 : xb.encode.length = 16 := by decide
  have h2 : x0.encode.length = 16 := by decide
  have h3 : bo₂.encode.length = 16 := by decide
  have he : xb.extent = 16 := by decide
  rw [he] at hy
  have hn : ¬ (0x100 ≤ y ∧ y < 0x100 + 16) := by omega
  simp only [g₂, gW₂, readerOf, l₂, lW₂, List.find?_cons, hb, h1, h2, h3, hn, decide_false]

theorem winOK₂ : Lender.WinOK g₂ 0x100 (.call [0x200]) :=
  .inr (.inr ⟨[0x200], rfl, .inr ⟨by simp, fun y hy => by simp at hy; subst hy; simp [g₂],
    fun k y x _ h => by cases k <;> simp at h, 0x200, rfl, bo₂, rfl, by decide⟩⟩)

theorem openX₂ :
    PendStepX A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) g₂ gW₂ := by
  refine PendStepX.getOpen (x := 0x100) (w := 0x40) (h := xHdr) (size := 16) (l := .call [0x200])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨winOK₂, fun y hy => ?_, by decide, fun y hy => ?_⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesX₂ (fun _ => by decide)
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
    rw [show g₂.V.heap 0x200 = some bo₂ from rfl] at ho; cases ho; cases hb
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size w ho hb
    rw [show g₂.V.heap 0x200 = some bo₂ from rfl] at ho; cases ho; cases hb
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [gW₂, g₂, heldOf, List.lookup, e, beq_false_of_ne e]

theorem discW₂ : DisciplineS (fun _ => False) (fun _ => False) hf [] σW₂ :=
  (DisciplineS.ownGetOpen (Q := fun _ => False) (s' := σW₂) ((DisciplineS.iff_nil rfl).mpr disc₂)
    openX₂ rfl rfl rfl (show 0 < mine₂ 0x200 + hf 0x200 by decide) rfl rfl rfl id
    (GState.callIdle_nil rfl)).1

/-- **A drop of one of the call's two references to the chain's head
exhausts no node of the window's chain** (`DisciplineS.callChain_not_exhausts`
at the open window, its premises discharged). -/
theorem drop_keeps_chain : ∀ y ∈ [0x200] ++ [0x100], ¬ DropExhausts σW₂.g.V.heap 0x200 y :=
  discW₂.callChain_not_exhausts (a := 0x200) (by decide)
    (discW₂.pendWF.lender _ (List.mem_singleton_self _)).2.2.2.2.2.1 (by decide)

/-! ## A temporary's run through the call's get (`TempRunS.invAny`) -/

/-- **The call's opening of `x`'s window is its own get** (`OwnGet`, the
opening phase). -/
theorem getX (cw : Nat → Prop) :
    OwnGet A (fun _ => False) 0 cw hf (fun _ => 0) (fun _ => 0) σ₀ σW 0x100 0x40 where
  step := ⟨_, _, openX⟩
  phase := .inl ⟨rfl, rfl, rfl, .call [0x200], rfl, show 0 < mine 0x200 + hf 0x200 by decide⟩
  hc := rfl
  mine := funext fun _ => (Nat.add_zero _).symm
  mineTok := rfl
  hfTok := rfl
  notQ := id
  seqOpen _ := ⟨GState.callIdle_nil rfl, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩
  noRel := by decide

/-- The get, sequenced: its own window guard is the get itself. -/
theorem seqX : GRunS.Seq A [] (fun _ => False) (fun _ => False) (fun _ => False) 0 hf [] σ₀
    [⟨true, fun _ => 0, fun _ => 0, σW⟩] :=
  .own (.get (getX _)) (fun _ h => absurd h (by simp [σ₀, g₀]))
    (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil) (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil)
    (.done _ _)

/-- A temporary's run on the box whose one step is the call's get. -/
theorem runX : TempRunS A [] (fun _ => False) (fun _ => False) (fun _ => False) 0 hf 0x40 σ₀ [] 0 false
    ([] ++ [⟨true, fun _ => 0, fun _ => 0, σW⟩]) [] [] 0 false σW :=
  .own .done (.get (getX _)) rfl fun _ h => absurd h List.not_mem_nil

/-- **Through the call's get, the temporary's run keeps the discipline at
an open window** (`TempRunS.invAny` from `disc₀`), and its last own step
is the get (`TempRunS.ownWin`). -/
example : AnyDisc (fun _ => False) hf σW ∧ σW.callWin = some 0x100 ∧
    ∃ x w, OwnGet A (fun _ => False) 0 (fun d => d ∈ [] ∨ d ∈ σ₀.g.callW [] σW.g) hf
      (fun _ => 0) (fun _ => 0) σ₀ σW x w :=
  ⟨(runX.invAny disc₀ ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩ seqX).2.1, rfl,
    TempRunS.ownWin (tr := []) seqX rfl rfl (.inr rfl)⟩

/-- The incoming holders of `runX`: none. -/
theorem hS₀X : ([] : List Nat).Nodup ∧ ∀ q ∈ ([] : List Nat), Holder σ₀ q ∧ q ≠ 0x40 :=
  ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

set_option linter.unusedVariables false in
/-- **`TempRunS.invW` needs the window closed at the end**: main's
statement, at every one of its hypotheses, fails on `runX`, the call's
opening of a `.call`-lent window (`seqX`, from `disc₀`), whose end `σW`
has the window open (`callWin = some 0x100`) and is outside `Discipline`
(`DisciplineP.noCallLoan`). -/
theorem invW_needs_endpoint :
    ¬ ∀ {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat} {s₀ : RunState}
      {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}
      {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
      {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
      (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a),
      GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
      GRunS.endW [] s₀ tr = [] ∧ Discipline Q hf s ∧
        (∀ y, (tempEvSkips a log).count y ≤ s.g.L.count y) ∧
        s₀.mine a + n ≤ s.mine a + n₀ ∧
        tempExcess (log.map TempEv.kind) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
          n + edgesFrom s.g.V.heap S a ∧
        S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a :=
  fun h => by
    have hp := (h runX disc₀ hS₀X seqX).2.1
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

set_option linter.unusedVariables false in
/-- **`TempRunS.inv` needs the window closed at the end**: main's
statement fails on `runX` as `TempRunS.invW`'s does. -/
theorem inv_needs_endpoint :
    ¬ ∀ {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat} {s₀ : RunState}
      {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}
      {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool}
      {s : RunState} (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
      (hseq : GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr)
      (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a),
      Discipline Q hf s ∧ (∀ y, (tempEvSkips a log).count y ≤ s.g.L.count y) ∧
        s₀.mine a + n ≤ s.mine a + n₀ ∧
        tempExcess (log.map TempEv.kind) + n₀ + edgesFrom s₀.g.V.heap S₀ a =
          n + edgesFrom s.g.V.heap S a ∧
        S.Nodup ∧ ∀ q ∈ S, Holder s q ∧ q ≠ a :=
  fun h => by
    have hp := (h runX seqX disc₀ hS₀X).1
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

set_option linter.unusedVariables false in
/-- **`TempRunS.toScalarRun_aux` needs the window closed at the end**:
main's statement fails on `runX` (its end's window open and outside
`Discipline`). -/
theorem toScalarRun_aux_needs_endpoint :
    ¬ ∀ {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
      {s₀ : RunState} {S₀ : List Nat} {n₀ : Nat} {k₀ : Bool}
      {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {k : Bool} {s : RunState}
      (h : TempRunS A Ψ Q Q (fun _ => False) tid hf a s₀ S₀ n₀ k₀ tr log S n k s)
      (hd : Discipline Q hf s₀) (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a)
      (hn₀ : n₀ ≤ s₀.mine a),
      GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ tr →
      GRunS.endW [] s₀ tr = [] ∧ Discipline Q hf s ∧
        TempRunOn A Ψ Q Q (fun _ => False) tid hf a Unit (GRunS.seqOwn A Ψ Q Q tid hf) GRunS.envAny
          relOfUnit Unit (ScalarFillLab A) [] ((), ⟨n₀, S₀, k₀, ()⟩, []) s₀ tr ((), ⟨n, S, k, ()⟩, log) :=
  fun h => by
    have hp := (h runX disc₀ hS₀X (Nat.zero_le _) seqX).2.1
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

/-- **`TempRunS.ownSeq` needs the window closed after the step**: main's
statement fails at the run `[G]` from its start (`tr = []`, `s := σ₀`,
`hd := disc₀`), its step the call's get opening (`getX`): its conclusion's
`Discipline σW` fails at `noCallLoan`. -/
theorem ownSeq_needs_endpoint :
    ¬ ∀ {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {s₀ : RunState}
      {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState},
      GRunS.Seq A Ψ Q Q (fun _ => False) tid hf [] s₀ (tr ++ [⟨true, c, p, s'⟩]) →
      RunStep.last s₀ tr = s → GRunS.endW [] s₀ tr = [] →
      OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s' →
      Discipline Q hf s →
      Discipline Q hf s' ∧ GRunS.endW [] s₀ (tr ++ [⟨true, c, p, s'⟩]) = [] :=
  fun h => by
    have hp := (h (Ψ := []) (Q := fun _ => False) (tid := 0) (hf := hf) (s₀ := σ₀) (tr := [])
      (c := fun _ => 0) (p := fun _ => 0) (s := σ₀) (s' := σW) seqX rfl rfl (.get (getX _)) disc₀).1
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

/-- **`Discipline.mk` needs `noCallLoan`**: main's statement, every old
field and no `noCallLoan`, fails at `σW` (`Q = ⊥`). `DisciplineB`'s fields
there (`discBW`) give every old field, and `σW`'s record is call-lent, so
no `Discipline` state is `σW` (`DisciplineP.noCallLoan`). -/
theorem mk_needs_noCallLoan :
    ¬ ∀ {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState},
      s.g.Inv →
      (∀ q, s.mine q + hf q + s.g.markHeld q ≤ s.g.held q) →
      (∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤ s.g.held q) →
      (∀ a, Q a → (s.g.V.heap a).isSome) →
      (∀ a, Q a → a ∉ s.g.D) →
      (∀ a o, Q a → s.g.V.heap a = some o → o.1.rc < 0 → StableReach hf s.g a) →
      (∀ a o, Q a → s.g.V.heap a = some o → isUnshared o.1.rc = true → ¬ Accessible hf s a ∧ ¬ DelAccess s a) →
      (∀ y x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D ∨ ¬ Visible hf s y) →
      s.g.DelShape →
      ((∀ b, s.mineTok b → ¬ s.hfTok b) ∧ ∀ b, s.mineTok b ∨ s.hfTok b → b ∈ s.g.raw ++ s.g.resv) →
      (∀ x, s.g.Reserved x → (¬ s.g.CallReserved x → ¬ Visible hf s x) ∧ (¬ s.g.CallReserved x → ¬ Q x) ∧ x ∉ s.g.D) →
      (∀ r ∈ s.g.marks, r.failed = false → ∀ x ∈ r.done, x ∈ r.res) →
      (∀ x, s.g.Reserved x → (s.g.V.heap x).isSome) →
      (s.g.marks.flatMap Marking.res).Nodup →
      (∀ x, s.g.Reserved x → ¬ OtherAccessible hf s x ∧ ¬ DelAccess s x) →
      (∀ x, s.g.Marked x → ∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false) →
      PendingEdgesWF hf s →
      (∀ x, s.g.Marked x → (¬ s.g.CallReserved x → ¬ CallAccessible hf s x) ∧ (¬ s.g.CallReserved x → ¬ Q x) ∧ x ∉ s.g.D ∧ ¬ OtherAccessible hf s x) →
      (∀ q, s.g.callParked q ≤ s.mine q + hf q) →
      (∀ r ∈ s.g.marks, r.byCall = true → r.failed = false ∧ ∀ x ∈ r.res, OwnedReach s.g.V.heap s.g.L (· ∈ r.res) (fun q => 0 < r.parked q ∧ q ∈ r.res) x) →
      (s.g.marks.filter (·.byCall)).length ≤ 1 →
      s.g.PendingWF →
      (∀ x, s.g.PendReach x → ¬ s.g.Marked x ∧ ¬ s.g.Reserved x) →
      s.g.LedgerWF →
      (∀ x w b l, .refGet x w b l ∈ s.g.pend → ¬ Q x) →
      s.g.SharedClosed →
      s.ThreadLocal hf →
      Discipline Q hf s :=
  fun h => by
    have hp := h (Q := fun _ => False) (hf := hf) (s := σW) discBW.inv
      (fun q => by have := discBW.committed q; omega) discBW.committed
      (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
      discBW.staleSource discBW.deletions discBW.tokens discBW.reserved discBW.marked
      discBW.reservedLive discBW.disjoint discBW.reservedPrivate discBW.markedShared
      discBW.pendingEdge discBW.markedHidden discBW.callParked discBW.callMark discBW.callOne
      discBW.pendWF discBW.pendPublic discBW.ledgerWF discBW.winNotQ discBW.sharedClosed
      (RunState.threadLocalS_nil.mp discW.threadLocal)
    have := hp.noCallLoan op op_mem
    simp [op, PendingOp.callLent] at this

/-! ## The call's window advances and closes on its own record only

A ref `x` the call holds, its slot the scalar `1`, the call's window on it
open (`σS`), the saved word's increment done (`σI`), and the restore
(`σC`). The advance and the close are the call's own get (`advS`,
`closeS`): each acts on the record the call lends (`.call []`, funded by
the call's reference to `x`). From `σN`, the same cut but with the one
record on `x` another thread's (`.parked x`), the call's token naming it,
no own get advances or closes it (`not_own_parked`): `lean_st_ref_get`
acts on its own thread's window only. And a get does not open while the
call's thread has a release in flight, direct (`not_open_releasing`), a
deletion's drop of a child (`not_open_deleting`) or a failed marking's
cleanup drop (`not_open_cleaning`, at a state where the call is idle,
`callIdle_clean`), nor does it advance or close at an open window with
such a release beside it (`not_step_releasing`). -/

/-- `x` with its slot taken by the window, and with it restored. -/
def xs0 : Obj := (xHdr, .sealed .ref 16 [0])
def xs1 : Obj := (xHdr, .sealed .ref 16 [1])

def lS : List (Nat × Obj) := [(0x100, xs0)]
def lC : List (Nat × Obj) := [(0x100, xs1)]

def mineS : Nat → Nat := heldOf [(0x100, 1)]

/-- The call's window open on `x`, lent by the call's own loan. -/
def gS : GState :=
  ⟨⟨.ofList lS, [], [(0x100, 16)]⟩, readerOf lS, heldOf [(0x100, 1)], [],
    [], [], [], [], [], [.refGet 0x100 1 .open (.call [])]⟩

/-- The saved word's increment done (a scalar: nothing to count). -/
def gI : GState := { gS with pend := [.refGet 0x100 1 .incd (.call [])] }

/-- The restore: `x`'s slot holds the word again, the window closed. -/
def gC : GState :=
  { gI with
    V := { gI.V with heap := gI.V.heap.set 0x100 xs1 }
    rd := readerOf lC
    pend := [] }

def σS : RunState := ⟨gS, mineS, fun _ => False, fun _ => False, some 0x100⟩
def σI : RunState := ⟨gI, mineS, fun _ => False, fun _ => False, some 0x100⟩
def σC : RunState := ⟨gC, mineS, fun _ => False, fun _ => False, none⟩

/-- The restore writes only `x`'s storage. -/
theorem writesC : WritesOnly gI.rd gC.rd 0x100 (Obj.extent xs0) := by
  intro y hy
  have h1 : xs0.encode.length = 16 := by decide
  have h2 : xs1.encode.length = 16 := by decide
  have he : xs0.extent = 16 := by decide
  rw [he] at hy
  have hn : ¬ (0x100 ≤ y ∧ y < 0x100 + 16) := by omega
  simp only [gI, gS, gC, readerOf, lS, lC, List.find?_cons, h1, h2, hn, decide_false]

/-- **The advance of the call's window**: the scalar word's increment
(`PendStepX.getInc`), on the record the call lends. -/
theorem advS (cw : Nat → Prop) :
    OwnGet A (fun _ => False) 0 cw hf (fun _ => 0) (fun _ => 0) σS σI 0x100 1 where
  step := ⟨_, _, PendStepX.getInc (x := 0x100) (w := 1) (l := .call []) (s := gS) (s' := gI)
    (List.mem_singleton_self _) (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => absurd (by decide) h)
    (funext fun q => by simp [gI, gS, show IsScalar 1 by decide]) rfl rfl rfl rfl rfl (by simp [gI, gS])⟩
  phase := .inr (.inl ⟨rfl, rfl, rfl, .call [], .open, .incd, List.mem_singleton_self _,
    .inl ⟨rfl, rfl⟩, by simp [σI, σS, gI, gS], show 0 < mineS 0x100 + hf 0x100 by decide⟩)
  hc := rfl
  mine := funext fun _ => (Nat.add_zero _).symm
  mineTok := rfl
  hfTok := rfl
  notQ := id
  seqOpen h := absurd h (by simp [σS])
  noRel := by decide

/-- **The close of the call's window**, at the real cut after the
increment: the restoring exchange (`PendStepX.getClose`), on the record the
call lends, the token cleared. -/
theorem closeS (cw : Nat → Prop) :
    OwnGet A (fun _ => False) 0 cw hf (fun _ => 0) (resultRefs 1) σI σC 0x100 1 where
  step := ⟨_, _, PendStepX.getClose (x := 0x100) (w := 1) (h := xHdr) (size := 16)
    (l := .call []) (s := gI) (s' := gC)
    (List.mem_singleton_self _) rfl (fun h => by cases h) (by decide)
    (fun h => absurd (by decide) h) rfl (funext fun q => by simp [gC, gI, gS, show IsScalar 1 by decide]) rfl rfl rfl rfl rfl rfl
    (by simp [gC, gI]) writesC (fun _ => by decide) (by decide) (fun h => absurd (by decide) h)⟩
  phase := .inr (.inr ⟨rfl, rfl, rfl, .call [], List.mem_singleton_self _, by simp [σC, σI, gC, gI],
    show 0 < mineS 0x100 + hf 0x100 by decide⟩)
  hc := rfl
  mine := funext fun q => by simp [σC, σI, resultRefs, IsScalar]
  mineTok := rfl
  hfTok := rfl
  notQ := id
  seqOpen h := absurd h (by simp [σI])
  noRel := by decide

/-- The same cut, the one record on `x` another thread's window. -/
def σN : RunState :=
  ⟨{ gI with pend := [.refGet 0x100 1 .incd (.parked 0x100)] }, mineS, fun _ => False,
    fun _ => False, some 0x100⟩

/-- **No own get of the call's advances or closes another thread's window**,
though the call's token names its ref (`OwnGet.phase`: the record the call
lends, `RunState.CallLoan`, which `.parked` never is). -/
theorem not_own_parked (cw : Nat → Prop) (c p : Nat → Nat) (s' : RunState) (w : Nat) :
    ¬ OwnGet A (fun _ => False) 0 cw hf c p σN s' 0x100 w := fun g => by
  rcases g.phase with ⟨h, -⟩ | ⟨-, -, -, l, b, b', hm, -, -, hl⟩ | ⟨-, -, -, l, hm, -, hl⟩
  · cases h
  · simp [σN] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    exact hl
  · simp [σN] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact hl

/-- `σ₀` with a release of the call's thread in flight (between its test and
its `fetch_add`). -/
def σR : RunState := { σ₀ with g := { g₀ with pend := [.release 0 0x200] } }

/-- **No get of the call's opens while its thread has a release in flight**
(`OwnGet.noRel`), where from `σ₀`, with none, it does (`getX`). -/
theorem not_open_releasing (cw : Nat → Prop) (c p : Nat → Nat) (s' : RunState) (x w : Nat) :
    ¬ OwnGet A (fun _ => False) 0 cw hf c p σR s' x w := fun g =>
  g.noRel (by decide)

/-- `σ₀` with a deletion of the call's thread's drop of a child in flight
(`DelRun.rel`: between `dec`'s test and its add). -/
def σDel : RunState :=
  { σ₀ with g := { g₀ with dels := [{ active := some (0x200, 0), todo := [], rel := some (0, 0x40) }] } }

/-- **No get of the call's opens while its thread's deletion has a drop in
flight** (`OwnGet.noRel`, `GState.releasers`). -/
theorem not_open_deleting (cw : Nat → Prop) (c p : Nat → Nat) (s' : RunState) (x w : Nat) :
    ¬ OwnGet A (fun _ => False) 0 cw hf c p σDel s' x w := fun g =>
  g.noRel (by decide)

/-- A failed marking of the call's thread with its cleanup drop in flight
(`Marking.rel`), the marking not the call's (`byCall` false), so the call
is idle (`GState.CallIdle`) with it in progress. -/
def mkClean : Marking :=
  { root := 0x200, res := [], todo := [], cap := 0, reqs := [], done := [], failed := true,
    rel := some (0, 0x40) }

/-- `σ₀` with `mkClean` in progress. -/
def σClean : RunState := { σ₀ with g := { g₀ with marks := [mkClean] } }

/-- The call is idle at `σClean`: only the releasers conjunct excludes the
opening there. -/
theorem callIdle_clean : σClean.g.CallIdle := fun r hr => by
  simp only [σClean, List.mem_singleton] at hr; subst hr; rfl

/-- **No get of the call's opens while its thread's failed marking has a
cleanup drop in flight** (`OwnGet.noRel`, `GState.releasers`). -/
theorem not_open_cleaning (cw : Nat → Prop) (c p : Nat → Nat) (s' : RunState) (x w : Nat) :
    ¬ OwnGet A (fun _ => False) 0 cw hf c p σClean s' x w := fun g =>
  g.noRel (by decide)

/-- `σS`, the call's window open on `x`, with a release of the call's
thread in flight beside it (a state the runtime does not reach: the
thread is in one of `lean_st_ref_get` and `lean_dec_ref_cold`; the model's
other threads' steps do not frame the call's releases, `OtherStepT`). -/
def σSR : RunState := { σS with g := { gS with pend := gS.pend ++ [.release 0 0x200] } }

/-- **No get step of the call's advances or closes its window while its
thread has a release in flight** (`OwnGet.noRel`, asked at every phase,
not only at the opening). -/
theorem not_step_releasing (cw : Nat → Prop) (c p : Nat → Nat) (s' : RunState) (x w : Nat) :
    ¬ OwnGet A (fun _ => False) 0 cw hf c p σSR s' x w := fun g =>
  g.noRel (by decide)

end LeanObjectModelTests.CallLoanWitness
