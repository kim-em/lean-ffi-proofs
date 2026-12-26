/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkSplit

/-!
# What a marking's worklist holds (MARK-TODO-COVERED)

`GRun.markTodoOwned` keeps `GState.MarkTodoOwned`, and with it the ruled
form `GState.MarkTodoCovered`, along every run it covers from a state of
the discipline that has `GState.MarkTodoOwned`. Two candidate invariants
are not kept, and the tests here show it:

- **The ruled form alone is not kept by another thread's step**
  (`BareDrop.covered_not_kept`). From a state of the discipline, another
  thread's marking reserves and parks a leaf `m`, and its worklist also
  holds a stray leaf `x` at count `-1`, whose one reference another
  thread holds and which no reserved object owns an edge to. The state
  is covered: `m` is reserved and `x` is shared. That thread's
  `lean_dec_ref` of `x` frees it, an `OtherStep` (`Prim.decRef`) into a
  state of the discipline. Afterwards `x`, still on the worklist, is
  neither reserved nor allocated. The state was not `MarkTodoOwned`: no
  reserved object owns an edge to `x`.
- **Draft (a), "reserved, or shared and owned by a slot of an object the
  record marked (`done`)", is not kept by a split marking's iteration**
  (`DraftA.not_kept`). It has no boundary clause, and it asks the owning
  source in `done` where `MarkTodoOwned` allows it anywhere in `res`, so
  it is an alternative to the invariant, not a weakening of it. The record reserves the parent `R` alone, and its
  worklist holds `R`. One `MarkSplit.step` marks `R` and pushes its
  unshared child `C`, which is outside the reservation and not shared.
  The state before the step has draft (a), and the state after it has
  neither draft (a) nor the ruled form. The state before it is not
  `MarkTodoOwned` either: `R` owns an edge to the unshared `C` outside
  the reservation, against the boundary clause (B), which a valid
  `MarkSplit.start` establishes from `MarkSet.closed`.
-/

namespace LeanObjectModelTests.MarkTodo

open LeanObjectModel LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The ruled form is not kept: a stray shared entry freed -/

namespace BareDrop

open LeanObjectModelTests.MarkSplit (reach_sub not_reach)

/-- `m`, the reserved leaf, single-threaded at count 1. -/
def om : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

/-- `x`, the stray leaf, multi-threaded at count `-1`. -/
def ox : Obj := (⟨-1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x100, om), (0x200, ox)]

/-- `m`'s reference, the marking thread's, parked; `x`'s, another thread's. -/
def hl : List (Nat × Nat) := [(0x100, 1), (0x200, 1)]

/-- The dropping thread's reference, to `x`. -/
def own : Nat → Nat := heldOf [(0x200, 1)]

def V : AllocView := ⟨.ofList l, [], [(0x100, 16), (0x200, 16)]⟩

/-- Another thread's marking in progress: it reserves `m` and parks its
reference; its worklist holds `m` and the stray `x`. -/
def rk : Marking :=
  { root := 0x100, res := [0x100], todo := [0x100, 0x200], cap := markWorklistInline, reqs := [],
    done := [], parked := heldOf [(0x100, 1)] }

def sn (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf hl, [], [], [], [], [], [rk], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

theorem inv : GlobalInv V (heldOf hl) [] [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem heldOf_hl {q : Nat} (h1 : q ≠ 0x100) (h2 : q ≠ 0x200) : heldOf hl q = 0 := by
  simp [heldOf, hl, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

theorem heldOf_m {q : Nat} (h1 : q ≠ 0x100) : heldOf [(0x100, 1)] q = 0 := by
  simp [heldOf, List.lookup, beq_false_of_ne h1]

theorem heldOf_x {q : Nat} (h2 : q ≠ 0x200) : heldOf [(0x200, 1)] q = 0 := by
  simp [heldOf, List.lookup, beq_false_of_ne h2]

/-- The markings park `m`'s reference alone. -/
theorem markHeld_eq {g : GState} (hg : g.marks = [rk]) (q : Nat) :
    g.markHeld q = heldOf [(0x100, 1)] q := by
  unfold GState.markHeld; rw [hg]; simp [rk, Marking.foreign]

/-- The dropped and the parked references are among the held ones. -/
theorem held_le (q : Nat) : own q + heldOf [(0x100, 1)] q ≤ heldOf hl q := by
  by_cases h1 : q = 0x100
  · subst h1; decide
  by_cases h2 : q = 0x200
  · subst h2; decide
  rw [own, heldOf_x h2, heldOf_m h1, heldOf_hl h1 h2]; exact Nat.le_refl _

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by have := held_le q; omega

theorem mem_rk {r : Marking} {rd : ByteReader} (hr : r ∈ (sn rd).g.marks) : r = rk := by
  simpa [sn] using hr

theorem reserved_eq {rd : ByteReader} {z : Nat} (hz : (sn rd).g.Reserved z) : z = 0x100 := by
  obtain ⟨r, hr, hz⟩ := hz
  obtain rfl := mem_rk hr
  simpa [rk] using hz

theorem not_marked {rd : ByteReader} (z : Nat) : ¬ (sn rd).g.Marked z := by
  rintro ⟨r, hr, hz⟩
  obtain rfl := mem_rk hr
  simp [rk] at hz

theorem idle (rd : ByteReader) : (sn rd).g.CallIdle := fun r hr => by
  obtain rfl := mem_rk hr; rfl

/-- What the other threads' references reach is `x` alone: the parked
reference to `m` is no root, and `x` is a leaf. -/
theorem other_reach {rd : ByteReader} {z : Nat} (h : OtherAccessible (fun _ => 0) (sn rd) z) :
    z = 0x200 := by
  refine reach_sub (S := (· = 0x200)) (fun r hr => ?_) (fun y o w hy ho hlt => ?_) h
  · rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · have hp : (sn rd).g.parkedHeld r = heldOf [(0x100, 1)] r := by
        rw [GState.parkedHeld, markHeld_eq rfl, GState.pendHeld_nil rfl, Nat.add_zero]
      rw [hp] at hr
      change 0 + 0 + heldOf [(0x100, 1)] r + List.count _ [] < heldOf hl r at hr
      by_cases h1 : r = 0x100
      · subst h1; exact absurd hr (by decide)
      by_cases h2 : r = 0x200
      · exact h2
      rw [heldOf_hl h1 h2] at hr; omega
    · have hm := mem_of_lookup ho
      simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd h0 (by decide)
  · subst hy
    change LeanHeap.ofList l 0x200 = some o at ho
    cases ho; simp [ox, ObjBody.refs, ObjBody.fields] at hlt

/-- **The state is in the discipline**: `m`, reserved, is visible to no
one (the call holds nothing), reached by no reference the other threads
use (its one reference is parked) and by no deletion; nothing is marked. -/
theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sn rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv
  markHeld_le q := by
    rw [markHeld_eq rfl]; have := held_le q
    show 0 + 0 + _ ≤ heldOf hl q; omega
  committed q := by
    rw [markHeld_eq rfl, GState.pendHeld_nil rfl]; have := held_le q
    show 0 + 0 + _ + 0 + List.count _ [] ≤ heldOf hl q; simp only [List.count_nil]; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sn])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved z hz := by
    obtain rfl := reserved_eq hz
    refine ⟨fun _ => Visible.not_of (P := (· = 0x100)) (fun z hz => ?_) (fun z w ow hz hw hlt => ?_) rfl,
      fun _ h => h, List.not_mem_nil⟩
    · subst hz; exact ⟨rfl, fun o ho _ => by cases ho; decide⟩
    · subst hz
      have hm := mem_of_lookup hw
      simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [om, ox, ObjBody.refs, ObjBody.fields] at hlt
  marked r hr _ z hz := by obtain rfl := mem_rk hr; simp [rk] at hz
  reservedLive z hz := by obtain rfl := reserved_eq hz; rfl
  disjoint := by simp [sn, rk]
  reservedPrivate z hz := by
    obtain rfl := reserved_eq hz
    exact ⟨fun h => absurd (other_reach h) (by decide), not_reach fun _ h => List.not_mem_nil h⟩
  markedShared z hz := absurd hz (not_marked z)
  pendingEdge := .of_nil rfl fun _ _ => by simp [sn]
  markedHidden z hz := absurd hz (not_marked z)
  callParked := (idle rd).callParked_le _
  callMark := (idle rd).callMark
  callOne := (idle rd).callOne

/-- The state is covered: `m` is reserved, `x` allocated and shared. -/
theorem covered (rd : ByteReader) : (sn rd).g.MarkTodoCovered := by
  intro r hr _ z hz _
  obtain rfl := mem_rk hr
  simp only [rk, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact .inl (List.mem_singleton_self _)
  · exact .inr ⟨ox, rfl, by decide⟩

/-- It is not `MarkTodoOwned`: no reserved object owns an edge to `x`. -/
theorem not_owned (rd : ByteReader) : ¬ (sn rd).g.MarkTodoOwned := by
  intro h
  rcases (h rk (List.mem_singleton_self _) rfl).2 0x200 (by decide) (by decide) with
    h' | ⟨m, hm, o, ho, hlt⟩
  · exact absurd h' (by decide)
  · simp only [rk, List.mem_singleton] at hm; subst hm
    change LeanHeap.ofList l 0x100 = some o at ho
    cases ho; simp [om, ObjBody.refs, ObjBody.fields] at hlt

/-! The drop of `x`: it frees `x`, writing no byte the state keeps. -/

/-- The heap after the drop: `x` freed. -/
def H' : LeanHeap := .ofList [(0x100, om)]

theorem H'_ne {c : Nat} (h1 : c ≠ 0x100) : H' c = none := by
  simp [H', LeanHeap.ofList, List.lookup, beq_false_of_ne h1]

theorem V_ne {c : Nat} (h1 : c ≠ 0x100) (h2 : c ≠ 0x200) : V.heap c = none := by
  simp [V, l, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

theorem del : Deletion V.heap 0x200 [0x200] H' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨ox, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · simp at hcF
  absent := by
    intro c hc
    by_cases h1 : c = 0x100
    · subst h1; cases hc
    · exact H'_ne h1

theorem bytes (rd : ByteReader) : DeletionBytes V.blocks V.heap H' [0x200] rd rd := by
  refine ⟨fun _ _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
  by_cases h1 : c = 0x100
  · subst h1; cases hc; cases hc'; exact absurd rfl hne
  · rw [H'_ne h1] at hc'; cases hc'

def V' : AllocView := { V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ [0x200] }

theorem drop (rd : ByteReader) : DecRef 0x200 V rd (.ok (V', rd)) :=
  ⟨ox, rfl, ⟨[0x200], H', del, rfl, bytes rd⟩⟩

theorem skips : DropSkips V.heap H' 0x200 [] := by
  refine .inr ⟨[0x200], del, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h1 : c = 0x100
  · subst h1; decide
  by_cases h2 : c = 0x200
  · subst h2; decide
  · simp [V, l, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

/-- The only object the drop of `x` can exhaust is `x`. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts V.heap 0x200 c) : c = 0x200 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x200
    · exact e
    have key : ∀ p ∈ l, p.1 ≠ 0x200 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V.heap [0x200] p.1 + single 0x200 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V.heap [0x200] c + single 0x200 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V.heap R c + single 0x200 c := hle
    have := edgesFrom_le_of_sub (H := V.heap) (S := [0x200]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem pre {rd : ByteReader} (hV : V.WF A rd) : DropPreGlobal A (heldOf hl) own [] [] 0x200 V rd := by
  refine ⟨inv, own_le, by decide, DropLedgerOK.nil _ _, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  obtain rfl := exhausts_eq hc
  cases ho
  exact ⟨⟨16, by simp [V]⟩, by unfold Packable; decide, fun _ _ => by simp [ox]⟩

theorem wf : ∃ rd, V.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

/-- The drop, a primitive in its domain. -/
theorem dropPrim {rd : ByteReader} (hV : V.WF A rd) :
    Prim A (single 0x200) (fun _ => 0) (sn rd).g V' rd ([] ++ []) :=
  .decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips

theorem changed {z : Nat} (hz : H' z ≠ V.heap z) : z = 0x200 := by
  by_cases h1 : z = 0x100
  · subst h1; exact absurd rfl hz
  by_cases h2 : z = 0x200
  · exact h2
  · rw [H'_ne h1, V_ne h1 h2] at hz; exact absurd rfl hz

/-- **The ruled form alone is not kept by another thread's step**, at
the premises `OtherStepP.markTodoOwned` takes, with the ruled form in
place of the invariant. The start state `sn rd` satisfies
`DisciplineP Q Pw hf` at `Q = Pw = ⊥` and `hf = 0`; `Discipline` is
that abbreviation, so the start state satisfies exactly the discipline
premise. It also satisfies the ruled form `GState.MarkTodoCovered`. The
drop of `x` by the thread holding it is a step under
`OtherStepP A [] Q Pw hf`, every rule of the rely met; `OtherStep` is
the same abbreviation at `Pw = ⊥`. The step leads to a state of the
discipline that is not covered: `x` is still on the worklist of the
marking in progress, neither reserved nor allocated. The start state is
not `MarkTodoOwned`, so the lemma's own premise excludes it. -/
theorem covered_not_kept {rd : ByteReader} (hV : V.WF A rd) :
    ∃ s', OtherStepP A [] (fun _ => False) (fun _ => False) (fun _ => 0) (single 0x200) (fun _ => 0)
        (sn rd) s' ∧
      DisciplineP (fun _ => False) (fun _ => False) (fun _ => 0) (sn rd) ∧ (sn rd).g.MarkTodoCovered ∧
      ¬ (sn rd).g.MarkTodoOwned ∧
      DisciplineP (fun _ => False) (fun _ => False) (fun _ => 0) s' ∧ ¬ s'.g.MarkTodoCovered := by
  obtain ⟨L', hE⟩ := (dropPrim hV).envPrim inv
  have hmv := (drop rd).rcMove
  let s' : RunState := ⟨⟨V', rd, fun q => heldOf hl q + 0 - single 0x200 q, L', [], [], [], [], [rk], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩
  have hmk : s'.g.marks = [rk] := rfl
  have hcons : ∀ q, single 0x200 q + 0 + 0 + s'.g.markHeld q ≤ (sn rd).g.held q := fun q => by
    rw [markHeld_eq hmk]; have := held_le q
    show single 0x200 q + 0 + 0 + _ ≤ heldOf hl q; rw [show own = single 0x200 by
      funext q; by_cases e : q = 0x200
      · subst e; rfl
      · rw [own, heldOf_x e, single_ne e]] at this; omega
  have hstep : OtherStep A [] (fun _ => False) (fun _ => 0) (single 0x200) (fun _ => 0) (sn rd) s' := by
    refine ⟨.prim hE, hcons, fun q => ?_, rfl, fun z hz => ?_, fun z o' y hz hy => ?_,
      fun _ _ _ _ _ => rfl, hE.gain, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      hE.staleRule, fun z hz hch => ?_, fun z hz' hz => absurd hz' (by
        intro h'; exact hz (by obtain ⟨r, hr, hzr⟩ := h'; exact ⟨r, hr, hzr⟩)),
      fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
      GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
    · rw [GState.pendHeld_nil rfl]
      exact Nat.le_trans (by
        have := hcons q
        have h0 : (sn rd).g.L.count (.incPending q) = 0 := rfl
        have h1 : (sn rd).mine q = 0 := rfl
        omega) (Nat.le_add_right _ _)
    · rcases hz with hz | hz
      · rcases hz with hz | hz
        · obtain rfl := changed hz
          exact .inr (.inl (.root (.inl (by
            rw [GState.parkedHeld, markHeld_eq rfl, GState.pendHeld_nil rfl]
            show 0 + 0 + (heldOf [(0x100, 1)] 0x200 + 0) + List.count _ [] < heldOf hl 0x200
            decide))))
        · exact absurd hz (GState.not_byteChanged rfl z)
      · exact absurd hz (Nat.lt_irrefl 0)
    · -- a drop stores nothing
      cases hz0 : V.heap z with
      | none => rw [hmv.1 z hz0 id] at hz; cases hz
      | some o =>
        rw [show (sn rd).g.V.heap z = V.heap z from rfl, hz0] at hy
        rw [(hmv.2.2 z o o' hz0 hz).1] at hy
        exact absurd hy (Nat.lt_irrefl _)
    · -- `m` is kept: its entry, its bytes, its `stale` entries, off the deletion list
      obtain rfl := reserved_eq hz
      exfalso
      rcases hch with (hch | hch) | ⟨w, hw⟩ | ⟨hD, -⟩
      · exact hch rfl
      · exact GState.not_byteChanged rfl _ hch
      · exact hw ((hE.1.ledger (R := fun _ => False)).stale (y := 0x100) rfl w)
      · exact List.not_mem_nil hD
  refine ⟨s', hstep, discipline rd, covered rd, not_owned rd,
    (hstep.discipline (discipline rd)).2.1, fun h => ?_⟩
  rcases h rk (List.mem_singleton_self _) rfl 0x200 (by decide) (by decide) with h' | ⟨o, ho, -⟩
  · exact absurd h' (by decide)
  · exact absurd ho (by rw [show s'.g.V.heap 0x200 = H' 0x200 from rfl, H'_ne (by decide)]; simp)

/-- **`OtherStepP.markTodoOwned` with the ruled form in place of the
invariant is false**: its premise set (a step under `OtherStepP`, from a
state of `DisciplineP` with the ruled form) does not give the ruled form
after the step. The heap is laid out by some reader, so the
counterexample is not vacuous. -/
example : ¬ ∀ {c p : Nat → Nat} {s s' : RunState},
    OtherStepP A [] (fun _ => False) (fun _ => False) (fun _ => 0) c p s s' →
    DisciplineP (fun _ => False) (fun _ => False) (fun _ => 0) s →
    s.g.MarkTodoCovered → s'.g.MarkTodoCovered := by
  intro hall
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨s', h, hd, hc, -, -, hn⟩ := covered_not_kept hV
  exact hn (hall h hd hc)

end BareDrop

/-! ## Draft (a) is not kept: an iteration's push -/

namespace DraftA

open LeanObjectModelTests.Mark (V l hl wf)
open LeanObjectModelTests.MarkSplit (op op_at rp0 tp1 sp0 Vp1)

private abbrev Q : Nat → Prop := fun _ => False

/-- **Draft (a)** of the invariant: every object word on the worklist of
a record not failed is reserved by it, or allocated and shared with an
owning slot in an object the record marked. -/
def Holds (g : GState) : Prop :=
  ∀ r ∈ g.marks, r.failed = false → ∀ x ∈ r.todo, ¬ IsScalar x →
    x ∈ r.res ∨ ((∃ o, g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧
      ∃ m ∈ r.done, g.OwnsEdge m x)

/-- The pause's record (`MarkSplit.rp0`), reserving the parent `R` alone. -/
def rq0 : Marking := { rp0 with res := [0x100] }

def rq1 : Marking := { rq0 with todo := tp1.todo, cap := tp1.cap, reqs := tp1.reqs, done := tp1.done }

def sq1 (rd : ByteReader) : GState := { sp0 rd with marks := [rq0] }

def sq2 (rd' : ByteReader) : GState :=
  ⟨Vp1, rd', heldOf hl, [] ++ markResetLedger V.heap [0x100, 0x200, 0x300] (heldOf hl) [] [0x100],
    [], [], [], [], [rq1], []⟩

/-- `C` is single-threaded, before and after the iteration. -/
theorem C_unshared {o : Obj} (h : V.heap 0x200 = some o ∨ Vp1.heap 0x200 = some o) :
    isUnshared o.1.rc = true := by
  rcases h with h | h
  · have hc : (V.heap 0x200).map (·.1.rc) = some 1 := by decide
    rw [h] at hc; simp only [Option.map_some, Option.some.injEq] at hc; rw [hc]; decide
  · have hc : (Vp1.heap 0x200).map (·.1.rc) = some 1 := by decide
    rw [h] at hc; simp only [Option.map_some, Option.some.injEq] at hc; rw [hc]; decide

/-- **Draft (a) is not kept by a split marking's iteration**: from a
state with draft (a), the iteration that marks `R` pushes `C`, unshared
and outside the reservation; after it neither draft (a) nor the ruled
form holds. The state before it is not `MarkTodoOwned`: `R` owns an edge
to `C` outside the reservation, which is not shared. -/
theorem not_kept : ∃ rd rd', Holds (sq1 rd) ∧ MarkSplit A Q (sq1 rd) (sq2 rd') ∧
    ¬ Holds (sq2 rd') ∧ ¬ (sq2 rd').MarkTodoCovered ∧ ¬ (sq1 rd).MarkTodoOwned := by
  obtain ⟨rd, hV⟩ := wf
  obtain ⟨rd', hw⟩ := markWrites_exists V rd markMtRc (M := [0x100]) (by decide)
  have hS : Support V.heap [0x100, 0x200, 0x300] := ⟨by decide, fun a ha => lookup_isSome_mem (l := l) ha⟩
  have hst : MarkStep isUnshared markMtRc (rq0.walk (sq1 rd).V.heap) tp1 :=
    .mark (x := 0x100) (rest := []) (o := op) rfl (by decide) op_at (by decide)
  have h12 : MarkSplit A Q (sq1 rd) (sq2 rd') :=
    .step (i := 0) rfl rfl rfl hst (fun _ => ⟨List.not_mem_nil, hV.countWordAt op_at⟩)
      (fun y hy => by
        have : tp1.done.drop rq0.done.length = [0x100] := by decide
        rw [this, List.mem_singleton] at hy
        subst hy
        exact ⟨by decide, id, fun o ho => ⟨hV.1.objAt ho, fun _ => rfl⟩⟩)
      hS hw rfl rfl rfl rfl rfl rfl rfl rfl
  have hC : 0x200 ∈ rq1.todo := by decide
  refine ⟨rd, rd', fun r hr _ x hx _ => ?_, h12, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [sq1, sp0, List.mem_singleton] at hr; subst hr
    have : x = 0x100 := by simpa [rq0, rp0] using hx
    subst this; exact .inl (by decide)
  · rcases h rq1 (List.mem_singleton_self _) rfl 0x200 hC (by decide) with h' | ⟨⟨o, ho, hu⟩, -⟩
    · exact absurd h' (by decide)
    · rw [C_unshared (.inr ho)] at hu; cases hu
  · rcases h rq1 (List.mem_singleton_self _) rfl 0x200 hC (by decide) with h' | ⟨o, ho, hu⟩
    · exact absurd h' (by decide)
    · rw [C_unshared (.inr ho)] at hu; cases hu
  · obtain ⟨o, ho, hu⟩ := (h rq0 (List.mem_singleton_self _) rfl).1 0x100 (by decide) 0x200
      ⟨op, op_at, by
        show List.count (InFlight.stale 0x100 0x200) [] + List.count (InFlight.edgeInc 0x100 0x200) [] <
          List.count 0x200 op.2.refs
        decide⟩ (by decide)
    rw [C_unshared (.inl ho)] at hu; cases hu

end DraftA

end LeanObjectModelTests.MarkTodo
