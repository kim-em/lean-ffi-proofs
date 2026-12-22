/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnApply
import LeanObjectModelTests.RelyRC
import LeanObjectModelTests.Closure
import LeanObjectModelTests.PendingEdge

/-!
# The owned footprint's premises, derived for a run of the call's own steps

Non-vacuity of `OwnedFootprint.lean`'s derived forms (`GRun.ownedKept`,
`GRun.stale_owned`, `GRun.valueAt_owned_run`, `GRun.interleaved_rely`), on
`OwnApply`'s resumed-drop fixture with a protected object the caller
holds beside it: the box of `7` at 0x80, multi-threaded at count `-1`,
the caller's one reference, protected (`Q`). `apply_oversat` of the
closure `mC` (count `-2`, the call's reference and another thread's) to
two scalars nests a callee frame's run (`OverCall.composeRun`), and
inside it, in the contract's own segment, the other thread releases its
reference (`OtherStep`, the count to `-1`); the drop after the call
frees `mC`. (A composition with another thread's step, not a run
witnessing the identity's contract outcome: the release changes the
view, which `idSpec` keeps.) Over that run, with
nothing assumed of the other threads nor of the reader:
- the shapes of the box's owned footprint are kept, no `stale` entry
  from it is on the ledger, and its footprint is clean at both ends;
- the box is read as `7` through the run's own bytes at the end, while
  `mC`, which the call held, is freed;
- the run projects onto a heap-level run of `Rely` steps on `Q`.

And on a second fixture, a whole `lean_apply_2` (`ApplyAux.nestRun`,
every `ApplyDom` domain discharged): a protected `some` constructor the
caller holds, its field a box the caller holds no reference to, is read
as `some 7` through the application's output bytes
(`ApplyAux.valueAt_kept`); over the application's run its footprint, an
edge in it, is clean at the end and its owned footprint unchanged, and
the field is read as `7` (`GRun.valueAt_field_run`).

And on `PendingEdge`'s run (`GRun.callMut`'s), where the call updates in
place a ref the caller lends it: the held box, protected by the call's
own steps, is kept and read as `7` through the run's bytes.
-/

namespace LeanObjectModelTests.OwnedRuns

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnApply LeanObjectModelTests.OwnNest

private abbrev A : AddrProfile := .aarch64_va48

/-- A run whose own steps protect what the other threads' steps do. -/
theorem qid {Q : Nat → Prop} : ∀ a, Q a → Q a := fun _ h => h

theorem qnone {Q : Nat → Prop} {hf : Nat → Nat} : ∀ a, Q a → ¬ Q a → 0 < hf a :=
  fun _ h h' => absurd h h'

/-- The box of `7` at 0x80, multi-threaded, one reference. -/
def bx : Obj := RelyRC.box (-1)

def nl : List (Nat × Obj) := [(0x40, mC), (0x80, bx)]

def nV : AllocView := ⟨.ofList nl, [], [(0x40, 24)]⟩

def nrd : ByteReader := readerOf nl

def nheld : Nat → Nat := heldOf [(0x40, 2), (0x80, 1)]

/-- The protected objects: the box. -/
def nQ : Nat → Prop := fun q => q = 0x80

/-- The caller holds the box. -/
def nhf : Nat → Nat := heldOf [(0x80, 1)]

def ns : RunState := ⟨⟨nV, nrd, nheld, [], [], [], [], [], [], []⟩, mmine, fun _ => False, fun _ => False⟩

theorem nwf : nV.WF A nrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ nV.blocks, ((LeanHeap.ofList nl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ nl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList nl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [nV] at hq

theorem nV_only {c : Nat} {o : Obj} (h : nV.heap c = some o) :
    (c = 0x40 ∧ o = mC) ∨ (c = 0x80 ∧ o = bx) := by
  have := mem_of_lookup h
  simp only [nl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact this

theorem heldOf2 (q : Nat) : q ≠ 0x40 → q ≠ 0x80 → nheld q = 0 ∧ mmine q = 0 ∧ nhf q = 0 := by
  intro h1 h2
  have e1 : (q == 0x40) = false := beq_false_of_ne h1
  have e2 : (q == 0x80) = false := beq_false_of_ne h2
  simp [nheld, mmine, nhf, heldOf, List.lookup, e1, e2]

/-- The box is retained by the caller's reference. -/
theorem retained_80 : StableReach nhf ns.g 0x80 := OwnedReach.root (by decide)

theorem ndisc : Discipline nQ nhf ns where
  inv := show GlobalInv nV nheld [] [] from
    ⟨globalCount_of_check (l := nl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mmine q + nhf q ≤ nheld q
    by_cases e : q = 0x40
    · subst e; decide
    by_cases e' : q = 0x80
    · subst e'; decide
    obtain ⟨h1, h2, h3⟩ := heldOf2 q e e'
    omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mmine q + nhf q ≤ nheld q
    by_cases e : q = 0x40
    · subst e; decide
    by_cases e' : q = 0x80
    · subst e'; decide
    obtain ⟨h1, h2, h3⟩ := heldOf2 q e e'
    omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present q hq := by cases hq; decide
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained a _ hq _ _ := by cases hq; exact retained_80
  owned a o hq ho hpos := by
    cases hq
    have : o = bx := by
      have := nV_only ho
      rcases this with ⟨h, -⟩ | ⟨-, h⟩
      · cases h
      · exact h
    subst this; exact absurd hpos (by decide)
  staleSource _ _ h := absurd h (by simp [ns])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [ns]) fun _ _ => by simp [ns]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem nlaid : ns.Laid A nhf := nwf.laid.laidOff

theorem ntoks : ns.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ns, nV] at hb

theorem nOverCall : OverCall false 0x40 mHdr 0x1000 1 [] 24 ns.g.V ns.g.rd nV nrd := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show mHdr.rc ≠ 1 by decide)]
  have e : (ObjBody.closure 0x1000 1 []).refs = [] := by decide
  rw [e]
  exact ⟨nil_view nV, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩

/-- After the other thread's release: `mC` at `-1`, on the bytes. -/
def nV₁ : AllocView := { nV with heap := nV.heap.setRc 0x40 (-1) }

def nrd₁ : ByteReader := writeBytes nrd 0x40 (rcBytes (-1))

theorem nV₁_at : nV₁.heap 0x40 = some mC₁ := by decide

theorem nV₁_80 : nV₁.heap 0x80 = some bx := by decide

theorem nV₁_only {c : Nat} {o : Obj} (h : nV₁.heap c = some o) : c = 0x40 ∨ (c = 0x80 ∧ o = bx) := by
  by_cases e : c = 0x40
  · exact .inl e
  · simp only [nV₁, LeanHeap.setRc, e, ↓reduceIte] at h
    rcases nV_only h with ⟨h, -⟩ | h
    · exact absurd h e
    · exact .inr h

theorem nrel : DecRefLive 0x40 nV nrd (.ok (nV₁, nrd₁)) :=
  ⟨mC, -1, rfl, by decide, mC, rfl, rfl,
    fun x hx => writeBytes_writesOnly nrd 0x40 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

/-- After the drop: the box alone; `mC`'s block gone. -/
def nH₃ : LeanHeap := .ofList [(0x80, bx)]

def nV₃ : AllocView := { nV₁ with heap := nH₃, blocks := nV₁.blocks.filter fun b => b.1 ∉ [0x40] }

theorem ndel : Deletion nV₁.heap 0x40 [0x40] nH₃ where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨mC₁, nV₁_at, ?_⟩
    simp [edgesFrom, mC₁]; decide
  freed c hc := by simp only [List.mem_singleton] at hc; subst hc; decide
  survivors c o hc hcF := by
    rcases nV₁_only hc with rfl | ⟨rfl, rfl⟩
    · simp at hcF
    · exact ⟨bx.1.rc, by decide, by decide⟩
  absent c hc := by
    by_cases e : c = 0x80
    · subst e; rw [nV₁_80] at hc; cases hc
    · have e' : (c == 0x80) = false := beq_false_of_ne e
      simp [nH₃, LeanHeap.ofList, List.lookup, e']

theorem ndrop : DecRef 0x40 nV₁ nrd₁ (.ok (nV₃, nrd₁)) :=
  ⟨mC₁, nV₁_at, by
    show ∃ F H', Deletion nV₁.heap 0x40 F H' ∧ _ ∧ _
    refine ⟨[0x40], nH₃, ndel, rfl, fun _ _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    rcases nV₁_only hc with rfl | ⟨rfl, rfl⟩
    · simp [nH₃, LeanHeap.ofList, List.lookup] at hc'
    · have : o' = bx := by
        have h' : nH₃ 0x80 = some o' := hc'
        simp [nH₃, LeanHeap.ofList, List.lookup] at h'; exact h'.symm
      exact absurd (congrArg (·.1.rc) this) hne⟩

/-- **The run**: `apply_oversat` of `mC`, the identity's run nested,
another thread releasing its reference to `mC` inside it; the drop after
the call frees `mC`. -/
theorem nrun : ∃ (c p : Nat → Nat) (σ₃ : RunState),
    GRun (OwnStep A [] nQ nhf) (OtherStep A [] nQ nhf) c p ns σ₃ ∧ σ₃.g.V = nV₃ ∧ σ₃.g.rd = nrd₁ := by
  obtain ⟨s₁, hOE, hV, hrd, hm, hheld, hL, hmk₁, -, -, -, -, ht₁, -, hdc, hlc, hk⟩ :=
    OverCall.composeRun (A := A) (Q := nQ) (hf := nhf) (k := 1) (args := [box 0, box 3]) ns
      nOverCall rfl ndisc (fun _ h => h) (fun _ h h' => absurd h h') nlaid ntoks (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_scalars]
        simp only [ns, mmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e])
      (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ _ h => by simp [ObjBody.refs, ObjBody.fields] at h)
      (fun h => nomatch h) (fun _ _ h => by cases h)
  obtain ⟨K, hLK, hK⟩ := hL rfl
  have hp₁ : s₁.g.pend = [] := by obtain ⟨-, _, _, _, _, _, e⟩ := hOE; rw [e]; rfl
  have hi₁ : s₁.g.L.count (.incPending 0x40) = 0 := by
    rw [hLK, List.count_append, show ns.g.L = [] from rfl, List.count_nil, Nat.zero_add]
    exact List.count_eq_zero.mpr fun hx => by obtain ⟨⟨c, e | e⟩, -⟩ := hK _ hx <;> cases e
  let a : Nat → Nat := argRefs ([] ++ [box 0, box 3].take 1)
  have ha : ∀ q, a q = 0 := fun q => by simp only [a, List.nil_append]; exact argRefs_take q
  have hm40 : s₁.mine 0x40 = 1 := by rw [hm]; decide
  have hh40 : s₁.g.held 0x40 = 2 := by rw [hheld]; decide
  have hκV : (s₁.callee a).g.V = nV := hV
  have hκrd : (s₁.callee a).g.rd = nrd := hrd
  have hstep := OtherStep.releaseLive (Ψ := [(nQ, nhf)]) (A := A) (s := s₁.callee a) hdc hlc ht₁ (a := 0x40) (o := mC)
    (rc' := -1)
    (by show a 0x40 + (nhf 0x40 + (s₁.mine 0x40 - a 0x40)) + s₁.g.markHeld 0x40 +
          s₁.g.pendHeld 0x40 + s₁.g.L.count (.incPending 0x40) < s₁.g.held 0x40
        rw [GState.markHeld_nil (by rw [hmk₁]; rfl), GState.pendHeld_nil hp₁, hi₁, ha, hm40, hh40]
        decide)
    (GState.not_reserved_nil (by show s₁.g.marks = []; rw [hmk₁]; rfl) _)
    (by rw [hκV]; rfl) (by decide) (by decide)
    (.inl (by show 0 < a 0x40 + (nhf 0x40 + (s₁.mine 0x40 - a 0x40)); rw [ha, hm40]; decide))
    (by rw [hκV, hκrd]; exact nrel)
  have hite : (if (rawCount mC.1.rc).isSome ∧ (-1 : Int) = mC.1.rc then [InFlight.skippedDrop 0x40]
      else []) = [] := by decide
  rw [hite, List.append_nil] at hstep
  obtain ⟨σ₃, -, hV₃, hrd₃, -, -, -, hrun⟩ := hk (GRun.env hstep (.done _))
    (GState.callIdle_nil (show s₁.g.marks = [] by rw [hmk₁]; rfl))
    (by
      show OverReturn false 0x40 mHdr 24 nrd nV₁ nrd₁ nV₃ nrd₁
      unfold OverReturn
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [iteF (show mHdr.rc ≠ 1 by decide)]
      exact ndrop)
    (fun _ _ => by
      refine ⟨fun x hx c _ _ => ?_, fun c _ oc hoc => ?_, fun b ob hb _ hob => ?_⟩
      · have hx' : x ∈ K := by
          have : x ∈ s₁.g.L := hx
          rw [hLK] at this; simpa [ns] using this
        obtain ⟨-, o, ho, hu, -⟩ := hK x hx'
        rcases nV_only ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hu (by decide)
      · obtain rfl := DropExhausts.eq_of_refs_nil (oa := mC₁) nV₁_at (by decide) ‹_›
        rw [nV₁_at] at hoc; cases hoc
        exact ⟨by simp [AllocBacked, mC₁, nV₁, nV, Obj.extent]; decide, fun h => absurd rfl h⟩
      · exact absurd (DropExhausts.eq_of_refs_nil (oa := mC₁) nV₁_at (by decide) ‹_›) hb)
  exact ⟨_, _, σ₃, hrun.of_above, hV₃, hrd₃⟩

/-- The box's footprint is the box. -/
theorem n_foot {H : LeanHeap} (hH : ∀ o, H 0x80 = some o → o.2.refs = []) {y : Nat}
    (h : Footprint H 0x80 y) : y = 0x80 := by
  induction h with
  | root h => exact h.1
  | @edge b c o _ ho hm ih => subst ih; rw [hH o ho] at hm; cases hm

theorem n_footQ {y : Nat} (h : Footprint ns.g.V.heap 0x80 y) : nQ y :=
  n_foot (fun o ho => by rw [show ns.g.V.heap 0x80 = some bx by decide] at ho; cases ho; rfl) h

theorem n_boxed : LeanRepr.boxed ns.g.V.heap (7 : UInt64) 0x80 :=
  ⟨by decide, bx.1, rfl, rfl, rfl⟩

/-- **The owned footprint's premises, derived, with another thread's
step inside the contract's segment**: over `nrun`, the box's owned
footprint keeps its shapes, no `stale` entry from it is on the ledger at
the end, its footprint is clean there and its owned footprint the one
at entry (`GRun.ownedKept`, no `henv`); the later ledger's bound holds
(`GRun.stale_owned`, the `hs` of the frame bridges); the box is read as
`7` through the run's own bytes at the end (`GRun.valueAt_owned_run`, no
publication premise), while `mC`, which the call held, is freed and its
block gone; and the run is, on heaps, a run of `Rely` steps on `Q`
(`GRun.interleaved_rely`). -/
example : ∃ (c p : Nat → Nat) (σ₃ : RunState),
    GRun (OwnStep A [] nQ nhf) (OtherStep A [] nQ nhf) c p ns σ₃ ∧
      (∀ a, OwnedFootprint ns.g.V.heap ns.g.L 0x80 a → SameShape ns.g.V.heap σ₃.g.V.heap a) ∧
      (∀ y x, OwnedFootprint ns.g.V.heap ns.g.L 0x80 y → σ₃.g.L.count (.stale y x) = 0) ∧
      FootClean σ₃.g.V.heap σ₃.g.L 0x80 ∧
      (∀ y x, OwnedFootprint ns.g.V.heap ns.g.L 0x80 y →
        σ₃.g.L.count (.stale y x) ≤ ns.g.L.count (.stale y x)) ∧
      ValueAt A σ₃.g.rd 0x80 (7 : UInt64) ∧ LeanRepr.boxed σ₃.g.V.heap (7 : UInt64) 0x80 ∧
      σ₃.g.V.heap 0x40 = none ∧ σ₃.g.V.blocks = [] ∧
      Interleaved (Rely nQ nhf) (Rely nQ nhf) ns.g.V.heap σ₃.g.V.heap := by
  obtain ⟨c, p, σ₃, hrun, hV, -⟩ := nrun
  have hw : ¬ IsScalar 0x80 → 0 < nhf 0x80 := fun _ => by decide
  obtain ⟨h1, h2, -, h4, -⟩ := hrun.ownedKept ndisc qid qnone hw (fun _ => n_footQ)
  obtain ⟨hv, hb, -⟩ := hrun.valueAt_owned_run ndisc qid qnone nlaid hw (fun _ => n_footQ) n_boxed
  refine ⟨c, p, σ₃, hrun, h1, fun y x hy => (h2 y x hy).1, h4,
    hrun.stale_owned ndisc qid qnone hw (fun _ => n_footQ), hv, hb, by rw [hV]; decide, by rw [hV]; decide,
    hrun.interleaved_rely ndisc qid qnone⟩

/-- **`Interleaved.valueAt_on`'s step premises, derived**: the heap-level
read of the box at the end of `nrun`, through a reader safely published
on it (here the run's own bytes, `GRun.safelyPublished_run`). -/
example : ∃ (c p : Nat → Nat) (σ₃ : RunState),
    GRun (OwnStep A [] nQ nhf) (OtherStep A [] nQ nhf) c p ns σ₃ ∧
      ValueAt A σ₃.g.rd 0x80 (7 : UInt64) := by
  obtain ⟨c, p, σ₃, hrun, -, -⟩ := nrun
  have hpub := hrun.safelyPublished_run ndisc nlaid (w := 0x80) fun _ => .of_held (by decide)
  exact ⟨c, p, σ₃, hrun, (hrun.valueAt_interleaved ndisc qid qnone (fun _ => n_footQ) n_boxed hpub).1⟩

/-! ## A whole `lean_apply_n`, a held parent and its field

`ApplyAux.valueAt_kept` and `GRun.valueAt_field_run` on a second
fixture: the exclusive identity closure `eC` (`OwnNest`'s) the call
holds, and a protected `some` constructor at 0x80 the caller holds, its
one field the box of `7` at 0xC0 (multi-threaded, its one reference the
parent's slot, no direct reference of the caller's). `lean_apply_2(eC,
box 0, box 3)` runs `apply_oversat` (`eC` retired and freed) and applies
the scalar result to the rest. -/

def par : Obj := (⟨-1, 16, 1, 1⟩, .ctor [0xC0] [])

def el : List (Nat × Obj) := [(0x40, OwnNest.eC), (0x80, par), (0xC0, bx)]

def eV : AllocView := ⟨.ofList el, [], [(0x40, 24)]⟩

def erd : ByteReader := readerOf el

def eheld : Nat → Nat := heldOf [(0x40, 1), (0x80, 1)]

def emine : Nat → Nat := heldOf [(0x40, 1)]

def eQ : Nat → Prop := fun q => q = 0x80 ∨ q = 0xC0

def ehf : Nat → Nat := heldOf [(0x80, 1)]

def es : RunState := ⟨⟨eV, erd, eheld, [], [], [], [], [], [], []⟩, emine, fun _ => False, fun _ => False⟩

theorem ewf : eV.WF A erd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ eV.blocks, ((LeanHeap.ofList el b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ el, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList el b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [eV] at hq

theorem eV_only {c : Nat} {o : Obj} (h : eV.heap c = some o) :
    (c = 0x40 ∧ o = OwnNest.eC) ∨ (c = 0x80 ∧ o = par) ∨ (c = 0xC0 ∧ o = bx) := by
  have := mem_of_lookup h
  simp only [el, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact this

theorem e_retained : ∀ a, eQ a → StableReach ehf es.g a := by
  have h80 : StableReach ehf es.g 0x80 := OwnedReach.root (by decide)
  rintro a (rfl | rfl)
  · exact h80
  · exact .edge h80 (LeanHeap.stable_eq_some (o := par) rfl) (by decide) trivial

theorem edisc : Discipline eQ ehf es where
  inv := show GlobalInv eV eheld [] [] from
    ⟨globalCount_of_check (l := el) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show emine q + ehf q ≤ eheld q
    by_cases e : q = 0x40
    · subst e; decide
    by_cases e' : q = 0x80
    · subst e'; decide
    have e1 : (q == 0x40) = false := beq_false_of_ne e
    have e2 : (q == 0x80) = false := beq_false_of_ne e'
    simp [emine, ehf, eheld, heldOf, List.lookup, e1, e2]
  committed := RunState.committed_of_nil rfl fun q => by
    show emine q + ehf q ≤ eheld q
    by_cases e : q = 0x40
    · subst e; decide
    by_cases e' : q = 0x80
    · subst e'; decide
    have e1 : (q == 0x40) = false := beq_false_of_ne e
    have e2 : (q == 0x80) = false := beq_false_of_ne e'
    simp [emine, ehf, eheld, heldOf, List.lookup, e1, e2]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present q hq := by rcases hq with rfl | rfl <;> decide
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained a _ hq _ _ := e_retained a hq
  owned a o hq ho hpos := by
    rcases eV_only ho with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rcases hq with h | h <;> cases h
    all_goals exact absurd hpos (by decide)
  staleSource _ _ h := absurd h (by simp [es])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [es]) fun _ _ => by simp [es]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem elaid : es.Laid A ehf := ewf.laid.laidOff

theorem etoks : es.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [es, eV] at hb

theorem eOverCall' :
    OverCall false 0x40 OwnNest.eHdr 0x1000 1 [] 24 es.g.V es.g.rd (eV.retire 0x40 24) erd := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteT (show OwnNest.eHdr.rc = 1 from rfl)]
  exact ⟨by decide, by decide, rfl, rfl⟩

def eV₃ : AllocView :=
  { eV.retire 0x40 24 with pending := (eV.retire 0x40 24).pending.erase (0x40, 24) }

theorem eOverReturn' : OverReturn false 0x40 OwnNest.eHdr 24 erd (eV.retire 0x40 24) erd eV₃ erd := by
  unfold OverReturn
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteT (show OwnNest.eHdr.rc = 1 from rfl)]
  exact ⟨by simp [AllocView.retire, eV], fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem eApply' (E : RuntimeEnv A) :
    ApplyAux idSpecs E 3 0x40 [box 0, box 3] eV erd (.ok (box 0, eV₃, erd)) := by
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  refine ⟨OwnNest.eHdr, 0x1000, 1, [], rfl, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨idSpec, rfl, 24, eV.retire 0x40 24, erd, eOverCall', trivial,
    .inr ⟨box 0, eV.retire 0x40 24, erd, eV₃, erd, ⟨⟨[], none⟩, rfl, rfl, rfl, rfl⟩, eOverReturn', ?_⟩⟩
  rw [iteT (box_isScalar 0)]
  refine ⟨rfl, ?_⟩
  first | trivial | (simp [DecEach, box_isScalar]) | exact ⟨rfl, rfl⟩

theorem e_notQ40 (h : eQ 0x40) : False := by rcases h with h | h <;> cases h

theorem eDom (E : RuntimeEnv A) : ApplyDom A [] eQ eQ ehf idSpecs E (fun _ _ => True) 3 es 0x40 [box 0, box 3] := by
  simp only [ApplyDom]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show es.g.V.heap 0x40 = some OwnNest.eC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨fun _ h => e_notQ40 h,
    fun _ => ⟨StaleOnly.nil _, fun h => nomatch h⟩, fun h => absurd rfl h, ?_⟩
  refine ⟨fun h => (nomatch h), fun _ h => absurd rfl h, fun spec hS n V₀ rd₀ _ s₁ _ => ?_⟩
  simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine OwnApply.idLifts (by decide) ⟨fun _ h => absurd rfl h, fun V₃' rd₃' _ τ _ => ?_⟩ V₀ rd₀
  rw [iteT (box_isScalar 0)]
  refine ⟨?_, fun _ _ _ _ _ => trivial⟩
  show DecEachDom A eQ ehf τ [box 3]
  simp only [DecEachDom]
  rw [iteT (box_isScalar 3)]
  trivial

theorem eHargs (q : Nat) : argRefs [0x40, box 0, box 3] q ≤ es.mine q := by
  rw [argRefs_cons_obj (by decide), argRefs_scalars]
  by_cases e : q = 0x40
  · subst e; decide
  · simp [single, e]

/-- The parent's footprint: itself and its field. -/
theorem e_foot {y : Nat} (h : Footprint es.g.V.heap 0x80 y) : y = 0x80 ∨ y = 0xC0 := by
  induction h with
  | root h => exact .inl h.1
  | @edge b c o hb ho hm ih =>
    rcases ih with rfl | rfl
    · rw [show es.g.V.heap 0x80 = some par by decide] at ho; cases ho
      simp [par, ObjBody.refs, ObjBody.fields] at hm; exact .inr hm.1
    · rw [show es.g.V.heap 0xC0 = some bx by decide] at ho; cases ho
      simp [bx, RelyRC.box, ObjBody.refs, ObjBody.fields] at hm

theorem e_footQ {y : Nat} (h : Footprint es.g.V.heap 0x80 y) : eQ y := e_foot h

theorem e_foot_C {y : Nat} (h : Footprint es.g.V.heap 0xC0 y) : y = 0xC0 := by
  induction h with
  | root h => exact h.1
  | @edge b c o _ ho hm ih =>
    subst ih
    rw [show es.g.V.heap 0xC0 = some bx by decide] at ho; cases ho
    simp [bx, RelyRC.box, ObjBody.refs, ObjBody.fields] at hm

theorem e_boxedC : LeanRepr.boxed es.g.V.heap (7 : UInt64) 0xC0 := ⟨by decide, bx.1, rfl, rfl, rfl⟩

theorem e_boxed : LeanRepr.boxed es.g.V.heap (some (7 : UInt64)) 0x80 :=
  ⟨0xC0, ⟨by decide, par.1, rfl, rfl, rfl⟩, e_boxedC⟩

/-- **A whole application keeps a value the caller holds, read through
its own output bytes** (`ApplyAux.valueAt_kept`): `some 7` at 0x80, its
field the box at 0xC0, after `lean_apply_2(eC, box 0, box 3)` has freed
`eC`, read through `erd`, the application's output bytes, with no
publication premise. And over the application's run
(`ApplyAux.nestRun`): the parent's footprint, which has an edge, is
clean at the end, its owned footprint the one at entry (0xC0 in it), and
the field, which the caller holds no reference to, is read as `7` at the
end through the run's bytes (`GRun.valueAt_field_run`). -/
example (E : RuntimeEnv A) :
    ValueAt A erd 0x80 (some (7 : UInt64)) ∧ LeanRepr.boxed eV₃.heap (some (7 : UInt64)) 0x80 ∧
      eV₃.heap 0x40 = none ∧
      ∃ (c p : Nat → Nat) (u : RunState), GRun (OwnStep A [] eQ ehf) (OtherStep A [] eQ ehf) c p es u ∧
        u.g.V = eV₃ ∧ u.g.rd = erd ∧ FootClean u.g.V.heap u.g.L 0x80 ∧ OwnedFootprint u.g.V.heap u.g.L 0x80 0xC0 ∧
        ValueAt A u.g.rd 0xC0 (7 : UInt64) := by
  have hw : ¬ IsScalar 0x80 → 0 < ehf 0x80 := fun _ => by decide
  obtain ⟨h1, h2, -⟩ := ApplyAux.valueAt_kept (eApply' E) (fun _ h => h) (fun _ h h' => absurd h h') (eDom E) edisc elaid etoks
    (GState.callIdle_nil rfl) eHargs hw
    (fun _ => e_footQ) e_boxed
  refine ⟨h1, h2, by decide, ?_⟩
  obtain ⟨c, p, u, hrun, huV, hurd, -, -⟩ := ApplyAux.nestRun (fun _ h => h) (fun _ h h' => absurd h h') 3 es (eApply' E) (eDom E) edisc elaid etoks
    (GState.callIdle_nil rfl) eHargs
  replace hrun := hrun.of_above
  obtain ⟨-, -, -, hcl, hown⟩ := hrun.ownedKept edisc qid qnone hw (fun _ => e_footQ)
  have hC₀ : OwnedFootprint es.g.V.heap es.g.L 0x80 0xC0 :=
    .edge (OwnedFootprint.root (by decide)) (o := par) rfl (by decide) trivial
  obtain ⟨hv, -⟩ := hrun.valueAt_field_run edisc qid qnone elaid hw (fun _ => e_footQ)
    (fun a ha => by rw [e_foot_C ha]; exact hC₀) e_boxedC
  exact ⟨c, p, u, hrun, huV, hurd, hcl, (hown 0xC0).mpr hC₀, hv⟩

/-! ## A run whose own step updates in place what the caller lends

`PendingEdge`'s run (`GRun.callMut`'s): another thread rewrites its own
box in place, then the call sets the single-threaded ref the caller
lends it (`OwnStepM.update`, outside the own steps' `Q₀`), while the
multi-threaded box the caller holds (`Q₀`) has an increment pending for
another thread's written edge. The box's owned footprint keeps its
shapes and is clean, no `stale` entry from it, and it is read as `7`
through the run's own bytes at the end, while the ref, protected by the
other threads' steps (`Q`) but not by the call's, changed in place (no
`Rely` step on it). -/

theorem pV₀_wf : PendingEdge.V₀.WF A (readerOf PendingEdge.l) := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ PendingEdge.V₀.blocks,
      ((LeanHeap.ofList PendingEdge.l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ PendingEdge.l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
        ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList PendingEdge.l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [PendingEdge.V₀] at hq

theorem p_laid : PendingEdge.s₀.Laid A PendingEdge.hf := pV₀_wf.laid.laidOff

theorem p_hM : ∀ a, PendingEdge.Q a → ¬ PendingEdge.Q₀ a → 0 < PendingEdge.hf a := fun a hq hq₀ => by
  rcases hq with rfl | rfl
  · exact absurd rfl hq₀
  · decide

theorem p_foot {y : Nat} (h : Footprint PendingEdge.s₀.g.V.heap 0x40 y) : PendingEdge.Q₀ y := by
  induction h with
  | root h => exact h.1
  | @edge b c o _ ho hm ih =>
    subst ih
    rw [show PendingEdge.s₀.g.V.heap 0x40 = some (RelySteps.box (-2)) by decide] at ho; cases ho
    simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hm

theorem p_boxed : LeanRepr.boxed PendingEdge.s₀.g.V.heap (7 : UInt64) 0x40 :=
  ⟨by decide, (RelySteps.box (-2)).1, rfl, rfl, rfl⟩

/-- **The derived forms over an in-place update of the call's**: the
box's footprint kept and clean with no `stale` entry from it at the end,
and the box read as `7` through the run's own bytes, while the ref the
call updated in place changed (no `Rely` step on all of `Q`). -/
example : (∀ a, OwnedFootprint PendingEdge.s₀.g.V.heap PendingEdge.s₀.g.L 0x40 a →
      SameShape PendingEdge.s₀.g.V.heap PendingEdge.s₂.g.V.heap a) ∧
    (∀ y x, OwnedFootprint PendingEdge.s₀.g.V.heap PendingEdge.s₀.g.L 0x40 y →
      PendingEdge.s₂.g.L.count (.stale y x) = 0) ∧
    FootClean PendingEdge.s₂.g.V.heap PendingEdge.s₂.g.L 0x40 ∧
    ValueAt A PendingEdge.s₂.g.rd 0x40 (7 : UInt64) ∧
    ¬ Rely PendingEdge.Q PendingEdge.hf PendingEdge.V₀.heap PendingEdge.V₂.heap := by
  have hw : ¬ IsScalar 0x40 → 0 < PendingEdge.hf 0x40 := fun _ => by decide
  have hQ₀ : ∀ a, PendingEdge.Q₀ a → PendingEdge.Q a := fun _ h => .inl h
  obtain ⟨h1, h2, -, h4, -⟩ :=
    PendingEdge.run.ownedKept (Ψ := []) PendingEdge.discipline₀ hQ₀ p_hM hw (fun _ => p_foot)
  obtain ⟨hv, -⟩ := PendingEdge.run.valueAt_owned_run (Ψ := []) PendingEdge.discipline₀ hQ₀ p_hM p_laid hw
    (fun _ => p_foot) p_boxed
  exact ⟨h1, fun y x hy => (h2 y x hy).1, h4, hv, PendingEdge.not_rely⟩

end LeanObjectModelTests.OwnedRuns
