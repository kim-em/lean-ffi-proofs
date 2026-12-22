/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnApply
import LeanObjectModelTests.RelyRC

/-!
# The owned footprint's premises, derived for a run of the call's own steps

Non-vacuity of `OwnedFootprint.lean`'s derived forms (`GRun.ownedKept`,
`GRun.stale_owned`, `GRun.valueAt_owned_run`, `GRun.interleaved_rely`), on
`OwnApply`'s resumed-drop fixture with a protected object the caller
holds beside it: the box of `7` at 0x80, multi-threaded at count `-1`,
the caller's one reference, protected (`Q`). `apply_oversat` of the
closure `mC` (count `-2`, the call's reference and another thread's) to
two scalars nests the identity's run, and inside it, in the contract's
own segment, the other thread releases its reference (`OtherStep`, the
count to `-1`); the drop after the call frees `mC`. Over that run, with
nothing assumed of the other threads nor of the reader:
- the shapes of the box's owned footprint are kept, no `stale` entry
  from it is on the ledger, and its footprint is clean at both ends;
- the box is read as `7` through the run's own bytes at the end, while
  `mC`, which the call held, is freed;
- the run projects onto a heap-level run of `Rely` steps on `Q`.
-/

namespace LeanObjectModelTests.OwnedRuns

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnApply LeanObjectModelTests.OwnNest

private abbrev A : AddrProfile := .aarch64_va48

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

def ns : RunState := ⟨⟨nV, nrd, nheld, [], [], [], [], [], []⟩, mmine, fun _ => False, fun _ => False⟩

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
theorem retained_80 : Retained nhf ns.g 0x80 := OwnedReach.root (by decide)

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
  committed q hq _ := by
    cases hq
    show mmine 0x80 + nhf 0x80 + ns.g.markHeld 0x80 + ([] : List InFlight).count _ ≤ nheld 0x80
    rw [GState.markHeld_nil rfl]; decide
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
    GRun (OwnStep A nQ nhf) (OtherStep A nQ nhf) c p ns σ₃ ∧ σ₃.g.V = nV₃ ∧ σ₃.g.rd = nrd₁ := by
  obtain ⟨s₁, hV, hrd, hm, hheld, hL, hmk₁, -, -, -, -, ht₁, -, hdc, hlc, hk⟩ :=
    OverCall.composeRun (A := A) (Q := nQ) (hf := nhf) (k := 1) (args := [box 0, box 3]) ns
      nOverCall rfl ndisc nlaid ntoks
      (fun q => by
        rw [argRefs_scalars]
        simp only [ns, mmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e])
      (fun q hq h0 => by cases hq; exact absurd h0 (by decide)) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ _ h => by simp [ObjBody.refs, ObjBody.fields] at h)
      (fun h => nomatch h) (fun _ _ h => by cases h)
  obtain ⟨K, hLK, hK⟩ := hL rfl
  let a : Nat → Nat := argRefs ([] ++ [box 0, box 3].take 1)
  have ha : ∀ q, a q = 0 := fun q => by simp only [a, List.nil_append]; exact argRefs_take q
  have hm40 : s₁.mine 0x40 = 1 := by rw [hm]; decide
  have hh40 : s₁.g.held 0x40 = 2 := by rw [hheld]; decide
  have hκV : (s₁.callee a).g.V = nV := hV
  have hκrd : (s₁.callee a).g.rd = nrd := hrd
  have hstep := OtherStep.releaseLive (A := A) (s := s₁.callee a) hdc hlc ht₁ (a := 0x40) (o := mC)
    (rc' := -1)
    (by show a 0x40 + (nhf 0x40 + (s₁.mine 0x40 - a 0x40)) + s₁.g.markHeld 0x40 < s₁.g.held 0x40
        rw [GState.markHeld_nil (by rw [hmk₁]; rfl), ha, hm40, hh40]; decide)
    (GState.not_reserved_nil (by show s₁.g.marks = []; rw [hmk₁]; rfl) _)
    (by rw [hκV]; rfl) (by decide) (by decide)
    (.inl (by show 0 < a 0x40 + (nhf 0x40 + (s₁.mine 0x40 - a 0x40)); rw [ha, hm40]; decide))
    (by rw [hκV, hκrd]; exact nrel) (fun h => by cases h)
  have hite : (if (rawCount mC.1.rc).isSome ∧ (-1 : Int) = mC.1.rc then [InFlight.skippedDrop 0x40]
      else []) = [] := by decide
  rw [hite, List.append_nil] at hstep
  obtain ⟨σ₃, hV₃, hrd₃, -, -, hrun⟩ := hk (GRun.env hstep (.done _))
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
  exact ⟨_, _, σ₃, hrun, hV₃, hrd₃⟩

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
    GRun (OwnStep A nQ nhf) (OtherStep A nQ nhf) c p ns σ₃ ∧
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
  obtain ⟨h1, h2, -, h4, -⟩ := hrun.ownedKept ndisc hw (fun _ => n_footQ)
  obtain ⟨hv, hb, -⟩ := hrun.valueAt_owned_run ndisc nlaid hw (fun _ => n_footQ) n_boxed
  refine ⟨c, p, σ₃, hrun, h1, fun y x hy => (h2 y x hy).1, h4,
    hrun.stale_owned ndisc hw (fun _ => n_footQ), hv, hb, by rw [hV]; decide, by rw [hV]; decide,
    hrun.interleaved_rely ndisc⟩

/-- **`Interleaved.valueAt_on`'s step premises, derived**: the heap-level
read of the box at the end of `nrun`, through a reader safely published
on it (here the run's own bytes, `GRun.safelyPublished_run`). -/
example : ∃ (c p : Nat → Nat) (σ₃ : RunState),
    GRun (OwnStep A nQ nhf) (OtherStep A nQ nhf) c p ns σ₃ ∧
      ValueAt A σ₃.g.rd 0x80 (7 : UInt64) := by
  obtain ⟨c, p, σ₃, hrun, -, -⟩ := nrun
  have hpub := hrun.safelyPublished_run ndisc nlaid (w := 0x80) fun _ => .of_held (by decide)
  exact ⟨c, p, σ₃, hrun, (hrun.valueAt_interleaved ndisc (fun _ => n_footQ) n_boxed hpub).1⟩

end LeanObjectModelTests.OwnedRuns
