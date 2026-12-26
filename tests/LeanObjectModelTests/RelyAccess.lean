/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.RelyAccounting

/-!
# What a call reaches, on small heaps

Non-vacuity of `Prim.callAccessible` and the call theorems without an
access premise (`RelySteps.lean`), of the bridge from the call rules'
reads (`RelyAccess.lean`), and of the protected-write-set corollary:
- the call's drop of a constructor (`RelySteps`' tests' `P`, which the
  call holds): `GRun.dropCall` with no access premise, and the box it
  decrements reached through `P`'s owning edge, with nothing of the
  box's held by the call or its caller;
- the call's shared array copy (`RelyAccounting`'s tests' `S`):
  `GRun.primCall` with no access premise, the element it increments
  reached through the source's owning edges;
- a retain (`lean_inc_ref_n` of the box) whose operand the call reaches
  only through `P`'s owning edge: its only premise, discharged;
- a stale-only path (`RelyAccounting`'s tests' `C`, held by the call,
  whose one edge, to a leaf another thread holds, is `stale`): the
  leaf is in the call rules' reads, not in `CallAccessible`, in a state
  of the global invariant, which does not give the bridge's condition;
  the state is outside the discipline (`C` is a `stale` source the call
  holds, `not_disciplineS`), the negative test of its `staleSource`;
- `stale` sources the discipline admits: the same heap with `C` held by
  another thread, in the middle of `lean_ctor_release`, the call holding
  the leaf (`disciplineX`), the bridge applying with no edge premise,
  the rule kept across the call's `lean_inc_ref` of the leaf (`C`'s
  entry staying) and across the other thread's `lean_free_object` of
  `C` (the entry going with it); the same state read as a reset cell
  the caller holds, in the discipline with the caller's reference
  outside `hf` and outside it with that reference in `hf`
  (`not_discipline_reset`); a ref mid `lean_st_ref_put`, at count 2 and
  not exclusive, with a `stale` slot to its old value, which the call
  holds (`RefPut`), in the discipline, the bridge applying and the ref
  not reached; the same mid-state on a ref held through a constructor's
  field (`RefInStruct`), in the discipline, neither the constructor nor
  the ref `Visible`, the bridge applying and neither reached, outside
  it with the constructor held by the call (`not_discipline_parent`)
  and with the constructor shared (`not_discipline_shared`, the
  negative test of `Visible`'s shared roots), and in it with the
  constructor at a stuck single-threaded count (`StuckParent`); a
  source whose owning ancestor is on the deletion list, its header
  zeroed (`AncestorDeleting`, a ref cycle broken by a deletion), in the
  discipline; the source's holder's drop of the ref's old value, which
  frees it and decrements the constructor, an owning ancestor of the
  source (`NestedDrop`), an `OtherStep` into a state of the discipline,
  the `stale` entry staying; another thread's whole `lean_ctor_release`
  from a laid-out reader, its child's freeing drop chained between the
  give-up and the store (`SlotReleaseRun`); a same-word store rewriting
  a laid-out array's unused capacity, which fails the slot rule's byte
  premise and meets every other premise of it, and the same byte change as an
  assumed step and as an in-place update, none of them another thread's
  step while the call holds the array, the assumed one another thread's
  when it does not, and a stutter another thread's step while the call
  holds the array (`SlotBytes`); the same byte change of the array reached
  only through a constructor the call holds, rejected by the access
  rule's byte clause alone (`SlotBytesReach`); and the same byte change
  of the array reserved by another thread's marking, rejected by the
  reservation's byte frame (`SlotBytesReserved`);
  the same byte change of the array whose one reference is parked as an
  acquisition's lender, rejected by the access rule (`SlotBytesLender`); a laid-out ref's `Ref.set` (`lean_st_ref_swap`), and a
  same-word write keeping its every byte (`RefWriteBytes`); another thread's load of a compacted
  region of two persistent objects during the call (`RegionLoad`), an
  assumed step and an `OtherStep` into a state of the discipline, the
  region's objects visible and the `stale` source not; and a source being deleted whose header
  the worklist zeroed (`DeletingSource`), in the discipline, the bridge
  reading nothing on the deletion list, and with the node's dropped
  field held by the call (`DeletingBeside`), read, the read stopping
  there;
- the protected corollary on `RelySteps`' tests' run (another thread's
  drop of `P`, then the call's increment of the protected box), on the
  write set `[box]`, with nothing asked of the other thread's step: the
  box's accumulated change `+1`;
- the bridge's premises: a legal run (one `retain`) reading through the
  stale-only path, from a state outside the discipline, and a declared
  global another thread holds, read and not reached.
-/

namespace LeanObjectModelTests.RelyAccess

open LeanObjectModel LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A drop with no access premise -/

section Drop

open LeanObjectModelTests.RelySteps

/-- The call holds `P` (the other thread's reference in `RelySteps`'
tests), the caller the box. -/
def sD (rd : ByteReader) : RunState := ⟨⟨V₀, rd, held₀, [], [], [], [], [], [], []⟩, single 0x400,
    fun _ => False, fun _ => False, none⟩

/-- The discipline, protecting nothing. -/
theorem disciplineD (rd : ByteReader) : Discipline (fun _ => False) caller (sD rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := (discipline₀ rd).inv
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    simp only [sD, caller, held₀, heldOf, List.lookup, single]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2, h1]
  committed := RunState.committed_of_nil rfl fun q => by
    simp only [sD, caller, held₀, heldOf, List.lookup, single]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2, h1]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions := .empty rfl rfl
  staleSource _ _ h := absurd h (by simp [sD])
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sD]) fun _ _ => by simp [sD]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The call's drop of `P`, with no access premise** (`GRun.dropCall`):
its deletion frees `P` and decrements the box. -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ L', ∀ s₃, GRun (OwnStep A [] (fun _ => False) caller) (OtherStep A [] (fun _ => False) caller)
      (fun _ => 0) (fun _ => 0)
      ⟨⟨V₁, setRcBytes rd (-2), fun q => held₀ q + 0 - single 0x400 q, L', [], [], [], [], [], []⟩,
        fun q => single 0x400 q + 0 - single 0x400 q, fun _ => False, fun _ => False, none⟩ s₃ →
      Discipline (fun _ => False) caller s₃ ∧ (∀ q, s₃.mine q + caller q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single 0x400 q = single 0x400 q) ∧
        Rely (fun _ => False) caller V₀.heap s₃.g.V.heap :=
  GRun.dropCall (s₁ := sD rd) (hidle := GState.callIdle_nil rfl) (.done _) (pre hV) (drop rd)
    (show 1 ≤ single 0x400 0x400 by decide) (fun _ _ h => h.elim)
    (disciplineD rd)

/-- The box, decremented by the drop, is reached by the call through
`P`'s owning edge, derived (`Prim.callAccessible`): with no reference of
the call's or its caller's to it (`hf` is `0`). -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    CallAccessible (fun _ => 0) (sD rd) 0x40 := by
  have hp := LeanObjectModelTests.RelyAccounting.dropPrim hV
  rcases hp.callAccessible (s := sD rd) (hf := fun _ => 0)
      (fun q => Nat.le_refl _) (fun h0 => absurd (h0 0x400) (by simp)) (x := 0x40)
      (.inl (show V₁.heap 0x40 ≠ V₀.heap 0x40 by decide)) with h0 | h
  · cases h0
  · exact h

end Drop

/-! ## A shared array copy with no access premise -/

section CopyCall

open LeanObjectModelTests.RelyAccounting.Copy

def sC : RunState := ⟨g, own, fun _ => False, fun _ => False, none⟩

theorem disciplineC : Discipline (fun _ => False) (fun _ => 0) sC where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => own_le q
  committed := RunState.committed_of_nil rfl fun q => own_le q
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions := .empty rfl rfl
  staleSource _ _ h := absurd h (by simp [sC, LeanObjectModelTests.RelyAccounting.Copy.g])
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sC, LeanObjectModelTests.RelyAccounting.Copy.g]) fun _ _ => by simp [sC, LeanObjectModelTests.RelyAccounting.Copy.g]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem own_single (q : Nat) : single 0x500 q ≤ own q := by
  simp only [own, heldOf, List.lookup, single]
  by_cases h : q = 0x500
  · subst h; decide
  · simp [beq_false_of_ne h, h]

/-- **The call's shared copy of `S`, with no access premise**
(`GRun.primCall`). -/
example : ∃ L', ∀ s₃, GRun (OwnStep A [] (fun _ => False) (fun _ => 0))
      (OtherStep A [] (fun _ => False) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      ⟨⟨V', rd', fun q => g.held q + single 0xa00 q - single 0x500 q, L', g.D, [], [], [], [], []⟩,
        fun q => own q + single 0xa00 q - single 0x500 q, fun _ => False, fun _ => False, none⟩ s₃ →
      Discipline (fun _ => False) (fun _ => 0) s₃ ∧ s₃.g.Inv ∧
        (∀ q, s₃.mine q + 0 ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single 0x500 q = own q + single 0xa00 q) ∧
        Rely (fun _ => False) (fun _ => 0) V.heap s₃.g.V.heap :=
  GRun.primCall (s₁ := sC) (hidle := GState.callIdle_nil rfl) (.done _) copyPrim own_single (fun _ _ h => h.elim)
    (fun h0 => absurd (h0 0x500) (by simp)) disciplineC

/-- The element, incremented twice by the copy, is reached by the call
through the source's owning edges, derived. -/
example : CallAccessible (fun _ => 0) sC 0x800 := by
  rcases copyPrim.callAccessible (s := sC) own_single (fun h0 => absurd (h0 0x500) (by simp))
      (x := 0x800) (.inl (by decide)) with h0 | h
  · cases h0
  · exact h

end CopyCall

/-! ## A retain of an operand reached through an owning edge -/

section Retain

open LeanObjectModelTests.RelySteps LeanObjectModelTests.RelyAccounting

/-- Before the increment: `P` and the box at `-2`; the call holds `P`. -/
def sR (rd : ByteReader) : RunState := ⟨(sPre rd).g, single 0x400,
    fun _ => False, fun _ => False, none⟩

/-- `lean_inc_ref` of the box. -/
theorem incPrim {rd : ByteReader} (hV : V₀.WF A rd) :
    Prim A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) (sR rd).g V₀ rd [] := by
  have hL : (sPre rd).g.L ++ List.replicate (incSkipped (box (-2)).1.rc 1) (.skippedInc 0x40) = [] :=
    show ([] : List InFlight) ++ _ = [] by decide
  have hinc : IncRefN 0x40 1 VPre (setRcBytes rd (-2)) (.ok (V₀, rd)) := by
    refine ⟨box (-2), rfl, setRcPre, fun x hx => (setRcBytes_writes rd (-2) x hx).symm, ?_⟩
    have e : incRefN (box (-2)).1.rc 1 = (box (-3)).1.rc := by decide
    show BytesAt rd 0x40 (rcBytes (incRefN (box (-2)).1.rc 1))
    rw [e]
    exact (hV.1.objAt (show V₀.heap 0x40 = some (box (-3)) from rfl)).rcBytes
  have hp := Prim.incRefN (s := (sPre rd).g) (fun h => by cases h) rfl
    (by simp [RcRange, RelySteps.box, Layout.intMin, Layout.intMax]) (countWordPre rd) incApartPre
    (by decide) hinc
  rw [hL] at hp
  exact hp

/-- The box is reached by the call through `P`'s owning edge only: the
call and its caller hold none of it. -/
theorem box_reached (rd : ByteReader) : CallAccessible (fun _ => 0) (sR rd) 0x40 :=
  .edge (y := 0x400) (o := P) (.root (.inl (show 0 < single 0x400 0x400 + 0 by decide))) rfl
    (show List.count (InFlight.stale 0x400 0x40) [] < List.count 0x40 P.2.refs by decide) trivial

/-- **The retain, its operand premise discharged** (`Prim.ownStep`). -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ L', OwnStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0)
      (fun q => if q = 0x40 then 1 else 0) (sR rd)
      ⟨⟨V₀, rd, fun q => (sR rd).g.held q + (if q = 0x40 then 1 else 0) - 0, L', (sR rd).g.D, [], [], [], [], []⟩,
        fun q => single 0x400 q + (if q = 0x40 then 1 else 0) - 0,
            fun _ => False, fun _ => False, none⟩ :=
  (incPrim hV).ownStep (Q := fun _ => False) (hf := fun _ => 0) (idle := GState.callIdle_nil rfl)
    (show GlobalInv VPre (heldOf [(0x400, 1), (0x40, 1)]) [] [] from
      ⟨globalCount_of_check (l := lPre) (by decide), fun _ h => by cases h⟩)
    (fun _ => Nat.zero_le _) (fun _ _ h => h.elim) fun _ x hx => by
      have : x = 0x40 := Classical.byContradiction fun e => by simp [e] at hx
      subst this; exact box_reached rd

end Retain

/-! ## A stale-only path: read, not reached -/

section StalePath

open LeanObjectModelTests.RelyAccounting.Stale

/-- The run state: the call holds `C`, whose edge to the leaf is
`stale`, the leaf's ownership another thread's. -/
def sS (rd : ByteReader) : RunState := ⟨s rd, own, fun _ => False, fun _ => False, none⟩

/-- The same state as a call state: the call's references are `C`'s. -/
def cs (rd : ByteReader) : CallState := ⟨V, rd, own, [], []⟩

/-- The leaf is read: the call rules follow `C`'s physical edge. -/
theorem leaf_read (rd : ByteReader) : (cs rd).Reads (fun _ => False) 0x800 :=
  .edge (a := 0x600) (o := C) (.root (.inl (show 0 < own 0x600 by decide))) rfl (by decide)

/-- What the call reaches through owning edges is `C` alone. -/
theorem reach_only {rd : ByteReader} {x : Nat} (h : CallAccessible (fun _ => 0) (sS rd) x) :
    x = 0x600 := by
  induction h with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · simp only [sS, own, heldOf, List.lookup, Nat.add_zero] at hr
      by_cases e : r = 0x600
      · exact e
      · simp [beq_false_of_ne e] at hr
    · have hm := mem_of_lookup ho
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e <;> cases e <;> simp [C, leaf] at h0
  | @edge y z o _ ho hlt _ ih =>
    subst ih
    cases ho
    by_cases e : z = 0x800
    · subst e; simp [sS, s, L] at hlt; simp [C, ObjBody.refs, ObjBody.fields, IsScalar] at hlt
    · simp [C, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm e] at hlt

/-- **Physical reads are not owning reach**: the leaf is read and not
`CallAccessible`. -/
theorem leaf_not_reached (rd : ByteReader) :
    (cs rd).Reads (fun _ => False) 0x800 ∧ ¬ CallAccessible (fun _ => 0) (sS rd) 0x800 :=
  ⟨leaf_read rd, fun h => by have := reach_only h; omega⟩

/-- **The state is outside the discipline** (a negative test of
`Discipline.staleSource`): `C`, the source of the `stale` entry, is the
call's own, neither being deleted nor held by other threads alone. It is a state of the global invariant, which therefore does not
give the bridge's condition (no `stale` edge from what the call reads);
the discipline does (`CallState.Reads.callAccessible_of_discipline`). -/
theorem not_disciplineS (rd : ByteReader) : ¬ Discipline (fun _ => False) (fun _ => 0) (sS rd) :=
  fun hd => by
    rcases hd.staleSource 0x600 0x800 (show 0 < List.count _ L by decide) with hD | hn
    · simp [sS, s] at hD
    · exact hn (.root (.inl (show 0 < own 0x600 + 0 by decide)))

/-- The bridge's condition fails exactly there: `C`'s edge to the leaf is
all `stale`. -/
example (rd : ByteReader) :
    ¬ ∀ y o x, (cs rd).Reads (fun _ => False) y → (sS rd).g.V.heap y = some o → x ∈ o.2.refs →
      (sS rd).g.L.count (.stale y x) < o.2.refs.count x := fun h => by
  have := h 0x600 C 0x800 (.root (.inl (show 0 < own 0x600 by decide))) rfl (by decide)
  revert this
  show List.count (InFlight.stale 0x600 0x800) L < List.count 0x800 C.2.refs → False
  decide

/-! ### A legal call reads through the `stale` edge

The call rules' step relation has no ledger, so legality does not
exclude the read: from the call state over this heap, `lean_inc_ref` of
the leaf is a legal `retain` (`CallStep.retain`, the leaf in `Reads`),
and a legal run, though the leaf is not `CallAccessible` and the state
is one of the global invariant. What excludes it is where `stale` edges
live, the discipline's `staleSource` (no `stale` source is `Visible`):
here the source `C` is the call's own, and the state is outside the
discipline (`not_disciplineS`). This is the test that the rule is
needed. -/

/-- The bytes after the leaf's count moves to `2`. -/
def bump (rd : ByteReader) : ByteReader := fun x =>
  if 0x800 ≤ x ∧ x < 0x804 then (rcBytes (incRefN leaf.1.rc 1))[x - 0x800]? else rd x

/-- The view after the increment. -/
def Vb : AllocView := { V with heap := V.heap.setRc 0x800 (incRefN leaf.1.rc 1) }

theorem incLeaf (rd : ByteReader) : IncRefN 0x800 1 V rd (.ok (Vb, bump rd)) := by
  refine ⟨leaf, rfl, rfl, fun x hx => ?_, fun i hi => ?_⟩
  · simp only [bump]; split
    · omega
    · rfl
  · have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
    simp only [bump, show 0x800 ≤ 0x800 + i ∧ 0x800 + i < 0x804 by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hi

/-- **A legal run through the `stale` edge**: the call's `retain` of the
leaf, one legal step, which reads it through `C`'s all-`stale` edge, in
a state of the global invariant outside the discipline. -/
theorem legal_stale_read (rd : ByteReader) :
    LegalRun (A := A) (.anyRoom A) (fun _ => False) (cs rd)
      [⟨Vb, bump rd, fun q => own q + if q = 0x800 then 1 else 0, [], []⟩]
      ⟨Vb, bump rd, fun q => own q + if q = 0x800 then 1 else 0, [], []⟩ ∧
    ¬ CallAccessible (fun _ => 0) (sS rd) 0x800 ∧
      ¬ Discipline (fun _ => False) (fun _ => 0) (sS rd) :=
  ⟨.step (.retain (leaf_read rd) (by decide) (incLeaf rd)) (.refl _),
    (leaf_not_reached rd).2, not_disciplineS rd⟩

end StalePath

/-! ## `stale` sources the discipline admits

`RelyAccounting`'s tests' heap again, with `C` held by another thread,
in the middle of `lean_ctor_release(C, 0)`: it has dropped `C`'s field,
the leaf, whose one reference is now the call's, and not yet cleared the
slot, which still holds the edge (`stale`). `C` is a `stale` source held
exclusively by another thread: the state is in the discipline, and the
call's reads are its owning reach with no edge premise. The rule is kept
across the call's `lean_inc_ref` of the leaf (an `OwnStep`, `C`'s entry
staying) and across the other thread's `lean_free_object` of `C` (an
`OtherStep`, the entry going with `C`). -/

section StaleSources

open LeanObjectModelTests.RelyAccounting.Stale

/-- The call's reference, to the leaf. -/
def callLeaf : Nat → Nat := heldOf [(0x800, 1)]

/-- The run state: another thread holds `C` (the one reference to it,
`own`), the call the leaf. -/
def sX (rd : ByteReader) : RunState := ⟨s rd, callLeaf, fun _ => False, fun _ => False, none⟩

theorem callLeaf_own (q : Nat) : callLeaf q + 0 + own q ≤ heldOf hl q := by
  simp only [callLeaf, own, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x600
  · subst h1; decide
  · by_cases h2 : q = 0x800
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- `C` is the other thread's exclusively: count 1, its one reference,
and no edge to it. -/
theorem C_exclusive : GlobalExclusive V.heap (heldOf hl) own L 0x600 := by
  refine ⟨⟨C, rfl, rfl⟩, by decide, by decide, by decide, by decide, fun c oc hc => ?_⟩
  have key : ∀ p ∈ l, p.2.2.refs.count 0x600 = L.count (.stale p.1 0x600) := by decide
  exact key (c, oc) (mem_of_lookup hc)

/-- The only `stale` entry is `C`'s. -/
theorem stale_src {y x : Nat} (h : 0 < L.count (.stale y x)) : y = 0x600 := by
  have := List.count_pos_iff.mp h
  simp only [L, List.mem_singleton, InFlight.stale.injEq] at this
  exact this.1

/-- **A `stale` source another thread holds exclusively**: the state is
in the discipline. Read as a reset cell (`C`'s field dropped by
`reset`, its slot `stale` until `reuse`) that the caller holds, the
caller's reference is counted outside `hf` (`hf C = 0`): it is not one
the call may read through. -/
theorem disciplineX (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sX rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.le_trans (Nat.le_add_right _ _) (callLeaf_own q)
  committed := RunState.committed_of_nil rfl fun q => Nat.le_trans (Nat.le_add_right _ _) (callLeaf_own q)
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions := .empty rfl rfl
  staleSource y _ h := by
    obtain rfl := stale_src h
    refine .inr (Visible.not_of (P := (· = 0x600)) (fun z hz => ?_) (fun z w ow hz hw hlt => ?_) rfl)
    · subst hz; exact ⟨show callLeaf 0x600 + 0 = 0 by decide, fun o ho _ => by cases ho; decide⟩
    · subst hz
      have key : ∀ p ∈ l, p.2.2.refs.count 0x600 = 0 := by decide
      have : ow.2.refs.count 0x600 = 0 := key (w, ow) (mem_of_lookup hw)
      omega
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sX, s, L]) fun _ _ => by simp [sX, s, L]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The call state over the same heap: the call holds the leaf. -/
def csX (rd : ByteReader) : CallState := ⟨V, rd, callLeaf, [], []⟩

/-- **The bridge, discharged by the discipline**: whatever the call
reads is `CallAccessible`, with no edge premise. -/
example (rd : ByteReader) {x : Nat} (h : (csX rd).Reads (fun _ => False) x) :
    CallAccessible (fun _ => 0) (sX rd) x :=
  (h.callAccessible_of_discipline (disciplineX rd) rfl fun q hq => by
    rcases hq with hq | hq
    · exact .inl (by simpa [sX, csX] using hq)
    · exact hq.elim).1

/-- The leaf's count word is its own storage. -/
theorem apartLeaf : V.CountApart 0x800 := by
  refine ⟨fun d od hd hne => ?_, fun q hq => by simp [V] at hq, fun b hb hne => ?_⟩
  · have key : ∀ p ∈ l, p.1 ≠ 0x800 → 0x800 + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x800 := by decide
    exact key (d, od) (mem_of_lookup hd) hne
  · have key : ∀ b ∈ V.blocks, b.1 ≠ 0x800 → 0x800 + 4 ≤ b.1 ∨ b.1 + b.2 ≤ 0x800 := by decide
    exact key b hb hne

/-- The call's `lean_inc_ref` of the leaf, in its domain. -/
theorem incLeafPrim {rd : ByteReader} (hV : V.WF A rd) :
    Prim A (fun _ => 0) (fun q => if q = 0x800 then 1 else 0) (sX rd).g Vb (bump rd) L := by
  have hp := Prim.incRefN (A := A) (s := (sX rd).g) (a := 0x800) (n := 1) (o := leaf) (by simp [sX, s]) rfl
    (by simp [RcRange, leaf, Layout.intMin, Layout.intMax])
    ⟨leaf, rfl, by decide, by simp [RcRange, leaf, Layout.intMin, Layout.intMax],
      (hV.1.objAt (show V.heap 0x800 = some leaf from rfl)).rcBytes, by decide, fun _ => apartLeaf⟩
    (fun _ _ _ => apartLeaf) (by decide) (incLeaf rd)
  have e : (sX rd).g.L ++ List.replicate (incSkipped leaf.1.rc 1) (.skippedInc 0x800) = L :=
    show L ++ _ = L by decide
  rw [e] at hp
  exact hp

/-- **The rule across the call's step**: its `lean_inc_ref` of the leaf
is an `OwnStep` (the leaf the call's own), after which `C`'s `stale`
entry stays and the state is in the discipline (`OwnStep.discipline`):
`C` is still the other thread's exclusively. -/
example {rd : ByteReader} (hV : V.WF A rd) :
    ∃ s', OwnStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0)
        (fun q => if q = 0x800 then 1 else 0) (sX rd) s' ∧
      0 < s'.g.L.count (.stale 0x600 0x800) ∧ Discipline (fun _ => False) (fun _ => 0) s' := by
  obtain ⟨L', h⟩ := (incLeafPrim hV).ownStep (Q := fun _ => False) (hf := fun _ => 0)
    (idle := GState.callIdle_nil rfl) inv
    (fun _ => Nat.zero_le _) (fun _ _ h => h.elim) fun _ x hx => by
      have : x = 0x800 := Classical.byContradiction fun e => by simp [e] at hx
      subst this; exact .root (.inl (show 0 < callLeaf 0x800 + 0 by decide))
  refine ⟨_, h, ?_, (h.discipline (disciplineX rd)).2.1⟩
  rcases h.facts_or inv with hF | hw
  rotate_left
  · have := congrFun hw.p0 0x800; simp at this
  rw [hF.ledger (fun _ => False) |>.stale (y := 0x600) rfl 0x800]
  show 0 < List.count _ L
  decide

/-- **The rule across the other thread's step**: its `lean_free_object`
of `C` is an `OtherStep`, the `stale` entry going with `C`, into a state
of the discipline (`OtherStep.discipline`). -/
example {rd : ByteReader} (hV : V.WF A rd) :
    ∃ s', OtherStep A [] (fun _ => False) (fun _ => 0) (single 0x600)
        (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) (sX rd) s' ∧
      Discipline (fun _ => False) (fun _ => 0) s' := by
  obtain ⟨L', hE⟩ := (freePrim hV).envPrim inv
  have hne : ∀ x, (V.freeObj 0x600).heap x ≠ V.heap x → x = 0x600 := fun x hx =>
    Classical.byContradiction fun e => hx (by simp [AllocView.freeObj, LeanHeap.erase, e])
  have hp0 : ∀ q, C.2.refs.count q - L.count (.stale 0x600 q) = 0 := fun q => by
    by_cases hq : q = 0x800
    · subst hq; decide
    · simp [C, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm hq]
  have hstep : OtherStep A [] (fun _ => False) (fun _ => 0) (single 0x600)
      (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) (sX rd)
      ⟨⟨V.freeObj 0x600, rd, fun q => (s rd).held q + (C.2.refs.count q - L.count (.stale 0x600 q)) -
        single 0x600 q, L', (s rd).D, [], [], [], [], []⟩, callLeaf, fun _ => False, fun _ => False, none⟩ := by
    refine ⟨.prim hE, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
      fun x o _ _ hx => ?_, hE.gain, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      hE.staleRule,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
    · have := callLeaf_own q
      show single 0x600 q + callLeaf q + 0 ≤ heldOf hl q
      by_cases e : q = 0x600
      · subst e; revert this; decide
      · rw [single_ne e]; omega
    · have := callLeaf_own q
      show single 0x600 q + callLeaf q + 0 ≤ heldOf hl q
      by_cases e : q = 0x600
      · subst e; revert this; decide
      · rw [single_ne e]; omega
    · rcases hx with hx | hx
      · obtain rfl := hne x (hx.heap_of_rd rfl)
        exact .inr (.inl (.root (.inl (show callLeaf 0x600 + 0 < heldOf hl 0x600 by decide))))
      · have := hp0 x; omega
    · -- after the free only the leaf is allocated, with no fields
      by_cases e : x = 0x600
      · subst e; simp [AllocView.freeObj, LeanHeap.erase] at hx
      · have hx' : V.heap x = some o' := by
          simpa [AllocView.freeObj, LeanHeap.erase, e] using hx
        rw [show (sX rd).g.V.heap x = V.heap x from rfl, hx'] at hy
        simp at hy
    · obtain rfl := hne x (hx.heap_of_rd rfl); rfl
  exact ⟨_, hstep, (hstep.discipline (disciplineX rd)).2.1⟩

/-- **The caller's reference to a reset cell counts outside `hf`**: with
the caller's reference to `C` in `hf`, the state is outside the
discipline (the source is the caller's). -/
theorem not_discipline_reset (rd : ByteReader) :
    ¬ Discipline (fun _ => False) (heldOf [(0x600, 1)]) (sX rd) := fun hd => by
  rcases hd.staleSource 0x600 0x800 (show 0 < List.count _ L by decide) with hD | hn
  · simp [sX, s] at hD
  · exact hn (.root (.inl (show 0 < callLeaf 0x600 + heldOf [(0x600, 1)] 0x600 by decide)))

end StaleSources

/-! ## A `stale` source at count 2: `lean_st_ref_put`

The single-threaded path of `lean_st_ref_put(r, v')` drops the ref's
old value `v` before storing `v'`. In between, `r` (at `0x200`, held
twice by its one thread, count 2) has a `stale` slot to `v` (at
`0x300`), whose remaining reference the call holds. `r` is not
`GlobalExclusive` (its count is 2), and the state is in the
discipline: `r` is single-threaded, the call and its caller hold none
of it, and no owning edge points to it. -/

namespace RefPut

/-- The ref, its slot still `v`. -/
def r : Obj := (⟨2, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x300])

/-- The old value. -/
def v : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x200, r), (0x300, v)]

def hl : List (Nat × Nat) := [(0x200, 2), (0x300, 1)]

def L : List InFlight := [.stale 0x200 0x300]

def V : AllocView := ⟨.ofList l, [], [(0x200, 16), (0x300, 8)]⟩

/-- The call's reference, to `v`. -/
def callV : Nat → Nat := heldOf [(0x300, 1)]

def sr (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf hl, L, [], [], [], [], [], []⟩, callV,
    fun _ => False, fun _ => False, none⟩

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

theorem callV_le (q : Nat) : callV q + 0 ≤ heldOf hl q := by
  simp only [callV, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x200
  · subst h1; decide
  · by_cases h2 : q = 0x300
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- `r` is not exclusive, whatever references are counted as its
holder's. -/
example (own : Nat → Nat) : ¬ GlobalExclusive V.heap (heldOf hl) own L 0x200 :=
  fun ⟨⟨o, ho, h1⟩, _⟩ => by cases ho; exact absurd h1 (by decide)

/-- **Mid `lean_st_ref_put`, in the discipline.** -/
theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sr rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv
  markHeld_le := RunState.markHeld_le_of_nil rfl callV_le
  committed := RunState.committed_of_nil rfl callV_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions := .empty rfl rfl
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sr, L, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    refine .inr (Visible.not_of (P := (· = 0x200)) (fun z hz => ?_) (fun z w ow hz hw hlt => ?_) rfl)
    · subst hz; exact ⟨show callV 0x200 + 0 = 0 by decide, fun o ho _ => by cases ho; decide⟩
    · subst hz
      have key : ∀ p ∈ l, p.2.2.refs.count 0x200 = 0 := by decide
      have : ow.2.refs.count 0x200 = 0 := key (w, ow) (mem_of_lookup hw)
      omega
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sr, L]) fun _ _ => by simp [sr, L]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The call state: the call holds `v`. -/
def csr (rd : ByteReader) : CallState := ⟨V, rd, callV, [], []⟩

/-- **The bridge**: what the call reads is `CallAccessible` and off the
deletion list, with no edge premise; `r` is not read. -/
example (rd : ByteReader) :
    (csr rd).Reads (fun _ => False) 0x300 ∧
      (∀ x, (csr rd).Reads (fun _ => False) x → CallAccessible (fun _ => 0) (sr rd) x) ∧
      ¬ CallAccessible (fun _ => 0) (sr rd) 0x200 := by
  have hroots : ∀ q, 0 < (csr rd).held q ∨ False →
      0 < (sr rd).mine q + 0 ∨ (∃ o, (sr rd).g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ (sr rd).g.D :=
    fun q hq => by
      rcases hq with hq | hq
      · exact .inl (by simpa [sr, csr] using hq)
      · exact hq.elim
  refine ⟨.root (.inl (show 0 < callV 0x300 by decide)),
    fun x h => (h.callAccessible_of_discipline (discipline rd) rfl hroots).1, ?_⟩
  rcases (discipline rd).staleSource 0x200 0x300 (show 0 < List.count _ L by decide) with hD | hn
  · simp [sr] at hD
  · exact fun h => hn h.visible

end RefPut

/-! ## A `stale` source held through a field: `lean_st_ref_put` on a ref in a structure

A constructor `S` (at `0x100`), held once by another thread, has a ref
`r` (at `0x200`) as its field; that thread, in `lean_st_ref_put(r, v')`
(the ref borrowed), has dropped `r`'s old value `v` (at `0x300`), whose
remaining reference the call holds, and not yet stored `v'`. `r` has an
owning edge into it, from `S`. The state is in the discipline: `S` and
`r` are unshared, held by neither the call nor its caller, and closed
under owning-edge parents, so neither is `Visible`; the bridge applies,
and neither `S` nor `r` is reached. With `S` held by the call instead,
`r` is visible through `S`'s owning edge, and the state is outside the
discipline (`not_discipline_parent`); likewise with `S` shared
(`not_discipline_shared`). At a stuck single-threaded count `S` is
unshared, and the state is in the discipline (`StuckParent`). -/

namespace RefInStruct

/-- `S`, at the count `rc`. -/
def Sc (rc : Int) : Obj := (⟨rc, 16, 1, 0⟩, .ctor [0x200] [])

def S : Obj := Sc 1

/-- The ref, at count 1 (its edge from `S`), its slot still `v`. -/
def r : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x300])

def v : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

/-- The heap, with `S` at the count `rc`. -/
def lc (rc : Int) : List (Nat × Obj) := [(0x100, Sc rc), (0x200, r), (0x300, v)]

def l : List (Nat × Obj) := lc 1

def hl : List (Nat × Nat) := [(0x100, 1), (0x300, 1)]

def L : List InFlight := [.stale 0x200 0x300]

def Vc (rc : Int) : AllocView := ⟨.ofList (lc rc), [], [(0x100, 16), (0x200, 16), (0x300, 8)]⟩

def V : AllocView := Vc 1

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- The call's reference, to `v`. -/
def callV : Nat → Nat := heldOf [(0x300, 1)]

def src (rc : Int) (rd : ByteReader) : RunState := ⟨⟨Vc rc, rd, heldOf hl, L, [], [], [], [], [], []⟩, callV,
    fun _ => False, fun _ => False, none⟩

def sr (rd : ByteReader) : RunState := src 1 rd

theorem callV_le (q : Nat) : callV q + 0 ≤ heldOf hl q := by
  simp only [callV, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x300
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- `S` and `r` are not visible, for `S` at any unshared count: the call
holds neither, neither is shared, and the only owning edge into them is
`S`'s, to `r`. -/
theorem hidden {rc : Int} (hu : isUnshared rc = true) (rd : ByteReader) {z : Nat}
    (hz : z = 0x100 ∨ z = 0x200) : ¬ Visible (fun _ => 0) (src rc rd) z := by
  refine Visible.not_of (P := fun z => z = 0x100 ∨ z = 0x200) (fun z hz => ?_)
    (fun z w ow hz hw hlt => ?_) hz
  · rcases hz with rfl | rfl
    · exact ⟨show callV 0x100 + 0 = 0 by decide, fun o ho _ => by cases ho; exact hu⟩
    · exact ⟨show callV 0x200 + 0 = 0 by decide, fun o ho _ => by cases ho; decide⟩
  · rcases hz with rfl | rfl
    · have key : ∀ p ∈ lc rc, p.2.2.refs.count 0x100 = 0 := by
        simp [lc, Sc, r, v, ObjBody.refs, ObjBody.fields, IsScalar]
      have : ow.2.refs.count 0x100 = 0 := key (w, ow) (mem_of_lookup hw); omega
    · have key : ∀ p ∈ lc rc, p.1 = 0x100 ∨ p.2.2.refs.count 0x200 = 0 := by
        simp [lc, Sc, r, v, ObjBody.refs, ObjBody.fields, IsScalar]
      have key' : w = 0x100 ∨ ow.2.refs.count 0x200 = 0 := key (w, ow) (mem_of_lookup hw)
      rcases key' with e | e
      · exact .inl e
      · rw [e] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- The discipline at `S`'s count `rc`, given the global invariant
there. -/
theorem discipline_at {rc : Int} (hu : isUnshared rc = true) (rd : ByteReader)
    (hinv : GlobalInv (Vc rc) (heldOf hl) L []) :
    Discipline (fun _ => False) (fun _ => 0) (src rc rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := hinv
  markHeld_le := RunState.markHeld_le_of_nil rfl callV_le
  committed := RunState.committed_of_nil rfl callV_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lc rc) rfl (by simp only [lc, List.all_cons, Sc, hu, Bool.true_or, Bool.true_and]; rfl)
  threadLocal x o hca ho hux := by
    -- the call reaches `v` alone, which the other threads reach through no
    -- edge: `S`'s is to `r`, and `r`'s to `v` is `stale`
    have hx : x = 0x300 := by
      have hv := CallAccessible.visible hca
      by_cases e1 : x = 0x100
      · exact absurd hv (hidden hu rd (.inl e1))
      by_cases e2 : x = 0x200
      · exact absurd hv (hidden hu rd (.inr e2))
      have := mem_of_lookup (l := lc rc) ho
      simp only [lc, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd rfl e1
      · exact absurd rfl e2
      · rfl
    have hdel : ∀ z, ¬ DelAccess (src rc rd) z := fun z h => by
      induction h with
      | root hr => cases hr
      | edge _ _ _ _ ih => exact ih
    subst hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · suffices ∀ z, Accessible (fun _ => 0) (src rc rd) z → z = 0x100 ∨ z = 0x200 by
        rcases this _ h with e | e <;> cases e
      intro z hz
      induction hz with
      | @root r hr =>
        rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
        · simp only [src, callV, heldOf, hl, List.lookup] at hr
          by_cases h1 : r = 0x100
          · exact .inl h1
          · by_cases h3 : r = 0x300
            · subst h3; exact absurd hr (by decide)
            · simp [beq_false_of_ne h1, beq_false_of_ne h3] at hr
        · have := mem_of_lookup (l := lc rc) ho
          simp only [lc, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
          rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
          · simp only [Sc] at h0; subst h0; exact absurd hu (by decide)
          · exact absurd h0 (by decide)
          · exact absurd h0 (by decide)
      | @edge y z oy _ hoy hlt _ ih =>
        rcases ih with rfl | rfl
        · rw [show (src rc rd).g.V.heap 0x100 = some (Sc rc) from rfl] at hoy; cases hoy
          have h' : z = 0x200 ∧ ¬ IsScalar z := by
            simpa [Sc, ObjBody.refs, ObjBody.fields] using Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
          exact .inr h'.1
        · rw [show (src rc rd).g.V.heap 0x200 = some r from rfl] at hoy; cases hoy
          by_cases e : z = 0x300
          · subst e
            exact absurd hlt (show ¬ (List.count (InFlight.stale 0x200 0x300) L <
              List.count 0x300 r.2.refs) by decide)
          · have h' : z = 0x300 ∧ ¬ IsScalar z ∧ ¬ z = 0 := by
              simpa [r, ObjBody.refs] using Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
            exact absurd h'.1 e
    · exact hdel _ h
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions := .empty rfl rfl
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [src, L, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inr (hidden hu rd (.inr rfl))
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [src, L]) fun _ _ => by simp [src, L]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **Mid `lean_st_ref_put` on a ref held through a field, in the
discipline.** -/
theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sr rd) :=
  discipline_at (by decide) rd inv

/-- The call state: the call holds `v`. -/
def csr (rd : ByteReader) : CallState := ⟨V, rd, callV, [], []⟩

/-- **The bridge**: what the call reads (`v`) is `CallAccessible`, with
no edge premise; neither `S` nor `r` is reached. -/
example (rd : ByteReader) :
    (csr rd).Reads (fun _ => False) 0x300 ∧
      (∀ x, (csr rd).Reads (fun _ => False) x → CallAccessible (fun _ => 0) (sr rd) x) ∧
      ¬ CallAccessible (fun _ => 0) (sr rd) 0x100 ∧ ¬ CallAccessible (fun _ => 0) (sr rd) 0x200 := by
  have hroots : ∀ q, 0 < (csr rd).held q ∨ False →
      0 < (sr rd).mine q + 0 ∨ (∃ o, (sr rd).g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ (sr rd).g.D :=
    fun q hq => by
      rcases hq with hq | hq
      · exact .inl (by simpa [sr, src, csr] using hq)
      · exact hq.elim
  exact ⟨.root (.inl (show 0 < callV 0x300 by decide)),
    fun x h => (h.callAccessible_of_discipline (discipline rd) rfl hroots).1,
    fun h => hidden (by decide) rd (.inl rfl) h.visible,
    fun h => hidden (by decide) rd (.inr rfl) h.visible⟩

/-- **The parent held by the call**: with the call holding `S` (and `v`),
the state is outside the discipline: `r` is visible through `S`'s owning
edge. -/
theorem not_discipline_parent (rd : ByteReader) :
    ¬ Discipline (fun _ => False) (fun _ => 0) ⟨⟨V, rd, heldOf hl, L, [], [], [], [], [], []⟩, heldOf hl,
        fun _ => False, fun _ => False, none⟩ := fun hd => by
  rcases hd.staleSource 0x200 0x300 (show 0 < List.count _ L by decide) with hD | hn
  · simp at hD
  · exact hn (.edge (.root (.inl (show 0 < heldOf hl 0x100 + 0 by decide))) (o := S) rfl
      (show List.count (InFlight.stale 0x100 0x200) L < List.count 0x200 S.2.refs by decide) trivial)

/-- **A source reached from a shared object**: with `S` multi-threaded
(count `-1`, held by another thread), `r` is visible through `S`'s
owning edge from a shared root, and the state, one of the global
invariant, is outside the discipline. (In the runtime it is not
reached: `lean_mark_mt` marks `S`'s field with it, and a shared ref
takes `lean_st_ref_put`'s atomic path, which leaves no `stale` slot.) -/
theorem not_discipline_shared (rd : ByteReader) :
    GlobalInv (Vc (-1)) (heldOf hl) L [] ∧
      ¬ Discipline (fun _ => False) (fun _ => 0) (src (-1) rd) := by
  refine ⟨⟨globalCount_of_check (by decide), fun _ h => by cases h⟩, fun hd => ?_⟩
  rcases hd.staleSource 0x200 0x300 (show 0 < List.count _ L by decide) with hD | hn
  · simp [src] at hD
  · exact hn (.edge (.root (.inr ⟨⟨Sc (-1), rfl, by decide, .inr (GState.not_marked_nil rfl _)⟩, by simp [src]⟩)) (o := Sc (-1)) rfl
      (show List.count (InFlight.stale 0x100 0x200) L < List.count 0x200 (Sc (-1)).2.refs by decide)
      trivial)

end RefInStruct

/-! ## A stuck single-threaded parent

`RefInStruct`'s state with `S` at `LEAN_RC_STUCK_ST`, a single-threaded
count that overflowed and stuck: unshared, so `S` and `r` are not
visible, and the state is in the discipline. -/

namespace StuckParent

open RefInStruct

theorem inv : GlobalInv (Vc Layout.rcStuckSt) (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- **A stuck parent, in the discipline.** -/
theorem discipline (rd : ByteReader) :
    Discipline (fun _ => False) (fun _ => 0) (src Layout.rcStuckSt rd) :=
  discipline_at (by decide) rd inv

end StuckParent

/-! ## An owning ancestor on the deletion list

A ref cycle broken by a deletion: `w` (at `0x400`) holds `S` (at
`0x100`), which holds the ref `r` (at `0x200`), whose slot held `v` (at
`0x300`), which held `w`. A `lean_st_ref_put(r, v')` dropped `v`, whose
deletion freed it and dropped its last reference to `w`, which is on
the deletion worklist, its header zeroed, its field `S` not yet
dropped; `r`'s slot is `stale`, its target freed. The source `r` is off
the deletion list, and its owning ancestor `w` is on it: `w` is no root
of `Visible` (a zeroed header reads as persistent, but a shared root is
off the deletion list), and nothing has an owning edge to it, so the
state is in the discipline. -/

namespace AncestorDeleting

open RefInStruct (S r)

/-- `w`, on the worklist, its header zeroed, its field `S`. -/
def w : Obj := (⟨0, 16, 1, 0⟩, .ctor [0x100] [])

def l : List (Nat × Obj) := [(0x400, w), (0x100, S), (0x200, r)]

def L : List InFlight := [.stale 0x200 0x300]

def V : AllocView := ⟨.ofList l, [], [(0x400, 16), (0x100, 16), (0x200, 16)]⟩

def sa (rd : ByteReader) : RunState :=
  ⟨⟨V, rd, heldOf [], L, [0x400], [⟨none, [0x400], none⟩], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

/-- `r` is reached from `w` through owning edges. -/
example (rd : ByteReader) :
    OwnedReach (sa rd).g.V.heap (sa rd).g.L (fun _ => True) (· = 0x400) 0x200 ∧ 0x400 ∈ (sa rd).g.D :=
  ⟨.edge (y := 0x100) (o := S)
    (.edge (y := 0x400) (o := w) (.root rfl) rfl
      (show List.count (InFlight.stale 0x400 0x100) L < List.count 0x100 w.2.refs by decide) trivial)
    rfl (show List.count (InFlight.stale 0x100 0x200) L < List.count 0x200 S.2.refs by decide) trivial,
    List.mem_singleton_self _⟩

/-- **An owning ancestor on the deletion list, in the discipline.** -/
theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sa rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := []) (L := L) (D := [0x400]) (by decide), fun a h => by
    obtain rfl : a = 0x400 := List.mem_singleton.mp h
    exact ⟨16, List.mem_cons_self⟩⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  threadLocal := (RunState.threadLocal_of_ofList (s := sa fun _ => none) (hf := fun _ => 0) l).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions :=
    { perm := by simp [sa, DelRun.nodes]
      active := by simp [sa]
      queued := by simp [sa, L]
      packed := by simp [sa, Packable]
      kind := fun a ha o ho => by
        simp only [sa, List.mem_singleton] at ha; subst ha; cases ho
        exact fun _ _ => ⟨nofun, nofun⟩ }
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sa, L, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    refine .inr (Visible.not_of (P := (· ∈ [0x400, 0x100, 0x200])) (fun z hz => ?_)
      (fun z w ow _ hw _ => ?_) (by decide))
    · refine ⟨rfl, fun o ho hD => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact absurd (List.mem_singleton_self _) hD
      · cases ho; decide
      · cases ho; decide
    · have key : ∀ p ∈ l, p.1 ∈ [0x400, 0x100, 0x200] := by decide
      exact key (w, ow) (mem_of_lookup hw)
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sa, L]) fun _ _ => by simp [sa, L]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

end AncestorDeleting

/-! ## A nested drop under a `stale` source: another thread's step

`lean_st_ref_put(r, v')` on a ref `r` (at `0x200`) held through the
field of a constructor `S` (at `0x100`), its old value `v` (at `0x300`)
holding `S` (a closure capturing it, say): the putting thread holds `S`
once and `v` once (the reference it is dropping), `S`'s count 2 its
reference and `v`'s edge, and `r`'s slot is `stale`. The thread's drop
of `v` frees `v` and decrements `S`, an owning ancestor of the source
`r`: an `OtherStep` (`r`, `S` and `v` are its, beyond the call's sight),
after which `r`'s `stale` entry stays and the state is in the
discipline. -/

namespace NestedDrop

open RefInStruct (r)

/-- `S`, at count `rc`. -/
def Sc (rc : Int) : Obj := (⟨rc, 16, 1, 0⟩, .ctor [0x200] [])

/-- The old value, holding `S`. -/
def v : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

def l : List (Nat × Obj) := [(0x100, Sc 2), (0x200, r), (0x300, v)]

def hl : List (Nat × Nat) := [(0x100, 1), (0x300, 1)]

/-- The dropping invocation's reference, to `v`. -/
def own : Nat → Nat := heldOf [(0x300, 1)]

def L : List InFlight := [.stale 0x200 0x300]

def V : AllocView := ⟨.ofList l, [], [(0x100, 16), (0x200, 16), (0x300, 16)]⟩

theorem heap_v : V.heap 0x300 = some v := rfl

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

def sn (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf hl, L, [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

/-- `S`, `r` and `v` are not visible: the call holds none, none is shared. -/
theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sn rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  threadLocal := (RunState.threadLocal_of_ofList (s := sn fun _ => none) (hf := fun _ => 0) l).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions := .empty rfl rfl
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sn, L, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    refine .inr (Visible.not_of (P := (· ∈ [0x100, 0x200, 0x300])) (fun z hz => ?_)
      (fun z w ow _ hw _ => ?_) (by decide))
    · refine ⟨rfl, fun o ho _ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> cases ho <;> decide
    · have key : ∀ p ∈ l, p.1 ∈ [0x100, 0x200, 0x300] := by decide
      exact key (w, ow) (mem_of_lookup hw)
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sn, L]) fun _ _ => by simp [sn, L]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem own_le (q : Nat) : own q ≤ heldOf hl q := by
  simp only [own, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x300
  · subst h1; decide
  · by_cases h2 : q = 0x100
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- The only object the drop of `v` can exhaust is `v`: `S` keeps its
holder's reference. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts V.heap 0x300 c) : c = 0x300 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x300
    · exact e
    have key : ∀ p ∈ l, p.1 ≠ 0x300 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V.heap [0x300] p.1 + single 0x300 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V.heap [0x300] c + single 0x300 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V.heap R c + single 0x300 c := hle
    have := edgesFrom_le_of_sub (H := V.heap) (S := [0x300]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem pre {rd : ByteReader} (hV : V.WF A rd) : DropPreGlobal A (heldOf hl) own L [] 0x300 V rd := by
  refine ⟨inv, own_le, by decide, fun x hx c hc => ?_, hV.dropCountWords rfl,
    hV.dropFrees fun c hc o ho => ?_⟩
  · simp only [L, List.mem_singleton] at hx; subst hx
    obtain rfl := exhausts_eq hc
    exact ⟨fun _ => rfl, by simp [InFlight.src]⟩
  · obtain rfl := exhausts_eq hc
    rw [heap_v] at ho; cases ho
    exact ⟨⟨16, by simp [V]⟩, by unfold Packable; decide, fun _ _ => by simp [v]⟩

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

/-- The heap after the drop: `v` freed, `S` at count 1. -/
def l' : List (Nat × Obj) := [(0x100, Sc 1), (0x200, r)]

def H' : LeanHeap := .ofList l'

theorem H'_eq {c : Nat} (h1 : c ≠ 0x100) (h2 : c ≠ 0x200) (h3 : c ≠ 0x300) :
    H' c = V.heap c := by
  simp only [H', V, LeanHeap.ofList, l', l, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
    beq_false_of_ne h3]

theorem del : Deletion V.heap 0x300 [0x300] H' where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨v, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · exact ⟨_, by decide, rfl⟩
    · simp at hcF
  absent := by
    intro c hc
    by_cases h1 : c = 0x100
    · subst h1; cases hc
    · by_cases h2 : c = 0x200
      · subst h2; cases hc
      · by_cases h3 : c = 0x300
        · subst h3; cases hc
        · rw [H'_eq h1 h2 h3, hc]

/-- The bytes after the drop: `S`'s `m_rc` holds 1. -/
def rd' (rd : ByteReader) : ByteReader := fun x =>
  if 0x100 ≤ x ∧ x < 0x104 then (rcBytes 1)[x - 0x100]? else rd x

theorem bytes (rd : ByteReader) : DeletionBytes V.blocks V.heap H' [0x300] rd (rd' rd) := by
  have changed : ∀ c o o', V.heap c = some o → H' c = some o' → o'.1.rc ≠ o.1.rc →
      c = 0x100 ∧ o' = Sc 1 := by
    intro c o o' hc hc' hne
    by_cases h1 : c = 0x100
    · subst h1; cases hc'; exact ⟨rfl, rfl⟩
    · by_cases h2 : c = 0x200
      · subst h2; cases hc; cases hc'; exact absurd rfl hne
      · by_cases h3 : c = 0x300
        · subst h3; cases hc'
        · rw [H'_eq h1 h2 h3, hc] at hc'; cases hc'; exact absurd rfl hne
  refine ⟨fun x _ _ hrc => ?_, fun c o o' hc hc' hne => ?_⟩
  · have k1 := hrc 0x100 (Sc 2) (Sc 1) rfl rfl (by decide)
    simp only [rd']
    split
    · omega
    · rfl
  · obtain ⟨rfl, rfl⟩ := changed c o o' hc hc' hne
    intro i hi
    have hi' : i < 4 := by simpa [rcBytes, leBytes] using hi
    simp only [rd', show 0x100 ≤ 0x100 + i ∧ 0x100 + i < 0x104 by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hi

def V' : AllocView := { V with heap := H', blocks := V.blocks.filter fun b => b.1 ∉ [0x300] }

theorem drop (rd : ByteReader) : DecRef 0x300 V rd (.ok (V', rd' rd)) :=
  ⟨v, rfl, ⟨[0x300], H', del, rfl, bytes rd⟩⟩

theorem skips : DropSkips V.heap H' 0x300 [] := by
  refine .inr ⟨[0x300], del, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h1 : c = 0x100
  · subst h1; decide
  by_cases h2 : c = 0x200
  · subst h2; decide
  by_cases h3 : c = 0x300
  · subst h3; decide
  · simp [V, l, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
      beq_false_of_ne h3]

/-- The drop, a primitive in its domain. -/
theorem dropPrim {rd : ByteReader} (hV : V.WF A rd) :
    Prim A (single 0x300) (fun _ => 0) (sn rd).g V' (rd' rd) (L ++ []) :=
  .decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips

/-- The drop writes only `S`'s count word. -/
theorem writes (rd : ByteReader) : WritesOnly rd (rd' rd) 0x100 4 := fun x hx => by
  simp only [rd']; split
  · omega
  · rfl

theorem changed {x : Nat} (hx : H' x ≠ V.heap x) : x = 0x100 ∨ x = 0x300 := by
  by_cases h1 : x = 0x100
  · exact .inl h1
  by_cases h3 : x = 0x300
  · exact .inr h3
  by_cases h2 : x = 0x200
  · subst h2; exact absurd rfl hx
  · exact absurd (H'_eq h1 h2 h3) hx

/-- **The nested drop, an `OtherStep`**: the putting thread's drop of `v`
frees `v` and decrements `S`, an owning ancestor of the `stale` source
`r`; the state after it is in the discipline, with `r`'s entry still
there. -/
example {rd : ByteReader} (hV : V.WF A rd) :
    ∃ s', OtherStep A [] (fun _ => False) (fun _ => 0) (single 0x300) (fun _ => 0) (sn rd) s' ∧
      s'.g.V.heap 0x100 ≠ (sn rd).g.V.heap 0x100 ∧ 0 < s'.g.L.count (.stale 0x200 0x300) ∧
      Discipline (fun _ => False) (fun _ => 0) s' := by
  obtain ⟨L', hE⟩ := (dropPrim hV).envPrim inv
  have hmv := (drop rd).rcMove
  have hstep : OtherStep A [] (fun _ => False) (fun _ => 0) (single 0x300) (fun _ => 0) (sn rd)
      ⟨⟨V', rd' rd, fun q => heldOf hl q + 0 - single 0x300 q, L', [], [], [], [], [], []⟩, fun _ => 0,
          fun _ => False, fun _ => False, none⟩ := by
    refine ⟨.prim hE, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
      fun _ _ _ _ _ => rfl, hE.gain, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      hE.staleRule,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
    · have := own_le q
      show single 0x300 q + 0 + 0 ≤ heldOf hl q
      by_cases e : q = 0x300
      · subst e; decide
      · rw [single_ne e]; omega
    · have := own_le q
      show single 0x300 q + 0 + 0 ≤ heldOf hl q
      by_cases e : q = 0x300
      · subst e; decide
      · rw [single_ne e]; omega
    · rcases hx with hx | hx
      · rcases (hx.heap_or_eq (X := fun _ => True) hV.laid.laidOff.1 (a := 0x100) rfl (by decide) (writes rd)).elim changed .inl with rfl | rfl
        · exact .inr (.inl (.root (.inl (show 0 + 0 < heldOf hl 0x100 by decide))))
        · exact .inr (.inl (.root (.inl (show 0 + 0 < heldOf hl 0x300 by decide))))
      · exact absurd hx (Nat.lt_irrefl 0)
    · -- a drop stores nothing
      cases hx0 : V.heap x with
      | none => rw [hmv.1 x hx0 id] at hx; cases hx
      | some o =>
        rw [show (sn rd).g.V.heap x = V.heap x from rfl, hx0] at hy
        rw [(hmv.2.2 x o o' hx0 hx).1] at hy
        exact absurd hy (Nat.lt_irrefl _)
  refine ⟨_, hstep, show H' 0x100 ≠ V.heap 0x100 by decide, ?_,
    (hstep.discipline (discipline rd)).2.1⟩
  rw [hE.1.ledger (R := fun _ => False) |>.stale (y := 0x200) rfl 0x300]
  show 0 < List.count _ (L ++ [])
  decide

end NestedDrop

/-! ## A whole `lean_ctor_release` by another thread, from a laid-out reader

`RelySteps.lean`'s `SlotRelease` heap with bytes that lay it out: the
other thread gives up `y`'s edge to `z` (`SlotAct.giveUp`), drops `z`,
whose count of 1 the given-up reference holds (a freeing drop, the
`Prim` `decRef`; `y`'s `stale` word to `z` is left dangling), then
stores `lean_box(0)` over the slot (`SlotAct.store`), its bytes written.
Each step is an `OtherStep`, chained from a state of the discipline, so
the discipline holds at every state of the run. -/

namespace SlotReleaseRun

open LeanObjectModelTests.RelySteps.SlotRelease (Z Y Y₂ l hl hf Q V₀ held₁ hf_eq hf_le Shape shape₀
  visible_only retained_only stale_at)

def L₁ : List InFlight := [.stale 0x100 0x80]

def r₀ (rd : ByteReader) : RunState :=
  ⟨⟨V₀, rd, heldOf hl, [], [], [], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

def r₁ (rd : ByteReader) : RunState :=
  ⟨⟨V₀, rd, held₁, L₁, [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem V₀_eq : V₀ = { V₀ with heap := V₀.heap.set 0x100 Y } := by
  rw [← LeanObjectModelTests.RelySteps.SlotRelease.V₀_set]

theorem discipline₀ (rd : ByteReader) : Discipline Q hf (r₀ rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (L := []) (D := []) (by (try dsimp only [r₀, r₁]); decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by show 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by show 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  threadLocal := (RunState.threadLocal_of_ofList (s := r₀ fun _ => none) (hf := hf) l).of_eq
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by (try dsimp only [r₀, r₁]); decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by (try dsimp only [r₀, r₁]); decide)
  staleSource _ _ h := absurd h (by simp [r₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [r₀]) fun _ _ => by simp [r₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The give-up: no byte written, the thread taking `z`'s reference. -/
theorem giveUp (rd : ByteReader) :
    OtherStep A [] Q hf (fun _ => 0) (single 0x80) (r₀ rd) (r₁ rd) := by
  have hY : (r₀ rd).g.V.heap 0x100 = some Y := rfl
  refine ⟨.slot (y := 0x100) hY (.giveUp (by (try dsimp only [r₀, r₁]); decide)) (by (try dsimp only [r₀, r₁]); decide) (by (try dsimp only [r₀, r₁]); decide)
      (fun h => absurd (retained_only shape₀ h) (by (try dsimp only [r₀, r₁]); decide)) (show (1 : Int) = 1 from rfl) V₀_eq
      (fun _ => Nat.zero_le _) rfl rfl rfl (fun _ _ => rfl) id rfl rfl (.inl rfl) rfl rfl,
    fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o _ _ hx => absurd hx (GState.not_changed rfl rfl x), fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h), fun y z _ _ hne => ?_,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  · show 0 + 0 + hf q ≤ heldOf hl q; have := hf_le q; omega
  · rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · by_cases e : x = 0x80
      · subst e; exact .inr (.inl (.edge (.root (.inl (by (try dsimp only [r₀, r₁, GState.parkedHeld, GState.pendHeld, GState.markHeld, List.map_nil, List.sum_nil]); decide))) hY (by (try dsimp only [r₀, r₁]); decide) trivial))
      · rw [single_ne e] at hx; omega
  · rw [show (r₀ rd).g.V.heap x = (r₁ rd).g.V.heap x from rfl, hx] at hy
    exact absurd hy (Nat.lt_irrefl _)
  · rw [show (r₁ rd).g.V.heap x = (r₀ rd).g.V.heap x from rfl, ho] at ho'; cases ho'
    exact absurd hlt (Nat.lt_irrefl _)
  · obtain rfl := stale_at (L := []) (L' := L₁) (fun y' z' e => by simp [L₁, Ne.symm e]) hne
    exact ⟨.root (.inl (by (try dsimp only [r₀, r₁, GState.parkedHeld, GState.pendHeld, GState.markHeld, List.map_nil, List.sum_nil]); decide)), fun h => absurd (visible_only shape₀ rfl h) (by (try dsimp only [r₀, r₁]); decide)⟩

/-! The drop of `z`. -/

def l₄ : List (Nat × Obj) := [(0x40, RelySteps.box (-1)), (0x100, Y)]

def H₄ : LeanHeap := .ofList l₄

def V₄ : AllocView := { V₀ with heap := H₄, blocks := V₀.blocks.filter fun b => b.1 ∉ [0x80] }

def held₄ : Nat → Nat := fun q => held₁ q + (fun _ => 0) q - single 0x80 q

def r₄ (rd : ByteReader) : RunState :=
  ⟨⟨V₄, rd, held₄, L₁ ++ [], [], [], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

theorem held₄_eq : held₄ = heldOf hl := funext fun q => by
  simp only [held₄, held₁]
  by_cases e : q = 0x80
  · subst e; simp
  · rw [single_ne e]; omega

theorem own_le (q : Nat) : single 0x80 q ≤ held₁ q := by
  simp only [held₁]
  by_cases e : q = 0x80
  · subst e; simp
  · rw [single_ne e]; omega

/-- The only object the drop of `z` can exhaust is `z`. -/
theorem exhausts_eq {c : Nat} (h : DropExhausts V₀.heap 0x80 c) : c = 0x80 := by
  induction h with
  | @mk c o n R ho hn hR _ hle ih =>
    by_cases e : c = 0x80
    · exact e
    have key : ∀ p ∈ l, p.1 ≠ 0x80 → (rcKind p.2.1.rc).logical.all
        fun n => edgesFrom V₀.heap [0x80] p.1 + single 0x80 p.1 < n := by decide
    have k := key (c, o) (mem_of_lookup ho) e
    rw [hn] at k
    have hlt : edgesFrom V₀.heap [0x80] c + single 0x80 c < n := by simpa using k
    have hle' : n ≤ edgesFrom V₀.heap R c + single 0x80 c := hle
    have := edgesFrom_le_of_sub (H := V₀.heap) (S := [0x80]) hR (by decide)
      (fun b hb => by simp [ih b hb]) c
    omega

theorem pre {rd : ByteReader} (hV : V₀.WF A rd) :
    DropPreGlobal A held₁ (single 0x80) L₁ [] 0x80 V₀ rd := by
  refine ⟨((giveUp rd).discipline (discipline₀ rd)).2.2, own_le, by decide,
    fun x hx c hc => ?_, hV.dropCountWords rfl, hV.dropFrees fun c hc o ho => ?_⟩
  · simp only [L₁, List.mem_singleton] at hx; subst hx
    obtain rfl := exhausts_eq hc
    exact ⟨fun _ => rfl, by simp [InFlight.src]⟩
  · obtain rfl := exhausts_eq hc
    cases ho
    exact ⟨⟨8, by simp [V₀]⟩, by unfold Packable; decide, fun _ _ => by simp [Z]⟩

theorem wf : ∃ rd, V₀.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₀], by decide, fun b hb => ?_, hW⟩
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

theorem H₄_eq {c : Nat} (h1 : c ≠ 0x40) (h2 : c ≠ 0x80) (h3 : c ≠ 0x100) :
    H₄ c = V₀.heap c := by
  simp only [H₄, V₀, LeanHeap.ofList, l₄, l, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
    beq_false_of_ne h3]

theorem del : Deletion V₀.heap 0x80 [0x80] H₄ where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨Z, rfl, ?_⟩
    simp [edgesFrom]
    decide
  freed := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := by
    intro c o hc hcF
    have hm := mem_of_lookup hc
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨-1, by decide, rfl⟩
    · simp at hcF
    · exact ⟨1, by decide, rfl⟩
  absent := by
    intro c hc
    by_cases h1 : c = 0x40
    · subst h1; cases hc
    · by_cases h2 : c = 0x80
      · subst h2; cases hc
      · by_cases h3 : c = 0x100
        · subst h3; cases hc
        · rw [H₄_eq h1 h2 h3, hc]

/-- The drop writes no byte: no survivor's count changes. -/
theorem bytes (rd : ByteReader) : DeletionBytes V₀.blocks V₀.heap H₄ [0x80] rd rd := by
  have same : ∀ c o o', V₀.heap c = some o → H₄ c = some o' → o' = o := by
    intro c o o' hc hc'
    by_cases h1 : c = 0x40
    · subst h1; cases hc; cases hc'; rfl
    · by_cases h2 : c = 0x80
      · subst h2; cases hc'
      · by_cases h3 : c = 0x100
        · subst h3; cases hc; cases hc'; rfl
        · rw [H₄_eq h1 h2 h3, hc] at hc'; cases hc'; rfl
  exact ⟨fun _ _ _ _ => rfl, fun c o o' hc hc' hne => absurd (by rw [same c o o' hc hc']) hne⟩

theorem drop (rd : ByteReader) : DecRef 0x80 V₀ rd (.ok (V₄, rd)) :=
  ⟨Z, rfl, ⟨[0x80], H₄, del, rfl, bytes rd⟩⟩

theorem skips : DropSkips V₀.heap H₄ 0x80 [] := by
  refine .inr ⟨[0x80], del, by simp, fun c => ?_⟩
  simp only [List.count_nil, deletionSkipped]
  by_cases h1 : c = 0x40
  · subst h1; decide
  by_cases h2 : c = 0x80
  · subst h2; decide
  by_cases h3 : c = 0x100
  · subst h3; decide
  · simp [V₀, l, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
      beq_false_of_ne h3]

theorem inv₄ : GlobalInv V₄ held₄ (L₁ ++ []) [] := by
  rw [held₄_eq]
  exact ⟨globalCount_of_check (l := l₄) (hl := hl) (by decide), fun _ h => by cases h⟩

theorem envPrim {rd : ByteReader} (hV : V₀.WF A rd) :
    EnvPrim A (single 0x80) (fun _ => 0) (r₁ rd).g (r₄ rd).g :=
  ⟨.decRef (L₂ := []) (pre hV) (drop rd) (by simp) skips, rfl, rfl, inv₄, rfl, rfl, rfl, rfl, rfl⟩

theorem changed {x : Nat} (hx : H₄ x ≠ V₀.heap x) : x = 0x80 := by
  by_cases h2 : x = 0x80
  · exact h2
  by_cases h1 : x = 0x40
  · subst h1; exact absurd rfl hx
  by_cases h3 : x = 0x100
  · subst h3; exact absurd rfl hx
  · exact absurd (H₄_eq h1 h2 h3) hx

/-- **The drop of `z`, an `OtherStep`**: it consumes the reference the
give-up passed to the thread and frees `z`, leaving `y`'s `stale` word
dangling. -/
theorem dropStep {rd : ByteReader} (hV : V₀.WF A rd) :
    OtherStep A [] Q hf (single 0x80) (fun _ => 0) (r₁ rd) (r₄ rd) := by
  have hE := envPrim hV
  have hmv := (drop rd).rcMove
  refine ⟨.prim hE, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o _ _ hx => ?_, hE.gain, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
    hE.staleRule,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show single 0x80 q + 0 + hf q ≤ held₁ q
    have := hf_le q; simp only [held₁]
    by_cases e : q = 0x80
    · subst e; rw [hf_eq]; simp
    · rw [single_ne e]; omega
  · show single 0x80 q + 0 + hf q ≤ held₁ q
    have := hf_le q; simp only [held₁]
    by_cases e : q = 0x80
    · subst e; rw [hf_eq]; simp
    · rw [single_ne e]; omega
  · rcases hx with hx | hx
    · obtain rfl := changed (hx.heap_of_rd rfl)
      exact .inr (.inl (.root (.inl (by (try dsimp only [r₁, r₄, GState.parkedHeld, GState.pendHeld, GState.markHeld, List.map_nil, List.sum_nil]); decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · cases hx0 : V₀.heap x with
    | none =>
      rw [show (r₄ rd).g.V.heap x = V₄.heap x from rfl, hmv.1 x hx0 id] at hx; cases hx
    | some o =>
      rw [show (r₁ rd).g.V.heap x = V₀.heap x from rfl, hx0] at hy
      rw [(hmv.2.2 x o o' hx0 (show V₄.heap x = some o' from hx)).1] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl := changed (hx.heap_of_rd rfl)
    (try dsimp only [r₁, r₄]); decide

/-! The store of `lean_box(0)`, its bytes written. -/

theorem shape₄ (rd : ByteReader) : Shape (r₄ rd).g.V.heap where
  at40 := rfl
  at80 := .inl rfl
  at100 := ⟨Y, rfl, by decide⟩
  off x h1 _ h3 := by
    simp [r₄, V₄, H₄, l₄, LeanHeap.ofList, List.lookup, beq_false_of_ne h1, beq_false_of_ne h3]

/-- The bytes after the store: `y`'s encoding, its slot `lean_box(0)`. -/
def rd₅ (rd : ByteReader) : ByteReader := fun x =>
  if 0x100 ≤ x ∧ x < 0x110 then Y₂.encode[x - 0x100]? else rd x

def V₅ : AllocView := { V₄ with heap := V₄.heap.set 0x100 Y₂ }

def held₅ : Nat → Nat := fun q => held₄ q + (fun _ => 0) q - (fun _ => 0) q

def r₅ (rd : ByteReader) : RunState :=
  ⟨⟨V₅, rd₅ rd, held₅, [], [], [], [], [], [], []⟩, fun _ => 0,
      fun _ => False, fun _ => False, none⟩

theorem writes (rd : ByteReader) : WritesOnly rd (rd₅ rd) 0x100 Y.extent := fun x hx => by
  have : Y.extent = 16 := by decide
  simp only [rd₅]; split
  · omega
  · rfl

theorem objAt (rd : ByteReader) (h : ObjAt A rd 0x100 Y) : ObjAt A (rd₅ rd) 0x100 Y₂ := by
  have hlen : Y₂.encode.length = 16 := by decide
  refine ObjAt.of_encode (by have : Y₂.extent = Y.extent := by decide
                             rw [this]; exact h.1) (by decide) (by decide) fun i hi => ?_
  rw [hlen] at hi
  simp only [rd₅, show 0x100 ≤ 0x100 + i ∧ 0x100 + i < 0x110 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem (by omega)

theorem store (rd : ByteReader) : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) (r₄ rd) (r₅ rd) := by
  have hY : (r₄ rd).g.V.heap 0x100 = some Y := rfl
  have hoff : ∀ x, x ≠ 0x100 → (r₅ rd).g.V.heap x = (r₄ rd).g.V.heap x := fun x e => by
    show (if x = 0x100 then _ else _) = _
    exact ite_eq_right_iff.mpr fun h => absurd h e
  have hap : ∀ z o, (r₄ rd).g.V.heap z = some o → z ≠ 0x100 →
      0x100 + Y.extent ≤ z ∨ z + o.extent ≤ 0x100 := fun z o hz e => by
    have hm := mem_of_lookup (l := l₄) hz
    simp only [l₄, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · exact absurd rfl e
  have hch : ∀ x, (r₄ rd).g.Changed (r₅ rd).g x → x = 0x100 := fun x hx =>
    hx.elim (fun hne => Classical.byContradiction fun e => hne (hoff x e))
      fun hb => hb.eq_of_writes (writes rd) hap
  have hA : SlotAct 0x100 Y (r₄ rd).g.L Y₂ (r₅ rd).g.L (fun _ => 0) (fun _ => 0) :=
    SlotAct.store (y := 0x100) (o := Y) (L := (r₄ rd).g.L) (u := 0x80) (v := 1)
      (b' := .ctor ([0x80].set 0 1) []) (.ctor (i := 0) rfl) fun _ => List.mem_cons_self
  refine ⟨.slot (y := 0x100) (o' := Y₂) hY hA
      (by (try dsimp only [r₄, r₅]); decide) (by (try dsimp only [r₄, r₅]); decide) (fun h => absurd (retained_only (shape₄ rd) h) (by (try dsimp only [r₄, r₅]); decide))
      (show (1 : Int) = 1 from rfl) rfl (fun _ => Nat.zero_le _) rfl rfl rfl (writes rd)
      (objAt rd) rfl rfl (.inr (by (try dsimp only [r₄, r₅]); decide)) rfl rfl,
    fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x o _ _ hx => ?_, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h), fun y z _ _ hne => ?_,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + hf q ≤ held₄ q
    rw [held₄_eq]; have := hf_le q; omega
  · show 0 + 0 + hf q ≤ held₄ q
    rw [held₄_eq]; have := hf_le q; omega
  · rcases hx with hx | hx
    · obtain rfl : x = 0x100 := hch x hx
      exact .inr (.inl (.root (.inl (by (try dsimp only [r₄, r₅, GState.parkedHeld, GState.pendHeld, GState.markHeld, List.map_nil, List.sum_nil]); decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [Y₂, ObjBody.refs, ObjBody.fields, IsScalar] at hy
    · rw [hoff x e] at hx; rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := hch x hx
    (try dsimp only [r₄, r₅]); decide
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [Y₂, ObjBody.refs, ObjBody.fields, IsScalar] at hlt
    · rw [hoff x e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  · obtain rfl := stale_at (L := L₁ ++ []) (L' := []) (fun y' z' e => by simp [L₁, Ne.symm e]) hne
    exact ⟨.root (.inl (by (try dsimp only [r₄, r₅, GState.parkedHeld, GState.pendHeld, GState.markHeld, List.map_nil, List.sum_nil]); decide)), fun h => absurd (visible_only (shape₄ rd) rfl h) (by (try dsimp only [r₄, r₅]); decide)⟩

/-- **The whole release, from a laid-out reader**: the give-up, the drop
and the store are `OtherStep`s, each from a state of the discipline. In
the middle state `y` is a `stale` source, its word dangling after the
drop, and at the end `z` is gone, `y`'s slot holds `lean_box(0)` (in its
bytes too), the ledger is empty and the discipline holds. -/
example : ∃ rd, V₀.WF A rd ∧
    OtherStep A [] Q hf (fun _ => 0) (single 0x80) (r₀ rd) (r₁ rd) ∧
    OtherStep A [] Q hf (single 0x80) (fun _ => 0) (r₁ rd) (r₄ rd) ∧
    OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) (r₄ rd) (r₅ rd) ∧
    Discipline Q hf (r₄ rd) ∧ (r₄ rd).g.V.heap 0x80 = none ∧
      0 < (r₄ rd).g.L.count (.stale 0x100 0x80) ∧
    Discipline Q hf (r₅ rd) ∧ ObjAt A (r₅ rd).g.rd 0x100 Y₂ ∧ (r₅ rd).g.L = [] := by
  obtain ⟨rd, hV⟩ := wf
  have d₁ := ((giveUp rd).discipline (discipline₀ rd)).2.1
  have d₄ := ((dropStep hV).discipline d₁).2.1
  have d₅ := ((store rd).discipline d₄).2.1
  exact ⟨rd, hV, giveUp rd, dropStep hV, store rd, d₄, rfl, by dsimp only [r₄]; decide, d₅,
    objAt rd (hV.1.objAt (show V₀.heap 0x100 = some Y from rfl)), rfl⟩

end SlotReleaseRun

/-! ## The slot rule's byte premise, on a laid-out array only the call holds

An exclusive array (count 1, capacity 2, one boxed-scalar element) at
`0x200`, laid out by its encoding (`readerOf`), held by the call alone.
A same-word store (`SlotAct.store` of the element over itself) whose
bytes overwrite the byte at `0x220` in the unused capacity slot, which
no encoding pins, meets every premise of `EnvStepP.slot` but its byte
premise (`bad_of_premise`); the byte premise is false of it
(`bad_premise`), so the slot rule admits no such step. A store that
changes the element is a slot step (`store`; as another thread's step
it is ruled out by `OtherStep.notHeld`, the call holding the array).
The same byte change is an assumed step (`bad_assumed`):
`EnvStepP.assumed`'s byte rules are the encodings of what other
references see and the pending blocks' bytes, so a byte beyond every
encoding and outside the pending blocks may change under it, as its
docstring says; it is an in-place update too (`bad_update`, the element
stored over itself). Neither is another thread's step from `s₀`
(`bad_not_other`): `OtherStep.notHeld` is keyed to every byte of an
object's storage (`GState.Changed`), and the call holds the array. With
the call holding nothing the assumed rewrite is another thread's step
(`bad_other_free`), and a stutter is one with the call holding the
array (`stutter`). -/

namespace SlotBytes

def X : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [1])

def X₂ : Obj := (X.1, .array 2 ([1].set 0 3))

def l : List (Nat × Obj) := [(0x200, X)]

def hl : List (Nat × Nat) := [(0x200, 1)]

def hf : Nat → Nat := fun _ => 0

abbrev Q : Nat → Prop := fun _ => False

def V₀ : AllocView := ⟨.ofList l, [], [(0x200, 40)]⟩

/-- The array's encoding, and a byte `0x00` left in its unused capacity
at `0x220`. -/
def rd₀ : ByteReader := fun x => if x = 0x220 then some 0x00 else readerOf l x

/-- The unused capacity slot's first byte rewritten. -/
def rdBad : ByteReader := fun x => if x = 0x220 then some 0xAB else rd₀ x

/-- The element's word (`0x218`-`0x21f`) rewritten to `lean_box(1)`, every
other byte kept. -/
def rd₂ : ByteReader := fun x => if 0x218 ≤ x ∧ x < 0x220 then readerOf [(0x200, X₂)] x else rd₀ x

def held₁ : Nat → Nat := fun q => heldOf hl q + (fun _ => 0) q - (fun _ => 0) q

def s₀ : RunState := ⟨⟨V₀, rd₀, heldOf hl, [], [], [], [], [], [], []⟩, heldOf hl, fun _ => False,
  fun _ => False, none⟩

def sBad : RunState :=
  ⟨⟨{ V₀ with heap := V₀.heap.set 0x200 (X.1, .array 2 ([1].set 0 1)) }, rdBad, held₁, [], [], [],
    [], [], [], []⟩, heldOf hl, fun _ => False, fun _ => False, none⟩

def g₂ : GState := ⟨{ V₀ with heap := V₀.heap.set 0x200 X₂ }, rd₂, held₁, [], [], [], [], [], [], []⟩

/-- The caller holds nothing, so retains nothing. -/
theorem not_retained {g : GState} {x : Nat} (h : Retained hf g x) : False := by
  induction h with
  | root hr => exact absurd hr (Nat.lt_irrefl 0)
  | edge _ _ _ _ ih => exact ih

theorem discipline₀ : Discipline Q hf s₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (L := []) (D := []) (by decide),
    fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by show heldOf hl q + 0 ≤ heldOf hl q; omega
  committed := RunState.committed_of_nil rfl fun q => by show heldOf hl q + 0 ≤ heldOf hl q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [s₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s₀]) fun _ _ => by simp [s₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The array is laid out, in `rd₀` and after the rewrite of `0x220`. -/
theorem objAt₀ : ObjAt A rd₀ 0x200 X := by decide

theorem objAtBad : ObjAt A rdBad 0x200 X := by decide

/-- The rewrite is a byte change at `0x220`, inside the array's storage. -/
theorem bad_changed : rdBad ≠ rd₀ := fun h => absurd (congrFun h 0x220) (by decide)

/-- The byte overwritten was readable before. -/
example : rd₀ 0x220 = some 0x00 ∧ rdBad 0x220 = some 0xAB := by decide

theorem bad_writes : WritesOnly rd₀ rdBad 0x200 X.extent := fun x hx => by
  have : x ≠ 0x220 := by
    rcases hx with hx | hx
    · omega
    · have : X.extent = 40 := rfl
      omega
  simp [rdBad, this]

/-- The same-word store as a slot action: the ledger and the counts kept. -/
theorem act : SlotAct 0x200 X s₀.g.L (X.1, .array 2 ([1].set 0 1)) sBad.g.L (fun _ => 0)
    (fun _ => 0) :=
  SlotAct.store (u := 1) (v := 1) (.array (i := 0) rfl) fun h => absurd h (by decide)

/-- The step's byte premise is false: the bytes change, the object does not. -/
theorem bad_premise : ¬ (sBad.g.rd = s₀.g.rd ∨ (X.1, .array 2 ([1].set 0 1)) ≠ X) := by
  rintro (h | h)
  · exact bad_changed h
  · exact h rfl

/-- Every other premise of the slot rule holds: given the byte premise,
the rewrite would be a slot step. -/
theorem bad_of_premise (hb : sBad.g.rd = s₀.g.rd ∨ (X.1, .array 2 ([1].set 0 1)) ≠ X) :
    EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀.g sBad.g := by
  have hX : s₀.g.V.heap 0x200 = some X := rfl
  refine .slot (y := 0x200) hX act (by decide) id
      (fun h => ?_) (show (1 : Int) = 1 from rfl) rfl (fun _ => Nat.zero_le _) rfl rfl rfl
      bad_writes (fun _ => objAtBad) rfl rfl hb rfl rfl
  exact not_retained h

/-- The rewrite of `0x220` changes the array's storage
(`GState.ByteChanged`), whatever the heap after it. -/
theorem bad_byteChanged {g : GState} (hg : g.rd = rdBad) : s₀.g.ByteChanged g 0x200 :=
  ⟨X, rfl, fun h => absurd (h 0x220 (by decide) (by decide)) (by rw [hg]; decide)⟩

/-- **No step changing `0x220` is another thread's from `s₀`**, whatever
rule it is a step of (the assumed step `bad_assumed`, the update
`bad_update`, the slot step given its byte premise) and whatever else it
writes: the call holds the array, so `OtherStep.notHeld` rules out the
byte change. -/
theorem bad_not_other {c p : Nat → Nat} {s' : RunState} (hs : s'.g.rd 0x220 ≠ rd₀ 0x220)
    (h : OtherStep A [] Q hf c p s₀ s') : False :=
  absurd (h.notHeld 0x200 X rfl (by decide)
    (.inr ⟨X, rfl, fun hA => hs (hA 0x220 (by decide) (by decide))⟩)) (by decide)

/-- A store that changes the element, its word written: a slot step. -/
theorem store : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀.g g₂ := by
  have hX : s₀.g.V.heap 0x200 = some X := rfl
  have hA : SlotAct 0x200 X s₀.g.L X₂ g₂.L (fun _ => 0) (fun _ => 0) :=
    SlotAct.store (u := 1) (v := 3) (.array (i := 0) rfl) fun h => absurd h (by decide)
  refine .slot (y := 0x200) hX hA (by decide) id (fun h => ?_) (show (1 : Int) = 1 from rfl) rfl
    (fun _ => Nat.zero_le _) rfl rfl rfl (fun x hx => ?_) (fun _ => by decide) rfl rfl
    (.inr (by decide)) rfl rfl
  · exact not_retained h
  · have h1 : ¬ (0x218 ≤ x ∧ x < 0x220) := by have : X.extent = 40 := rfl; omega
    show (if 0x218 ≤ x ∧ x < 0x220 then _ else rd₀ x) = rd₀ x
    exact ite_eq_right_iff.mpr fun h => absurd h h1

/-- As another thread's step, the element store is ruled out: the call
holds the array. -/
example (h : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀ ⟨g₂, heldOf hl, fun _ => False,
    fun _ => False, none⟩) : False :=
  absurd (h.notHeld 0x200 X rfl (by decide) (.inl (by decide))) (by decide)

/-- The rewrite of `0x220` with the heap kept, as an assumed step. -/
def gBad : GState := ⟨V₀, rdBad, heldOf hl, [], [], [], [], [], [], []⟩

theorem bad_assumed : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀.g gBad := by
  refine .assumed (own := fun _ => 0) (fun _ => Nat.zero_le _) (fun x h => absurd rfl h)
    (funext fun q => by show heldOf hl q = heldOf hl q + 0 - 0; omega) (fun _ => Nat.zero_le _) id rfl rfl rfl (fun _ _ h h' => by
      change s₀.g.V.heap _ = _ at h'; rw [h] at h'; cases h') (fun x o h => ⟨o, h⟩) rfl rfl (fun x o o' h h' => by
      change s₀.g.V.heap _ = _ at h'; rw [h] at h'; cases h'; rfl)
    (fun _ _ h h' => by change s₀.g.V.heap _ = _ at h'; rw [h] at h'; cases h')
    (fun R _ hL => ?_) (fun _ h => by cases h) rfl rfl rfl rfl
  obtain ⟨⟨hat, hok, hdis⟩, hrest⟩ := hL
  refine ⟨⟨fun a o ha _ => ?_, hok, hdis⟩, ?_⟩
  · have : a = 0x200 := by
      by_cases e : a = 0x200
      · exact e
      · change (LeanHeap.ofList l) a = some o at ha
        simp [l, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at ha
    subst this; cases ha; exact objAtBad
  · obtain ⟨h1, h2, h3, h4, hw⟩ := hrest
    refine ⟨h1, h2, h3, h4, hw.of_eq_above fun x hx => ?_⟩
    have : x ≠ 0x220 := by have : 0x221 ≤ A.top := by decide
                           omega
    show rdBad x = rd₀ x
    simp [rdBad, this]


/-- The same rewrite as an in-place update (`UpdateStep`), the element
stored over itself: the array kept, `0x220` written. -/
theorem bad_update : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀.g sBad.g := by
  have hu : UpdateStep A Q (fun _ => 0) (fun _ => 0) s₀.g sBad.g 0x200 X (X.1, .array 2 ([1].set 0 1)) :=
    { obj := rfl
      act := .store (u := 1) (v := 1) (.array (i := 0) rfl)
      guard := rfl
      notQ := id
      notD := List.not_mem_nil
      noStale := fun _ => rfl
      consumed_le := fun _ => Nat.zero_le _
      recv := .inl (by decide)
      view := rfl
      held := rfl
      ledger := rfl
      D := rfl
      dels := rfl
      raw := rfl
      resv := rfl
      marks := rfl
      pend := rfl
      writes := bad_writes
      objAt := fun _ => objAtBad
      padded := fun _ _ _ h => by cases h }
  exact .update hu (hu.updateKeeps_of_keepQ rfl (UpdateAct.keepQ_of_refs hu.act fun _ hu => absurd hu (Nat.lt_irrefl 0)))

/-- As another thread's steps from `s₀`, the assumed rewrite and the
update are ruled out (`bad_not_other`). -/
example {c p : Nat → Nat} (h : OtherStep A [] Q hf c p s₀ ⟨gBad, heldOf hl, fun _ => False, fun _ => False, none⟩) :
    False := bad_not_other (by decide) h

example {c p : Nat → Nat} (h : OtherStep A [] Q hf c p s₀ sBad) : False := bad_not_other (by decide) h

/-- The rewrite changes only the array (`GState.Changed`): the heap is
kept and the array is the only object. -/
theorem bad_changed_eq {x : Nat} (hx : s₀.g.Changed gBad x) : x = 0x200 :=
  hx.elim (fun h => absurd rfl h) fun hb => by
    have hs := hb.present
    by_cases e : x = 0x200
    · exact e
    · change ((LeanHeap.ofList l) x).isSome = true at hs
      simp [l, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at hs

/-- The state before the rewrite, the call holding nothing: the array
is another thread's alone. -/
def t₀ : RunState := ⟨s₀.g, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **The same rewrite is another thread's step when the call does not
hold the array**: the byte rule asks only that the call and the caller
hold no reference to a changed unshared object, and that the changed
object be `OtherAccessible`, reached through the other threads'
references taken together (the assumed step names no single writer). -/
theorem bad_other_free : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) t₀
    ⟨gBad, fun _ => 0, fun _ => False, fun _ => False, none⟩ := by
  refine ⟨bad_assumed, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun _ _ _ _ _ => rfl, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
    OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + 0 + 0 ≤ heldOf hl q; omega
  · show 0 + 0 + 0 + 0 ≤ heldOf hl q; omega
  · rcases hx with hx | hx
    · obtain rfl := bad_changed_eq hx
      exact .inr (.inl (.root (.inl (show 0 + 0 < heldOf hl 0x200 by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · rw [show t₀.g.V.heap x = some o' from hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · change V₀.heap x = some o' at ho'; change V₀.heap x = some o at ho
    rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- **A stutter is another thread's step** with the call holding the
array: nothing changes (`GState.not_changed`), so the byte rule asks
nothing. -/
theorem stutter : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀ s₀ := by
  have hE : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s₀.g s₀.g :=
    .assumed (own := fun _ => 0) (fun _ => Nat.zero_le _) (fun x h => absurd rfl h)
      (funext fun q => by show heldOf hl q = heldOf hl q + 0 - 0; omega) (fun _ => Nat.zero_le _) id
      rfl rfl rfl (fun _ _ h h' => by rw [h] at h'; cases h') (fun x o h => ⟨o, h⟩) rfl rfl
      (fun x o o' h h' => by rw [h] at h'; cases h'; rfl) (fun _ _ h h' => by rw [h] at h'; cases h')
      (fun _ _ h => h) (fun _ _ _ _ _ => rfl) rfl rfl rfl rfl
  refine ⟨hE, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x _ _ _ hx => absurd hx (GState.not_changed rfl rfl x),
    fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
    OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + heldOf hl q + 0 + 0 ≤ heldOf hl q; omega
  · show 0 + heldOf hl q + 0 + 0 ≤ heldOf hl q; omega
  · rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  · rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

end SlotBytes

/-! ## The byte rule on access, apart from `notHeld`

The `SlotBytes` array at `0x200` reached only through a constructor
`C` at `0x100` that the call holds: no thread holds a reference to the
array itself, so `OtherStep.notHeld` asks nothing of it, and nothing
the other threads hold reaches it. Rewriting the array's unused-capacity
byte `0x220` is then no other thread's step (`reach_not_other`), ruled
out by `OtherStep.access`'s byte clause alone. The reader is `SlotBytes`'
(not an encoding of `C`): the claim is a rejection, for any step from
this state. -/

namespace SlotBytesReach

open SlotBytes (X rd₀ hf Q)

def C : Obj := (⟨1, 0, 0, 0⟩, .ctor [0x200] [])

def l : List (Nat × Obj) := [(0x100, C), (0x200, X)]

def hl : List (Nat × Nat) := [(0x100, 1)]

def V₀ : AllocView := ⟨.ofList l, [], [(0x100, 16), (0x200, 40)]⟩

/-- The call holds `C`, no thread the array. -/
def u₀ : RunState := ⟨⟨V₀, rd₀, heldOf hl, [], [], [], [], [], [], []⟩, heldOf hl, fun _ => False,
  fun _ => False, none⟩

theorem reach_false {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop}
    (h0 : ∀ r, ¬ roots r) {x : Nat} (h : OwnedReach H L P roots x) : False := by
  induction h with
  | root hr => exact h0 _ hr
  | edge _ _ _ _ ih => exact ih

/-- The other threads reach nothing: they hold no reference, and no
object is persistent. -/
theorem not_otherAccessible {x : Nat} : ¬ OtherAccessible hf u₀ x := reach_false fun r hr => by
  rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
  · exact absurd hr (by show ¬ (heldOf hl r + 0 + 0 < heldOf hl r); omega)
  · have hm := mem_of_lookup (l := l) ho
    simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h0 (by decide)

/-- The array is the call's to reach (through `C`), not held: `notHeld`
is silent on it. -/
example : u₀.mine 0x200 + hf 0x200 = 0 := rfl

/-- The call reaches the array, by `C`'s owning edge from the call's
reference to `C`. -/
example : CallAccessible hf u₀ 0x200 :=
  .edge (y := 0x100) (o := C) (.root (.inl (by decide))) rfl (by decide) trivial

/-- **No step changing `0x220` is another thread's from `u₀`**: the array
is not `OtherAccessible`, not on or reached from the deletion list, not
reserved and not reached by parked references, so `OtherStep.access`'s
byte clause (`GState.Changed`) rejects the byte change. -/
theorem reach_not_other {c p : Nat → Nat} {s' : RunState} (hs : s'.g.rd 0x220 ≠ rd₀ 0x220)
    (h : OtherStep A [] Q hf c p u₀ s') : False := by
  rcases h.access 0x200 (.inl (.inr ⟨X, rfl, fun hA => hs (hA 0x220 (by decide) (by decide))⟩)) with
    h0 | ho | ⟨-, hd⟩ | ⟨-, hr⟩ | ⟨-, hp⟩ | ⟨-, op, hop, -⟩
  · exact absurd h0 (by decide)
  · exact not_otherAccessible ho
  · exact reach_false (fun r hr => List.not_mem_nil hr) hd
  · exact GState.not_reserved_nil rfl _ hr
  · exact reach_false (fun r hr => Nat.lt_irrefl 0 hr) hp
  · exact List.not_mem_nil hop

/-- The `SlotBytes` assumed rewrite, from `u₀`'s state, is ruled out. -/
example {c p : Nat → Nat}
    (h : OtherStep A [] Q hf c p u₀ ⟨{ u₀.g with rd := SlotBytes.rdBad }, heldOf hl, fun _ => False,
      fun _ => False, none⟩) : False :=
  reach_not_other (by decide) h

end SlotBytesReach

/-! ## The reservation's byte frame

The `SlotBytes` array at `0x200`, the call holding nothing (as in
`SlotBytes.t₀`, from which the rewrite of `0x220` is another thread's
step, `SlotBytes.bad_other_free`), but now reserved by another thread's
marking in progress. No other thread's step changes `0x220` then
(`reserved_not_other`): `OtherStep.reserved` asks a byte change of a
reserved object to be the marking's own step, which writes only the
count words of what it marks (`MarkSplit.writes`), and `0x220` is no
count word; nor is it a failed record's cleanup, the record being in
progress. The state is synthetic, outside `Discipline`: the record parks
no reference (`parked` zero), so the one held reference still makes the
array `OtherAccessible`, against `Discipline.reservedPrivate`. That
isolates `OtherStep.reserved`: the access rule alone would admit the
rewrite, as from `SlotBytes.t₀`. -/

namespace SlotBytesReserved

open SlotBytes (X rd₀ V₀ hl hf Q)

/-- Another thread's marking in progress, reserving the array. -/
def mk : Marking := { root := 0x200, res := [0x200], todo := [], cap := 0, reqs := [], done := [] }

def w₀ : RunState := ⟨⟨V₀, rd₀, heldOf hl, [], [], [], [], [], [mk], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

theorem reserved : w₀.g.Reserved 0x200 := ⟨mk, List.mem_singleton_self _, List.mem_singleton_self _⟩

/-- **No step changing `0x220` is another thread's from `w₀`.** -/
theorem reserved_not_other {c p : Nat → Nat} {s' : RunState} (hs : s'.g.rd 0x220 ≠ rd₀ 0x220)
    (h : OtherStep A [] Q hf c p w₀ s') : False := by
  rcases h.reserved 0x200 reserved
      (.inl (.inr ⟨X, rfl, fun hA => hs (hA 0x220 (by decide) (by decide))⟩)) with hw | ⟨-, hn⟩
  · obtain ⟨N, -, hN, hMW, -⟩ := hw.writes
    refine hs (hMW.2.1 0x220 fun c hc => ?_)
    obtain ⟨-, -, -, ⟨o, ho, -⟩, -⟩ := hN c hc
    have : c = 0x200 := by
      by_cases e : c = 0x200
      · exact e
      · change (LeanHeap.ofList SlotBytes.l) c = some o at ho
        simp [SlotBytes.l, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at ho
    subst this; exact .inr (by decide)
  · exact hn mk (List.mem_singleton_self _) rfl (List.mem_singleton_self _)

/-- The `SlotBytes` assumed rewrite, from `w₀`'s state, is ruled out. -/
example {c p : Nat → Nat}
    (h : OtherStep A [] Q hf c p w₀ ⟨{ w₀.g with rd := SlotBytes.rdBad }, fun _ => 0, fun _ => False,
      fun _ => False, none⟩) : False :=
  reserved_not_other (by decide) h

end SlotBytesReserved

/-! ## A parked lender reference is no other thread's root

The `SlotBytes` array at `0x200`, multi-threaded at count `-1`, the call
and its caller holding nothing: another thread is paused in its
`lean_inc` of the array (`PendingOp.acquire 0x200 1 (.parked 0x200)`, one
`incPending 0x200`), lent by its own reference. The state is in the
global invariant (`inv`) with its operation well formed (`pendWF`); the
array's two references are the parked lender's and the pending result
(both discounts of `OtherAccessible`'s root). The other threads use no
reference to it, so it is not `OtherAccessible` (`not_otherAccessible`),
and no other thread's step changes its byte `0x220` but the paused
operation's own (`lender_not_other`): a thread that did would use the
paused thread's pointer without an increment of its own, outside the
claim (`CrossBorrow.lean`). -/

namespace SlotBytesLender

open SlotBytes (hf Q)
open SlotBytesReach (reach_false)

/-- The array, multi-threaded at count `-1`. -/
def Xm : Obj := (⟨-1, 0, 0, Layout.tagArray⟩, .array 2 [1])

def l : List (Nat × Obj) := [(0x200, Xm)]

/-- Its encoding, and a byte `0x00` left in its unused capacity at `0x220`. -/
def rd : ByteReader := fun x => if x = 0x220 then some 0x00 else readerOf l x

/-- Another thread's `lean_inc` of the array, paused after its guard,
lent by that thread's own reference to it. -/
def op : PendingOp := .acquire 0x200 1 (.parked 0x200)

/-- The array's references: the paused thread's, parked, and its result,
pending. -/
def v₀ : RunState := ⟨⟨⟨.ofList l, [], [(0x200, 40)]⟩, rd, heldOf [(0x200, 2)], [.incPending 0x200],
  [], [], [], [], [], [op]⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem inv : v₀.g.Inv :=
  ⟨globalCount_of_check (l := l) (hl := [(0x200, 2)]) (L := [.incPending 0x200]) (by decide),
    fun _ h => by cases h⟩

theorem pendWF : v₀.g.PendingWF :=
  ⟨fun a => by
      by_cases e : a = 0x200
      · subst e; decide
      · simp [v₀, GState.pendAcq, op, PendingOp.acquires, e, Ne.symm e],
    (fun op' hop => by
      simp only [v₀, List.mem_singleton] at hop; subst hop
      exact ⟨by decide, rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩),
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩

/-- Both discounts at once: the parked reference and the pending result
are the array's two. -/
example : v₀.g.parkedHeld 0x200 = 1 ∧ v₀.g.L.count (.incPending 0x200) = 1 ∧
    v₀.g.held 0x200 = 2 := by decide

theorem not_otherAccessible {x : Nat} : ¬ OtherAccessible hf v₀ x := reach_false fun r hr => by
  rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
  · by_cases e : r = 0x200
    · subst e; exact absurd hr (by decide)
    · have : heldOf [(0x200, 2)] r = 0 := by simp [heldOf, List.lookup, beq_false_of_ne e]
      change _ < heldOf [(0x200, 2)] r at hr; omega
  · by_cases e : r = 0x200
    · subst e; cases ho; exact absurd h0 (by decide)
    · change (LeanHeap.ofList l) r = some o at ho
      simp [l, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at ho

/-- **No step changing `0x220` is another thread's from `v₀`**, but the
paused acquisition's own (`PendStep`, which `OtherStep.access` admits on
what the operation reaches, `GState.OpReach`): the array is reached by
no reference the other threads use (its references are the paused
thread's), and is not on or reached from the deletion list, reserved, or
reached by a marking's parked references. -/
theorem lender_not_other {c p : Nat → Nat} {s' : RunState} (hs : s'.g.rd 0x220 ≠ rd 0x220)
    (h : OtherStep A [] Q hf c p v₀ s') : PendStep A c p v₀.g s'.g := by
  rcases h.access 0x200 (.inl (.inr ⟨Xm, rfl, fun hA => hs (hA 0x220 (by decide) (by decide))⟩)) with
    h0 | ho | ⟨-, hd⟩ | ⟨-, hr⟩ | ⟨-, hp⟩ | ⟨hps, -⟩
  · exact absurd h0 (by decide)
  · exact (not_otherAccessible ho).elim
  · exact (reach_false (fun r hr => List.not_mem_nil hr) hd).elim
  · exact (GState.not_reserved_nil rfl _ hr).elim
  · exact (reach_false (fun r hr => Nat.lt_irrefl 0 hr) hp).elim
  · exact hps

end SlotBytesLender

/-! ## A ref's write, from a laid-out reader (`EnvStepP.write`'s bytes)

A multi-threaded ref at `0x300` holding `lean_box(0)`, laid out by its
encoding. `Ref.set` of `lean_box(1)` (the compiled code's
`lean_st_ref_swap`, its result discarded), its word written, is a
write step (`set`), its byte premise met by the changed body. A write
of the same word changes no byte of an encoded ref
(`ObjAt.bytes_eq_of_ref`, `same_word`), so the write rule's byte
premise excludes only a byte change at an object the reader does not
encode. -/

namespace RefWriteBytes

open SlotBytes (hf Q not_retained)

def R : Obj := (⟨-1, 16, 0, OpaqueKind.ref.tag⟩, .sealed .ref 16 [1])

def R₂ : Obj := (R.1, .sealed .ref 16 [3])

def l : List (Nat × Obj) := [(0x300, R)]

def hl : List (Nat × Nat) := [(0x300, 1)]

def g₀ : GState := ⟨⟨.ofList l, [], [(0x300, 16)]⟩, readerOf l, heldOf hl, [], [], [], [], [], [], []⟩

def g₁ : GState :=
  ⟨{ g₀.V with heap := g₀.V.heap.set 0x300 (R.1, R₂.2) }, readerOf [(0x300, R₂)],
    fun q => heldOf hl q + 0 - 0, [], [], [], [], [], [], []⟩

theorem objAt₀ : ObjAt A g₀.rd 0x300 R := by decide

/-- `Ref.set` of `lean_box(1)` (`lean_st_ref_swap`): a write step, its bytes the new word's. -/
theorem set : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) g₀ g₁ := by
  refine .write (x := 0x300) (o := R) (b := R₂.2) rfl .ref (by decide) id (.inl not_retained) rfl
    (fun y => ?_) (fun y => ?_) (fun _ => Nat.zero_le _) rfl (fun _ => rfl) rfl rfl rfl
    (fun _ y h => absurd h (Nat.lt_irrefl 0)) (fun x hx => ?_) (fun _ => by decide) rfl rfl
    (.inr (by decide)) rfl rfl (fun _ _ h => by cases h)
  · show 0 = (ObjBody.refs (.sealed .ref 16 [3])).count y
    rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide]; rfl
  · show 0 = (ObjBody.refs (.sealed .ref 16 [1])).count y
    rw [show ObjBody.refs (.sealed .ref 16 [1]) = [] by decide]; rfl
  · have h1 : ¬ (0x300 ≤ x ∧ x < 0x300 + R.encode.length) := by
      have : R.encode.length = 16 := by decide
      have : R.extent = 16 := rfl
      omega
    have h2 : ¬ (0x300 ≤ x ∧ x < 0x300 + R₂.encode.length) := by
      have : R₂.encode.length = 16 := by decide
      have : R.extent = 16 := rfl
      omega
    show readerOf [(0x300, R₂)] x = readerOf l x
    simp [readerOf, l, List.find?, h1, h2]

/-- A same-word write keeps every byte of the laid-out ref: any reader
after it that writes only the ref's storage and still encodes it is
`g₀`'s. -/
theorem same_word {rd' : ByteReader} (h' : ObjAt A rd' 0x300 R)
    (hw : WritesOnly g₀.rd rd' 0x300 R.extent) : rd' = g₀.rd :=
  ObjAt.bytes_eq_of_ref rfl objAt₀ h' hw

end RefWriteBytes

/-! ## A compacted region loaded during a call: another thread's step

In `RefInStruct`'s state (in the discipline, the ref `r` a `stale`
source), another thread reads a compacted region (`lean_compacted_region_read`):
a constructor `P` (at `0x400`) holding a constructor `w` (at `0x500`),
both persistent from the start (`m_rc = 0`), with no marking, and in no
allocation record. It is an assumed step, whose fresh objects are shared
with references only to shared ones off the deletion list, and an
`OtherStep`; the state after it is in the discipline. `P` and `w` are
visible after it (a fresh shared root, and its owning edge), and the
source `r` is not. -/

namespace RegionLoad

open RefInStruct (callV callV_le hl L)

def P : Obj := (⟨0, 16, 1, 0⟩, .ctor [0x500] [])

def w : Obj := (⟨0, 8, 0, 0⟩, .ctor [] [])

theorem P_refs : P.2.refs = [0x500] := rfl

theorem w_refs : w.2.refs = [] := rfl

theorem P_only {z : Nat} (hz : 0 < P.2.refs.count z) : z = 0x500 :=
  Classical.byContradiction fun e => by
    rw [P_refs, List.count_eq_zero_of_not_mem (by simpa using e)] at hz
    exact Nat.lt_irrefl 0 hz

def l' : List (Nat × Obj) := RefInStruct.l ++ [(0x400, P), (0x500, w)]

def V' : AllocView := { RefInStruct.V with heap := .ofList l' }

theorem inv' : GlobalInv V' (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

def s' (rd : ByteReader) : RunState := ⟨⟨V', rd, heldOf hl, L, [], [], [], [], [], []⟩, callV,
    fun _ => False, fun _ => False, none⟩

theorem heap_eq {x : Nat} (h4 : x ≠ 0x400) (h5 : x ≠ 0x500) :
    V'.heap x = RefInStruct.V.heap x := by
  by_cases h1 : x = 0x100
  · subst h1; rfl
  by_cases h2 : x = 0x200
  · subst h2; rfl
  by_cases h3 : x = 0x300
  · subst h3; rfl
  simp only [V', RefInStruct.V, RefInStruct.Vc, LeanHeap.ofList, l', RefInStruct.l,
    RefInStruct.lc, List.cons_append, List.nil_append, List.lookup, beq_false_of_ne h1,
    beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5]

/-- What the step changes is the region's objects. -/
theorem fresh {x : Nat} (hx : V'.heap x ≠ RefInStruct.V.heap x) : x = 0x400 ∨ x = 0x500 := by
  by_cases h4 : x = 0x400
  · exact .inl h4
  by_cases h5 : x = 0x500
  · exact .inr h5
  exact absurd (heap_eq h4 h5) hx

theorem old_none {x : Nat} (h : x = 0x400 ∨ x = 0x500) : RefInStruct.V.heap x = none := by
  rcases h with rfl | rfl <;> rfl

/-- An object the step keeps is unchanged. -/
theorem kept {x : Nat} {o : Obj} (ho : RefInStruct.V.heap x = some o) : V'.heap x = some o := by
  by_cases h : x = 0x400 ∨ x = 0x500
  · rw [old_none h] at ho; cases ho
  · rw [heap_eq (fun e => h (.inl e)) (fun e => h (.inr e)), ho]

theorem apart {x : Nat} {o' : Obj} (h : x = 0x400 ∨ x = 0x500) (ho' : V'.heap x = some o') :
    RefInStruct.V.Apart x o'.extent := by
  refine ⟨fun a o ha => ?_, fun b hb => by simp [RefInStruct.V, RefInStruct.Vc] at hb,
    fun b hb => ?_⟩
  · have key : ∀ p ∈ RefInStruct.l, ∀ q ∈ [(0x400, P), (0x500, w)],
        q.1 + q.2.extent ≤ p.1 ∨ p.1 + p.2.extent ≤ q.1 := by decide
    rcases h with rfl | rfl <;> cases ho' <;>
      first
      | exact key (a, o) (mem_of_lookup ha) (0x400, P) (by simp)
      | exact key (a, o) (mem_of_lookup ha) (0x500, w) (by simp)
  · have key : ∀ b ∈ RefInStruct.V.blocks, ∀ q ∈ [(0x400, P), (0x500, w)],
        q.1 + q.2.extent ≤ b.1 ∨ b.1 + b.2 ≤ q.1 := by decide
    rcases h with rfl | rfl <;> cases ho' <;>
      first
      | exact key b hb (0x400, P) (by simp)
      | exact key b hb (0x500, w) (by simp)

/-- An allocation view over a finite heap, with no pending block, is
consistent with a reader that encodes the heap, when its blocks pass the
checks. -/
theorem wf_of {V : AllocView} {l : List (Nat × Obj)} {rd : ByteReader} (hh : V.heap = .ofList l)
    (hp : V.pending = []) (h : Encodes A (.ofList l) rd) (hW : rd.Within A)
    (hnd : (V.blocks.map (·.1)).Nodup)
    (key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2) :
    V.WF A rd := by
  refine ⟨hh ▸ h, by simp [hp], by simp [hp], hnd, fun b hb => ?_, hW⟩
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  rw [hh]
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, rfl, by simpa using k1⟩
  · simp [hp] at hq

/-- A reader encoding the heap with the region in it lays out the state
both before the load (where the region's storage is not yet an
object's) and after it. -/
theorem wf' : ∃ rd, RefInStruct.V.WF A rd ∧ V'.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := l') (by decide) (by decide)
  have h' := ((encodes_ofList_iff (by decide) rd).mp h).1
  have hl : Encodes A (.ofList RefInStruct.l) rd :=
    (encodes_ofList_iff (by decide) rd).mpr
      ⟨fun p hp => h' p (List.mem_append_left _ hp), by decide, by decide⟩
  exact ⟨rd, wf_of rfl rfl hl hW (by decide) (by decide),
    wf_of rfl rfl h hW (by decide) (by decide)⟩

/-- **The region's load, an `OtherStep`**, into a state of the
discipline: `P` and `w` are visible after it, the source `r` not. Its
bytes keep the layout: a reader encoding the heap with the region in it
lays out the state before and after it (`wf'`), which is the assumed
step's layout premise. -/
example : ∃ rd, (RefInStruct.sr rd).g.V.Laid A rd ∧ V'.Laid A rd ∧
    OtherStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0) (RefInStruct.sr rd)
      (s' rd) ∧ Discipline (fun _ => False) (fun _ => 0) (s' rd) ∧
      Visible (fun _ => 0) (s' rd) 0x400 ∧ Visible (fun _ => 0) (s' rd) 0x500 ∧
      ¬ Visible (fun _ => 0) (s' rd) 0x200 := by
  obtain ⟨rd, hV, hV'⟩ := wf'
  refine ⟨rd, hV.laid, hV'.laid, ?_⟩
  have hE : EnvStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (RefInStruct.sr rd).g (s' rd).g := by
    refine .assumed (own := fun _ => 0) (fun _ => Nat.zero_le _)
      (fun x hx => .inl (old_none (fresh hx))) rfl (fun _ => Nat.zero_le _) (fun _ => inv') rfl rfl rfl
      (fun x o' hx ho' => ?_) (fun x o ho => ⟨o, kept ho⟩) rfl rfl (fun x o o' ho ho' => ?_)
      (fun x o' hx ho' => ?_) (fun _ _ _ => hV'.laid.laidOff) (fun _ _ _ _ _ => rfl) rfl rfl rfl rfl
    · change V'.heap x = some o' at ho'
      change RefInStruct.V.heap x = none at hx
      refine apart ?_ ho'
      refine Classical.byContradiction fun h => ?_
      have : V'.heap x = RefInStruct.V.heap x := heap_eq (fun e => h (.inl e)) (fun e => h (.inr e))
      rw [this] at ho'; exact absurd (hx.symm.trans ho') (by simp)
    · change V'.heap x = some o' at ho'
      change RefInStruct.V.heap x = some o at ho
      rw [kept ho] at ho'; cases ho'; rfl
    · change V'.heap x = some o' at ho'
      change RefInStruct.V.heap x = none at hx
      have hx' : x = 0x400 ∨ x = 0x500 := Classical.byContradiction fun h => by
        rw [heap_eq (fun e => h (.inl e)) (fun e => h (.inr e))] at ho'
        exact absurd (hx.symm.trans ho') (by simp)
      rcases hx' with rfl | rfl <;> cases ho' <;> refine ⟨rfl, fun z hz => ?_⟩
      · obtain rfl := P_only hz
        exact ⟨w, rfl, rfl, by simp [RefInStruct.sr, RefInStruct.src], GState.not_marked_nil rfl _⟩
      · rw [w_refs] at hz; exact absurd hz (Nat.lt_irrefl 0)
  have hstep : OtherStep A [] (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (RefInStruct.sr rd) (s' rd) := by
    refine ⟨hE, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
      fun x o ho _ hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
      OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl, GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
    · have := callV_le q; show 0 + callV q + 0 ≤ heldOf hl q; omega
    · have := callV_le q; show 0 + callV q + 0 ≤ heldOf hl q; omega
    · rcases hx with hx | hx
      · exact .inl (old_none (fresh (hx.heap_of_rd rfl)))
      · exact absurd hx (Nat.lt_irrefl 0)
    · change V'.heap x = some o' at hx
      by_cases h : x = 0x400 ∨ x = 0x500
      · have hy0 : ((RefInStruct.V.heap x).map fun o => o.2.refs.count y).getD 0 = 0 := by
          rw [old_none h]; rfl
        change _ < _ at hy
        rw [show (RefInStruct.sr rd).g.V.heap x = RefInStruct.V.heap x from rfl, hy0] at hy
        rcases h with rfl | rfl <;> cases hx
        · obtain rfl := P_only hy; exact .inl rfl
        · rw [w_refs] at hy; exact absurd hy (Nat.lt_irrefl 0)
      · rw [heap_eq (fun e => h (.inl e)) (fun e => h (.inr e))] at hx
        rw [show (RefInStruct.sr rd).g.V.heap x = RefInStruct.V.heap x from rfl, hx] at hy
        exact absurd hy (Nat.lt_irrefl _)
    · exact absurd (kept ho) (by rw [← ho]; exact hne.heap_of_rd rfl)
    · change V'.heap x = some o' at ho'
      rw [kept ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  have hv : Visible (fun _ => 0) (s' rd) 0x400 := .root (.inr ⟨⟨P, rfl, rfl, .inr (GState.not_marked_nil rfl _)⟩, by simp [s']⟩)
  have hd := (hstep.discipline (RefInStruct.discipline rd)).2.1
  refine ⟨hstep, hd, hv, .edge hv rfl (show L.count _ < P.2.refs.count 0x500 by decide) trivial,
    fun h => ?_⟩
  have h0 : L.count (.stale 0x200 0x300) = 0 := hd.noStale h 0x300
  exact absurd h0 (by decide)

end RegionLoad


/-! ## A `stale` source being deleted

`GlobalInv`'s tests' `outlived`, on a view: a constructor `P₁` (at
`0x100`) on the deletion worklist as its sole node, its header's count
zeroed (`set_next(P₁, nullptr)`), its drop of its field done (the edge
`stale`), the field's object freed by another thread's deletion (a
`stale` edge may outlive its target). The state is in the discipline,
whatever the header: the field's source is being deleted. A persistent
root of the bridge is off the deletion list, so `P₁`, which reads as
persistent, is no root, and nothing the call reads is on the list. -/

namespace DeletingSource

/-- `P₁`, its header's count zeroed by the worklist. -/
def P₁ : Obj := (⟨0, 0, 1, 0⟩, .ctor [0x300] [])

def l : List (Nat × Obj) := [(0x100, P₁)]

def sd : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x100, 16)]⟩, fun _ => none, heldOf [], [.stale 0x100 0x300], [0x100],
    [⟨some (0x100, 1), [], none⟩], [], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **A `stale` source being deleted, its header zeroed**: in the
discipline. -/
theorem discipline : Discipline (fun _ => False) (fun _ => 0) sd where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := []) (D := [0x100]) (by decide), fun a h => by
    obtain rfl : a = 0x100 := List.mem_singleton.mp h
    exact ⟨16, List.mem_singleton_self _⟩⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun _ => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions :=
    { perm := by simp [sd, DelRun.nodes]
      active := fun r hr a k ha => by
        simp only [sd, List.mem_singleton] at hr; subst hr
        simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
        refine ⟨DeletingSource.P₁, rfl, by decide, fun x => ?_⟩
        by_cases e : x = 0x300
        · subst e; decide
        · simp [sd, DeletingSource.P₁, delRefs, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm e]
      queued := by simp [sd]
      packed := by simp [sd, Packable]
      kind := fun a ha o ho => by
        simp only [sd, List.mem_singleton] at ha; subst ha; cases ho
        exact fun _ _ => ⟨nofun, nofun⟩ }
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sd, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inl (List.mem_singleton_self _)
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sd]) fun _ _ => by simp [sd]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- `P₁` reads as persistent, but it is no root of `CallAccessible`, nor
reached: a persistent root is off the deletion list, which `P₁` is not
(the bridge's `hroots` asks the same). -/
example : ¬ CallAccessible (fun _ => 0) sd 0x100 ∧ 0x100 ∈ sd.g.D := by
  refine ⟨fun h => ?_, List.mem_singleton_self _⟩
  cases h with
  | root hr =>
    rcases hr with hr | ⟨-, hD⟩
    · exact absurd hr (Nat.lt_irrefl 0)
    · exact hD (List.mem_singleton_self _)
  | @edge y _ o _ hy hlt _ =>
    by_cases e : y = 0x100
    · subst e; cases hy; simp [P₁, ObjBody.refs, ObjBody.fields, IsScalar] at hlt
    · simp [sd, l, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at hy

/-- A call state over this heap holding nothing, with no globals: what
it reads (nothing) is `CallAccessible` and off the deletion list. -/
example (rd : ByteReader) {x : Nat}
    (h : (⟨sd.g.V, rd, fun _ => 0, [], []⟩ : CallState).Reads (fun _ => False) x) :
    CallAccessible (fun _ => 0) sd x ∧ x ∉ sd.g.D :=
  h.callAccessible_of_discipline discipline rfl fun _ hq => by
    rcases hq with hq | hq
    · exact absurd hq (Nat.lt_irrefl 0)
    · exact hq.elim

end DeletingSource

/-! ## A deletion beside the call's reads

The worklist's node `P₁` (at `0x100`, its header zeroed) has dropped its
field `w` (at `0x300`), whose remaining reference the call holds; the
edge from `P₁` is `stale`. The call reads `w` and stops there: `w` has
no fields, and `P₁`, on the deletion list, is not read. -/

namespace DeletingBeside

open DeletingSource (P₁)

/-- The field, now the call's. -/
def w : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x100, P₁), (0x300, w)]

def hl : List (Nat × Nat) := [(0x300, 1)]

def sd : RunState :=
  ⟨⟨⟨.ofList l, [], [(0x100, 16), (0x300, 8)]⟩, fun _ => none, heldOf hl, [.stale 0x100 0x300],
    [0x100], [⟨some (0x100, 1), [], none⟩], [], [], [], []⟩, heldOf hl, fun _ => False, fun _ => False, none⟩

theorem discipline : Discipline (fun _ => False) (fun _ => 0) sd where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (D := [0x100]) (by decide), fun a h => by
    obtain rfl : a = 0x100 := List.mem_singleton.mp h
    exact ⟨16, List.mem_cons_self⟩⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun _ => Nat.le_refl _
  committed := RunState.committed_of_nil rfl fun _ => Nat.le_refl _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  deletions :=
    { perm := by simp [sd, DelRun.nodes]
      active := fun r hr a k ha => by
        simp only [sd, List.mem_singleton] at hr; subst hr
        simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
        refine ⟨DeletingSource.P₁, rfl, by decide, fun x => ?_⟩
        by_cases e : x = 0x300
        · subst e; decide
        · simp [sd, DeletingSource.P₁, delRefs, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm e]
      queued := by simp [sd]
      packed := by simp [sd, Packable]
      kind := fun a ha o ho => by
        simp only [sd, List.mem_singleton] at ha; subst ha; cases ho
        exact fun _ _ => ⟨nofun, nofun⟩ }
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sd, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inl (List.mem_singleton_self _)
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [sd]) fun _ _ => by simp [sd]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The call state: the call holds `w`. -/
def csd (rd : ByteReader) : CallState := ⟨sd.g.V, rd, heldOf hl, [], []⟩

/-- **The call reads `w`, and nothing on the deletion list**: by the
bridge, every read is `CallAccessible` and off the list, so `P₁` is not
read. -/
example (rd : ByteReader) :
    (csd rd).Reads (fun _ => False) 0x300 ∧ CallAccessible (fun _ => 0) sd 0x300 ∧
      ¬ (csd rd).Reads (fun _ => False) 0x100 := by
  have hb : ∀ {x}, (csd rd).Reads (fun _ => False) x → CallAccessible (fun _ => 0) sd x ∧ x ∉ sd.g.D :=
    fun h => h.callAccessible_of_discipline discipline rfl fun q hq => by
      rcases hq with hq | hq
      · exact .inl (by simpa [sd, csd] using hq)
      · exact hq.elim
  have hr : (csd rd).Reads (fun _ => False) 0x300 := .root (.inl (show 0 < heldOf hl 0x300 by decide))
  exact ⟨hr, (hb hr).1, fun h => (hb h).2 (List.mem_singleton_self _)⟩

end DeletingBeside

/-! ## The bridge's root premise

A declared global another thread holds, at a tracked count, with no
edges: read by the call rules (a root, `G`), not `CallAccessible`. The
bridge needs each global held by the call or its caller, or persistent
(`hroots`). -/

namespace GlobalRoot

open LeanObjectModelTests.RelyAccounting.Stale (leaf)

def Vg : AllocView := ⟨.ofList [(0x800, leaf)], [], [(0x800, 8)]⟩

def sg (rd : ByteReader) : RunState := ⟨⟨Vg, rd, heldOf [(0x800, 1)], [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

def csg (rd : ByteReader) : CallState := ⟨Vg, rd, fun _ => 0, [], []⟩

theorem global_read (rd : ByteReader) : (csg rd).Reads (· = 0x800) 0x800 := .root (.inr rfl)

theorem global_not_reached (rd : ByteReader) : ¬ CallAccessible (fun _ => 0) (sg rd) 0x800 := by
  intro h
  cases h with
  | root hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · simp [sg] at hr
    · cases ho; exact absurd h0 (by decide)
  | @edge y _ o _ hy hlt _ =>
    by_cases e : y = 0x800
    · subst e; cases hy; simp [sg, leaf, ObjBody.refs, ObjBody.fields] at hlt
    · simp [sg, Vg, LeanHeap.ofList, List.lookup, beq_false_of_ne e] at hy

end GlobalRoot

/-! ## The protected corollary, with another thread's step -/

section Protected

open LeanObjectModelTests.RelySteps

/-- The call's increment writes no body. -/
theorem own_bodies (rd : ByteReader) (x : Nat)
    (hx : ((s₁ rd).g.V.heap x).map Prod.snd ≠ ((s₂ rd).g.V.heap x).map Prod.snd) :
    x ∈ [0x40] :=
  absurd (LeanObjectModelTests.RelyAccounting.own_bodies rd x hx) List.not_mem_nil

/-- **The protected corollary** (`TRun.balanced_protected_of_sub`) on
the run of another thread's drop of `P` and the call's increment of the
box, on the write set `[box]`, within the protected `Q`, from the
discipline at entry: nothing is asked of the other thread's step; the
box's change is `+1`. -/
theorem protected_run {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ tr c p d, ARun (OwnStep A [] Q caller) (OtherStep A [] Q caller) tr c p d (s₀ rd) (s₂ rd) ∧
      CallOwnedBalanced V₀.heap [] H₂ [] [0x40] c p d ∧ d 0x40 = 1 := by
  have htr := TRun.env (own := fun c p s₁ s₂ => OwnStep A [] Q caller c p s₁ s₂ ∧
      ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ [0x40])
    (envStep hV) (.own ⟨ownStep rd, own_bodies rd⟩ (.done _))
  have hQ : ∀ b ∈ ([0x40] : List Nat), Q b := fun b hb => by
    rw [List.mem_singleton] at hb; subst hb
    exact Reachable.root (show (0x40 : Nat) = 0x40 ∧ ¬ IsScalar 0x40 from ⟨rfl, by decide⟩)
  obtain ⟨d, hR, hB⟩ := TRun.balanced_protected_of_sub (W := [0x40]) (by simp) hQ
    (discipline₀ rd) htr
  refine ⟨_, _, _, d, hR, hB, ?_⟩
  rw [hB]; dsimp only [s₀, s₁, s₂, V₂]; decide

end Protected

end LeanObjectModelTests.RelyAccess
