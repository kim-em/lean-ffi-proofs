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
  field (`RefInStruct`), in the discipline with the private region of
  the constructor and the ref, the bridge applying and neither reached,
  and outside it with the constructor held by the call
  (`not_discipline_parent`); and a source being deleted whose header the worklist
  zeroed (`DeletingSource`), in the discipline, the bridge reading
  nothing on the deletion list, and with the node's dropped field held
  by the call (`DeletingBeside`), read, the read stopping there;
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
def sD (rd : ByteReader) : RunState := ⟨⟨V₀, rd, held₀, [], []⟩, single 0x400⟩

/-- The discipline, protecting nothing. -/
theorem disciplineD (rd : ByteReader) : Discipline (fun _ => False) caller (sD rd) where
  inv := (discipline₀ rd).inv
  held_ge q := by
    simp only [sD, caller, held₀, heldOf, List.lookup, single]
    by_cases h1 : q = 0x400
    · subst h1; decide
    · have e1 : (q == 0x400) = false := beq_false_of_ne h1
      by_cases h2 : q = 0x40
      · subst h2; decide
      · have e2 : (q == 0x40) = false := beq_false_of_ne h2
        simp [e1, e2, h1]
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sD])

/-- **The call's drop of `P`, with no access premise** (`GRun.dropCall`):
its deletion frees `P` and decrements the box. -/
example {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ L', ∀ s₃, GRun (OwnStep A (fun _ => False) caller) (OtherStep A (fun _ => False) caller)
      (fun _ => 0) (fun _ => 0)
      ⟨⟨V₁, setRcBytes rd (-2), fun q => held₀ q + 0 - single 0x400 q, L', []⟩,
        fun q => single 0x400 q + 0 - single 0x400 q⟩ s₃ →
      Discipline (fun _ => False) caller s₃ ∧ (∀ q, s₃.mine q + caller q ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single 0x400 q = single 0x400 q) ∧
        Rely (fun _ => False) caller V₀.heap s₃.g.V.heap :=
  GRun.dropCall (s₁ := sD rd) (.done _) (pre hV) (drop rd)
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

def sC : RunState := ⟨g, own⟩

theorem disciplineC : Discipline (fun _ => False) (fun _ => 0) sC where
  inv := inv
  held_ge q := own_le q
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sC, LeanObjectModelTests.RelyAccounting.Copy.g])

theorem own_single (q : Nat) : single 0x500 q ≤ own q := by
  simp only [own, heldOf, List.lookup, single]
  by_cases h : q = 0x500
  · subst h; decide
  · simp [beq_false_of_ne h, h]

/-- **The call's shared copy of `S`, with no access premise**
(`GRun.primCall`). -/
example : ∃ L', ∀ s₃, GRun (OwnStep A (fun _ => False) (fun _ => 0))
      (OtherStep A (fun _ => False) (fun _ => 0)) (fun _ => 0) (fun _ => 0)
      ⟨⟨V', rd', fun q => g.held q + single 0xa00 q - single 0x500 q, L', g.D⟩,
        fun q => own q + single 0xa00 q - single 0x500 q⟩ s₃ →
      Discipline (fun _ => False) (fun _ => 0) s₃ ∧ s₃.g.Inv ∧
        (∀ q, s₃.mine q + 0 ≤ s₃.g.held q) ∧
        (∀ q, s₃.mine q + single 0x500 q = own q + single 0xa00 q) ∧
        Rely (fun _ => False) (fun _ => 0) V.heap s₃.g.V.heap :=
  GRun.primCall (s₁ := sC) (.done _) copyPrim own_single (fun _ _ h => h.elim)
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
def sR (rd : ByteReader) : RunState := ⟨(sPre rd).g, single 0x400⟩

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
    ∃ L', OwnStep A (fun _ => False) (fun _ => 0) (fun _ => 0)
      (fun q => if q = 0x40 then 1 else 0) (sR rd)
      ⟨⟨V₀, rd, fun q => (sR rd).g.held q + (if q = 0x40 then 1 else 0) - 0, L', (sR rd).g.D⟩,
        fun q => single 0x400 q + (if q = 0x40 then 1 else 0) - 0⟩ :=
  (incPrim hV).ownStep (Q := fun _ => False) (hf := fun _ => 0)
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
def sS (rd : ByteReader) : RunState := ⟨s rd, own⟩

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
    rcases hr with hr | ⟨o, ho, h0⟩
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
    rcases hd.staleSource 0x600 0x800 (show 0 < List.count _ L by decide) with hD | ⟨P, hPy, hP⟩
    · simp [sS, s] at hD
    · have hm := hP.2.1 _ hPy
      revert hm
      show ¬ (own 0x600 + 0 = 0)
      decide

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
live, the discipline's `staleSource` (`PrivateRegion.not_callAccessible`):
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
def sX (rd : ByteReader) : RunState := ⟨s rd, callLeaf⟩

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
  inv := inv
  held_ge q := Nat.le_trans (Nat.le_add_right _ _) (callLeaf_own q)
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource y _ h := by
    obtain rfl := stale_src h
    refine .inr ⟨(· = 0x600), rfl, fun z hz => ?_, fun z hz => ?_, fun z w ow hz hw hlt => ?_⟩
    · subst hz; exact ⟨by simp [sX, s], C, rfl, by decide⟩
    · subst hz; show callLeaf 0x600 + 0 = 0; decide
    · subst hz
      have key : ∀ p ∈ l, p.2.2.refs.count 0x600 = 0 := by decide
      have : ow.2.refs.count 0x600 = 0 := key (w, ow) (mem_of_lookup hw)
      omega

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
    ∃ s', OwnStep A (fun _ => False) (fun _ => 0) (fun _ => 0)
        (fun q => if q = 0x800 then 1 else 0) (sX rd) s' ∧
      0 < s'.g.L.count (.stale 0x600 0x800) ∧ Discipline (fun _ => False) (fun _ => 0) s' := by
  obtain ⟨L', h⟩ := (incLeafPrim hV).ownStep (Q := fun _ => False) (hf := fun _ => 0) inv
    (fun _ => Nat.zero_le _) (fun _ _ h => h.elim) fun _ x hx => by
      have : x = 0x800 := Classical.byContradiction fun e => by simp [e] at hx
      subst this; exact .root (.inl (show 0 < callLeaf 0x800 + 0 by decide))
  refine ⟨_, h, ?_, (h.discipline (disciplineX rd)).2.1⟩
  rw [h.1.1.ledger (R := fun _ => False) |>.stale (y := 0x600) rfl 0x800]
  show 0 < List.count _ L
  decide

/-- **The rule across the other thread's step**: its `lean_free_object`
of `C` is an `OtherStep`, the `stale` entry going with `C`, into a state
of the discipline (`OtherStep.discipline`). -/
example {rd : ByteReader} (hV : V.WF A rd) :
    ∃ s', OtherStep A (fun _ => False) (fun _ => 0) (single 0x600)
        (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) (sX rd) s' ∧
      Discipline (fun _ => False) (fun _ => 0) s' := by
  obtain ⟨L', hE⟩ := (freePrim hV).envPrim inv
  have hne : ∀ x, (V.freeObj 0x600).heap x ≠ V.heap x → x = 0x600 := fun x hx =>
    Classical.byContradiction fun e => hx (by simp [AllocView.freeObj, LeanHeap.erase, e])
  have hp0 : ∀ q, C.2.refs.count q - L.count (.stale 0x600 q) = 0 := fun q => by
    by_cases hq : q = 0x800
    · subst hq; decide
    · simp [C, ObjBody.refs, ObjBody.fields, IsScalar, Ne.symm hq]
  have hstep : OtherStep A (fun _ => False) (fun _ => 0) (single 0x600)
      (fun q => C.2.refs.count q - L.count (.stale 0x600 q)) (sX rd)
      ⟨⟨V.freeObj 0x600, rd, fun q => (s rd).held q + (C.2.refs.count q - L.count (.stale 0x600 q)) -
        single 0x600 q, L', (s rd).D⟩, callLeaf⟩ := by
    refine ⟨.prim hE, fun q => ?_, fun _ h => h.elim, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
      fun x o _ _ hx => ?_, fun y x h _ hy => ?_⟩
    · have := callLeaf_own q
      show single 0x600 q + callLeaf q + 0 ≤ heldOf hl q
      by_cases e : q = 0x600
      · subst e; revert this; decide
      · rw [single_ne e]; omega
    · rcases hx with hx | hx
      · obtain rfl := hne x hx
        exact .inr (.root (.inl (show callLeaf 0x600 + 0 < heldOf hl 0x600 by decide)))
      · have := hp0 x; simp only at hx; omega
    · -- after the free only the leaf is allocated, with no fields
      by_cases e : x = 0x600
      · subst e; simp [AllocView.freeObj, LeanHeap.erase] at hx
      · have hx' : V.heap x = some o' := by
          simpa [AllocView.freeObj, LeanHeap.erase, e] using hx
        rw [show (sX rd).g.V.heap x = V.heap x from rfl, hx'] at hy
        simp at hy
    · obtain rfl := hne x hx; rfl
    · obtain rfl := stale_src h
      simp [AllocView.freeObj, LeanHeap.erase] at hy
  exact ⟨_, hstep, (hstep.discipline (disciplineX rd)).2.1⟩

/-- **The caller's reference to a reset cell counts outside `hf`**: with
the caller's reference to `C` in `hf`, the state is outside the
discipline (the source is the caller's). -/
theorem not_discipline_reset (rd : ByteReader) :
    ¬ Discipline (fun _ => False) (heldOf [(0x600, 1)]) (sX rd) := fun hd => by
  rcases hd.staleSource 0x600 0x800 (show 0 < List.count _ L by decide) with hD | ⟨P, hPy, hP⟩
  · simp [sX, s] at hD
  · have hm := hP.2.1 _ hPy
    revert hm
    show ¬ (callLeaf 0x600 + heldOf [(0x600, 1)] 0x600 = 0)
    decide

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

def sr (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf hl, L, []⟩, callV⟩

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
  inv := inv
  held_ge := callV_le
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sr, L, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    refine .inr ⟨(· = 0x200), rfl, fun z hz => ?_, fun z hz => ?_, fun z w ow hz hw hlt => ?_⟩
    · subst hz; exact ⟨by simp [sr], r, rfl, by decide⟩
    · subst hz; show callV 0x200 + 0 = 0; decide
    · subst hz
      have key : ∀ p ∈ l, p.2.2.refs.count 0x200 = 0 := by decide
      have : ow.2.refs.count 0x200 = 0 := key (w, ow) (mem_of_lookup hw)
      omega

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
  rcases (discipline rd).staleSource 0x200 0x300 (show 0 < List.count _ L by decide) with hD | ⟨P, hPy, hP⟩
  · simp [sr] at hD
  · exact hP.not_callAccessible hPy

end RefPut

/-! ## A `stale` source held through a field: `lean_st_ref_put` on a ref in a structure

A constructor `S` (at `0x100`), held once by another thread, has a ref
`r` (at `0x200`) as its field; that thread, in `lean_st_ref_put(r, v')`
(the ref borrowed), has dropped `r`'s old value `v` (at `0x300`), whose
remaining reference the call holds, and not yet stored `v'`. `r` has an
owning edge into it, from `S`. The state is in the discipline, with the
private region `{S, r}`, single-threaded and held by neither the call
nor its caller, closed under owning-edge parents; the bridge applies,
and neither `S` nor `r` is reached. With `S` held by the call instead,
the region would contain `S`, and the state is outside the discipline. -/

namespace RefInStruct

def S : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x200] [])

/-- The ref, at count 1 (its edge from `S`), its slot still `v`. -/
def r : Obj := (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x300])

def v : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x100, S), (0x200, r), (0x300, v)]

def hl : List (Nat × Nat) := [(0x100, 1), (0x300, 1)]

def L : List InFlight := [.stale 0x200 0x300]

def V : AllocView := ⟨.ofList l, [], [(0x100, 16), (0x200, 16), (0x300, 8)]⟩

theorem inv : GlobalInv V (heldOf hl) L [] :=
  ⟨globalCount_of_check (by decide), fun _ h => by cases h⟩

/-- The call's reference, to `v`. -/
def callV : Nat → Nat := heldOf [(0x300, 1)]

def sr (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf hl, L, []⟩, callV⟩

theorem callV_le (q : Nat) : callV q + 0 ≤ heldOf hl q := by
  simp only [callV, heldOf, hl, List.lookup]
  by_cases h1 : q = 0x100
  · subst h1; decide
  · by_cases h2 : q = 0x300
    · subst h2; decide
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

/-- `S` and `r`: a private region. -/
theorem region (rd : ByteReader) :
    PrivateRegion (fun _ => 0) (sr rd) fun z => z = 0x100 ∨ z = 0x200 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z w ow hz hw hlt => ?_⟩
  · rcases hz with rfl | rfl
    · exact ⟨by simp [sr], S, rfl, by decide⟩
    · exact ⟨by simp [sr], r, rfl, by decide⟩
  · rcases hz with rfl | rfl
    · show callV 0x100 + 0 = 0; decide
    · show callV 0x200 + 0 = 0; decide
  · rcases hz with rfl | rfl
    · have key : ∀ p ∈ l, p.2.2.refs.count 0x100 = 0 := by decide
      have : ow.2.refs.count 0x100 = 0 := key (w, ow) (mem_of_lookup hw); omega
    · have key : ∀ p ∈ l, p.1 = 0x100 ∨ p.2.2.refs.count 0x200 = 0 := by decide
      have key' : w = 0x100 ∨ ow.2.refs.count 0x200 = 0 := key (w, ow) (mem_of_lookup hw)
      rcases key' with e | e
      · exact .inl e
      · rw [e] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- **Mid `lean_st_ref_put` on a ref held through a field, in the
discipline.** -/
theorem discipline (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sr rd) where
  inv := inv
  held_ge := callV_le
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sr, L, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inr ⟨_, .inr rfl, region rd⟩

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
      · exact .inl (by simpa [sr, csr] using hq)
      · exact hq.elim
  exact ⟨.root (.inl (show 0 < callV 0x300 by decide)),
    fun x h => (h.callAccessible_of_discipline (discipline rd) rfl hroots).1,
    (region rd).not_callAccessible (.inl rfl), (region rd).not_callAccessible (.inr rfl)⟩

/-- **The parent held by the call**: with the call holding `S` (and `v`),
the state is outside the discipline: `S`'s owning edge to `r` puts `S`
in every region containing `r`, and the call holds it. -/
theorem not_discipline_parent (rd : ByteReader) :
    ¬ Discipline (fun _ => False) (fun _ => 0) ⟨⟨V, rd, heldOf hl, L, []⟩, heldOf hl⟩ := fun hd => by
  rcases hd.staleSource 0x200 0x300 (show 0 < List.count _ L by decide) with hD | ⟨P, hPy, hP⟩
  · simp at hD
  · have hS := hP.2.2 0x200 0x100 S hPy rfl
      (show List.count (InFlight.stale 0x100 0x200) L < List.count 0x200 S.2.refs by decide)
    have := hP.2.1 _ hS
    revert this
    show ¬ (heldOf hl 0x100 + 0 = 0)
    decide

end RefInStruct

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
  ⟨⟨⟨.ofList l, [], [(0x100, 16)]⟩, fun _ => none, heldOf [], [.stale 0x100 0x300], [0x100]⟩,
    fun _ => 0⟩

/-- **A `stale` source being deleted, its header zeroed**: in the
discipline. -/
theorem discipline : Discipline (fun _ => False) (fun _ => 0) sd where
  inv := ⟨globalCount_of_check (l := l) (hl := []) (D := [0x100]) (by decide), fun a h => by
    obtain rfl : a = 0x100 := List.mem_singleton.mp h
    exact ⟨16, List.mem_singleton_self _⟩⟩
  held_ge _ := Nat.zero_le _
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sd, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inl (List.mem_singleton_self _)

/-- `P₁` reads as persistent, so it is `CallAccessible` as a root: the
bridge's `hroots` asks a persistent root to be off the deletion list,
which `P₁` is not. -/
example : CallAccessible (fun _ => 0) sd 0x100 ∧ 0x100 ∈ sd.g.D :=
  ⟨.root (.inr ⟨P₁, rfl, rfl⟩), List.mem_singleton_self _⟩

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
    [0x100]⟩, heldOf hl⟩

theorem discipline : Discipline (fun _ => False) (fun _ => 0) sd where
  inv := ⟨globalCount_of_check (l := l) (hl := hl) (D := [0x100]) (by decide), fun a h => by
    obtain rfl : a = 0x100 := List.mem_singleton.mp h
    exact ⟨16, List.mem_cons_self⟩⟩
  held_ge _ := Nat.le_refl _
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource y x h := by
    have := List.count_pos_iff.mp h
    simp only [sd, List.mem_singleton, InFlight.stale.injEq] at this
    obtain ⟨rfl, -⟩ := this
    exact .inl (List.mem_singleton_self _)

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

def sg (rd : ByteReader) : RunState := ⟨⟨Vg, rd, heldOf [(0x800, 1)], [], []⟩, fun _ => 0⟩

def csg (rd : ByteReader) : CallState := ⟨Vg, rd, fun _ => 0, [], []⟩

theorem global_read (rd : ByteReader) : (csg rd).Reads (· = 0x800) 0x800 := .root (.inr rfl)

theorem global_not_reached (rd : ByteReader) : ¬ CallAccessible (fun _ => 0) (sg rd) 0x800 := by
  intro h
  cases h with
  | root hr =>
    rcases hr with hr | ⟨o, ho, h0⟩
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
    ∃ tr c p d, ARun (OwnStep A Q caller) (OtherStep A Q caller) tr c p d (s₀ rd) (s₂ rd) ∧
      CallOwnedBalanced V₀.heap [] H₂ [] [0x40] c p d ∧ d 0x40 = 1 := by
  have htr := TRun.env (own := fun c p s₁ s₂ => OwnStep A Q caller c p s₁ s₂ ∧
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
