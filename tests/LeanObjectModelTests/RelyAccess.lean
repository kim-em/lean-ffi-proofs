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
  of the global invariant and of the discipline, so neither gives the
  bridge's condition;
- the protected corollary on `RelySteps`' tests' run (another thread's
  drop of `P`, then the call's increment of the protected box), on the
  write set `[box]`, with nothing asked of the other thread's step: the
  box's accumulated change `+1`;
- the bridge's premises: a legal run (one `retain`) reading through the
  stale-only path, and a declared global another thread holds, read and
  not reached.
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

/-- The state is one of the global invariant and of the discipline: the
bridge's condition (no `stale` edge from what the call reads) follows
from neither. -/
theorem disciplineS (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (sS rd) where
  inv := inv
  held_ge q := own_le q
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ h := h.elim
  skipped _ _ h := h.elim
  undercount _ _ _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim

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
is one of the global invariant and the discipline. What excludes it is
where `stale` edges live (`CallAccessible.not_of_staleSource`), and here
the source `C` is the call's own. -/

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
leaf, one legal step, which reads it through `C`'s all-`stale` edge. -/
theorem legal_stale_read (rd : ByteReader) :
    LegalRun (A := A) (.anyRoom A) (fun _ => False) (cs rd)
      [⟨Vb, bump rd, fun q => own q + if q = 0x800 then 1 else 0, [], []⟩]
      ⟨Vb, bump rd, fun q => own q + if q = 0x800 then 1 else 0, [], []⟩ ∧
    ¬ CallAccessible (fun _ => 0) (sS rd) 0x800 ∧ Discipline (fun _ => False) (fun _ => 0) (sS rd) :=
  ⟨.step (.retain (leaf_read rd) (by decide) (incLeaf rd)) (.refl _),
    (leaf_not_reached rd).2, disciplineS rd⟩

end StalePath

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
