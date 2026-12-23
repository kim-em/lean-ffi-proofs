/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps
public import LeanObjectModel.CallLaid

/-!
# The safe-publication premise of a run, derived up to visibility (milestone 5)

`GRun.valueAt` (`RelySteps.lean`) reads a protected value at the end of
a call's run through a reader given with its publication premise,
`SafelyPublished A s'.g.V.heap w rd`. That premise has two parts
(`RelyRC.lean`, `safelyPublished_iff_readerAgrees`): a structural one,
that the heap cut down to `w`'s footprint is encoded at all, and a
visibility one, that the reading thread's reader agrees with that
encoding along the cut-down heap's stable footprint
(`ReaderAgrees (s'.g.V.heap.footOf w) w rd rd'`). This file derives
the structural part in the run's own bytes `s'.g.rd`, so that only the
visibility part, the memory model's, remains.

**The run's bytes stay laid out, off the deletion list and what the call
may not see.** The global heap need not be closed (a `stale` slot may
outlive its target, `Laid.lean`), so the invariant on the bytes is
`AllocView.WF` without the closure; and two kinds of object need not be
encoded at all. One on the deletion list (`GState.D`): the deletion
worklist links its nodes through their headers (`set_next`,
`object.cpp`, writes the next node over `m_rc` and `m_cs_sz`, zeroing
both for the last), so a node queued and not yet popped holds no header
any reader encodes (its `m_cs_sz` is no longer its size, which `Obj.WF`
asks). And one the call may not see (not `Visible`): another thread's
private object, which its compiled code may be midway through updating
by several stores (`lean_string_push`, lean.h:1642-1663, overwrites the
old NUL terminator before it updates `m_size`). The invariant,
`RunState.Laid`, is `AllocView.LaidOff` with these as its exceptions:
every visible object encoded at its address, every object at an object
address and apart from the others, the blocks and pending blocks as
`AllocView.WF` has them. Every modelled step keeps it. A primitive, a
marking and a slot write keep the layout off any exceptions (`Prim.laid`,
from `Laid.lean`'s lemmas; `EnvMark.laid`, from its domain, which has
every object it reads encoded, the run's layout supplying all but the
marked ones, `RunState.Laid.markTested`; `EnvStepP.write`'s byte premises: it
writes only the object's storage, which encodes the new slots), and so
off the exceptions present before the step that it does not mark; what
is visible after a step is fresh, was visible before it or is marked by
it (`OwnStepM.visible_back`, `OtherStep.visible_back`). An assumed step
keeps the layout off what the call's and the caller's references do not
see by its trusted premise (`EnvStepP.assumed`, as its global invariant
is). A deletion's step (`DelStep.laid`) writes only its object's count
word or link, or frees it, and the deletion list's nodes after the
step, whose headers it writes, are excepted (`EnvStep.laidOff`); a
node leaves the list only when freed. So a run from a laid-out state
of the discipline ends in one (`GRun.laid`). The deletion-only layout,
`GState.Laid`, implies it (`GState.Laid.runLaid`), but a state with
another thread's private object mid-update is not of that form.

**Closure: no dangling slot in the footprint.** `Footprint` follows
every physical slot, `stale` ones included, and one slot to a freed
address breaks the cut-down heap's encoding: given a layout off some
exceptions, the cut-down heap of a footprint off them is encoded
exactly when no slot of an object of the footprint dangles
(`LeanHeap.LaidOff.footOf_encodes_iff`). Under the discipline both hold
of the footprint of an object the call may see (`Visible`, which
includes what the call reaches, `CallAccessible.visible`, and an object
the caller holds a reference to): a visible object is off the deletion
list and, by the discipline's `staleSource`, no `stale` source
(`Discipline.noStale`), so each of its slots is an owning edge, to a
visible, allocated object off the deletion list
(`Discipline.footprint_visible`, `Visible.live`). A footprint that is
not visible (a `stale` source's, another thread's object mid
`lean_ctor_release`) may dangle or be mid-update, and its cut-down heap
need not encode; a protected footprint is asked to be of an object
visible at the end (one the call or its caller holds, or a field
borrowed from one, `GRun.valueAt_run_held` for the first), since the
discipline does not make every object of `Q` visible.

**What is derived.** `GRun.footEncodes`, `GRun.safelyPublished_run`:
from the discipline and the layout at entry (`RunState.Laid`), the
run's bytes at the end encode the cut-down heap of the footprint of an
object visible at the end, so `SafelyPublished` holds of `s'.g.rd`
itself; `GRun.safelyPublished_visible`, `GRun.safelyPublished_reach`:
likewise, for what is visible, or reached, at the end.
`GRun.valueAt_run`: a protected value visible at the end read through the
run's own bytes, with no publication premise. `GRun.valueAt_agrees`:
read through the reading thread's reader, given only `ReaderAgrees`
with the run's bytes, along the cut-down heap's stable footprint, which
in a laid heap is the whole heap's (`GRun.readerAgrees_footOf_iff`).

**The boundary.** `ReaderAgrees` is what remains: that the reading
thread's reader holds, at each byte of the stable footprint, what the
run's sequentially consistent bytes hold. It is exactly what a
happens-before edge from each object's initialisation, and from each
ownership handoff, to the call gives under the C memory model, and is
discharged there (kim-em/lean-c-ffi-proofs, `lean-verified-c-compiler`'s
milestone 10), not here; so is the refinement of a compiled call's
execution by a `GRun` (`RelySteps.lean`'s boundary).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The run's bytes stay laid out -/

/-- **The deletion-only layout of a global state** (trusted,
docs/TRUST.md): the bytes lay out the view off the deletion list
(`AllocView.LaidOff` with the exceptions `s.D`). Every object off the
list is encoded at its address; an object on it is only at an object
address, apart from the others, its bytes unconstrained: the deletion
worklist has written its link over the node's header (`set_next`,
object.cpp:329-332, writes `m_rc` and `m_cs_sz`), so a queued node's
header encodes nothing. The blocks and pending blocks are as
`AllocView.WF` has them. A state in which another thread is midway
through a multi-store update of an object of its own is not of this
form (that object's bytes encode neither its old value nor its new
one); the layout a run keeps, which admits it, is `RunState.Laid`. -/
def GState.Laid (A : AddrProfile) (s : GState) : Prop := s.V.LaidOff A (· ∈ s.D) s.rd

/-- A state whose bytes lay out the whole view is laid out. -/
theorem GState.Laid.of_laid {s : GState} (h : s.V.Laid A s.rd) : s.Laid A := h.laidOff

/-- **The layout of a run's state** (trusted, docs/TRUST.md): the bytes
lay out the view off the deletion list and off what the call may not
see (`AllocView.LaidOff` with the exceptions `a ∈ s.g.D ∨ ¬ Visible hf
s a`). Every object the call may see is encoded at its address (a
visible object is off the list, `Visible.live`). Two kinds of object
need not be:
- one on the deletion list, as in `GState.Laid`: the worklist has
  written its link over the node's header (`set_next`,
  object.cpp:329-332);
- one the call may not see (not reached by owning edges from the
  call's or its caller's references, nor from a shared object off the
  list): another thread's private object, whose compiled code may be
  midway through a multi-store update of it. `lean_string_push`
  (lean.h:1642-1663) writes the new character over the old NUL
  terminator, then the new NUL, then `m_size`: between the stores, the
  string's bytes encode no string of the model. Nothing the call reads
  depends on such an object's bytes, and the other thread completes its
  update before the object is shared or handed over (a handoff is a
  release of the thread's reference, after its stores).
Every object, encoded or not, is at an object address and apart from
the others; the blocks and pending blocks are as `AllocView.WF` has
them. -/
def RunState.Laid (A : AddrProfile) (hf : Nat → Nat) (s : RunState) : Prop :=
  s.g.V.LaidOff A (fun a => a ∈ s.g.D ∨ ¬ Visible hf s a) s.g.rd

/-- A state whose bytes lay out the whole view is laid out. -/
theorem RunState.Laid.of_laid {hf : Nat → Nat} {s : RunState} (h : s.g.V.Laid A s.g.rd) :
    s.Laid A hf := h.laidOff

/-- A state laid out off its deletion list is laid out. -/
theorem GState.Laid.runLaid {hf : Nat → Nat} {s : RunState} (h : s.g.Laid A) : s.Laid A hf :=
  h.mono fun _ h => .inl h

/-- Bytes changed only apart from every object, pending block and block
of the view, below the profile's top (scratch storage), keep its
layout. -/
theorem AllocView.LaidOff.scratch {X : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    (hV : V.LaidOff A X rd) (hw : ∀ x, rd' x ≠ rd x → V.Apart x 1 ∧ x < A.top) :
    V.LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hbl, hW⟩ := hV
  have hk : ∀ a o, V.heap a = some o → ∀ x, a ≤ x → x < a + o.extent → rd' x = rd x :=
    fun a o ha x h1 h2 => Classical.byContradiction fun hne => by
      rcases (hw x hne).1.1 a o ha with h | h <;> omega
  refine ⟨hE.frame fun a o ha _ x h1 h2 => hk a o ha x h1 h2, hnd, hb, hbnd, hbl, ?_⟩
  intro x b hx
  by_cases e : rd' x = rd x
  · exact hW x b (e ▸ hx)
  · exact (hw x e).2

/-- A stale test's adjustment, a count write to a value in range, keeps
the layout. -/
theorem IncAdjust.rcUpdate {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}
    {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ} {P₀ P P' : List ρ}
    (h : IncAdjust A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') :
    ∃ a r, RcUpdate (fun _ => r) a V rd V' rd' ∧ Layout.intMin ≤ r ∧ r ≤ Layout.intMax := by
  have h1 : Layout.intMin ≤ Layout.rcStuckSt := by decide
  have h2 : (0 : Int) ≤ Layout.intMax := by decide
  obtain ⟨c, oc, -, hc, ⟨hV', -, hn, hs, -, hw, hb⟩ | ⟨hV', -, hs, hn, -, -, hw, hb⟩⟩ := h.shape
  · exact ⟨c, _, ⟨oc, hc, hV', hw, hb⟩, by omega, by omega⟩
  · exact ⟨c, _, ⟨oc, hc, hV', hw, hb⟩, by omega, by omega⟩

theorem IncAdjust.laid {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {X : Nat → Prop}
    {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ} {P₀ P P' : List ρ}
    (h : IncAdjust A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') (hV : V.LaidOff A X rd) : V'.LaidOff A X rd' := by
  obtain ⟨_, r, hu, h1, h2⟩ := h.rcUpdate
  exact hV.rcUpdate hu fun _ _ _ => ⟨h1, h2⟩

/-- Stale tests' adjustments keep the layout. -/
theorem IncAdjusts.laid {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {X : Nat → Prop}
    {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ} {P₀ P P' : List ρ}
    (h : IncAdjusts A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') (hV : V.LaidOff A X rd) : V'.LaidOff A X rd' := by
  induction h with
  | refl => exact hV
  | tail _ h₁ ih => exact h₁.laid (ih hV)

/-- Every primitive keeps the layout, by its contract, whatever the
exceptions. -/
theorem Prim.laid {X : Nat → Prop} {c p : Nat → Nat} {s : GState} {V' : AllocView}
    {rd' : ByteReader} {L' : List InFlight} (h : Prim A c p s V' rd' L')
    (hV : s.V.LaidOff A X s.rd) : V'.LaidOff A X rd' := by
  cases h with
  | incRefN _ _ _ _ _ _ hi => exact hV.incRefN hi
  | decRefLive _ _ _ _ hd => exact hV.decRefLive hd
  | decRef _ hd _ _ => exact hV.drop hd
  | decRefCold _ hroot hd _ _ => exact hV.decRefCold hroot hd
  | scratch hw => exact hV.scratch hw
  | freeObject _ _ hf => exact hV.freeObject hf
  | miFree _ _ hf => exact hV.miFree hf
  | copySarray _ _ hc _ _ => exact hV.copySarray hc
  | copyString _ _ hc _ _ => exact hV.copyString hc
  | copyArray _ _ _ hc _ _ _ => exact hV.copyExpandArray hc
  | sarrayEnsure _ _ he _ _ _ => exact hV.sarrayEnsure he
  | stringEnsure _ _ he _ _ _ => exact hV.stringEnsure he
  | arrayEnsure _ _ _ he _ _ _ => exact hV.arrayEnsure he

/-- A marking keeps the layout, whatever the exceptions: it writes only
the counts of objects it marks, which its domain has encoded. -/
theorem EnvMark.laid {X : Nat → Prop} {M : List Nat} {s : GState} {V' : AllocView}
    {rd' : ByteReader} {L' : List InFlight} (h : EnvMark A M s V' rd' L')
    (hV : s.V.LaidOff A X s.rd) : V'.LaidOff A X rd' := by
  cases h with
  | markMt _ _ _ _ _ hm => exact hV.markMt hm
  | markPersistent _ _ _ _ hm => exact hV.markPersistent hm

/-- **A run's layout supplies a marking's domain but for what it
marks.** In a state laid out off its deletion list and what the call
may not see, a marking whose marked objects are encoded (the marking
thread's own unshared objects, which it is not midway through updating)
reads only encoded objects (`EnvMark`'s domain): an object the walk
tests and does not mark is the root or a child of a marked object whose
count the walk skips, so shared (`isUnshared` false; for
`lean_mark_persistent`, a persistent count), and off the deletion list
by the quiescence premise (`MarkQuiet`: the walk reads no node of the
deletion list, whose header the worklist has overwritten; a thread
marks only what it holds, which is off the list), and marked by no
split marking (`hnm`: a split marking's marked objects, shared before
it publishes them, are not visible), so visible. -/
theorem RunState.Laid.markTested {hf : Nat → Nat} {s : RunState} {P : Int → Bool} {w : Nat}
    {M : List Nat} (hV : s.Laid A hf) (hP : ∀ rc, P rc = false → isUnshared rc = false)
    (hM : MarkSet P s.g.V.heap w M) (hq : MarkQuiet s.g.V.heap s.g.D w M)
    (hown : ∀ m ∈ M, ∀ o, s.g.V.heap m = some o → ObjAt A s.g.rd m o)
    (hnm : ∀ a, MarkTested s.g.V.heap w M a → a ∉ M → ¬ s.g.Marked a) :
    s.g.V.LaidOff A (¬ MarkTested s.g.V.heap w M ·) s.g.rd := by
  refine ⟨⟨fun a o ho hX => ?_, hV.1.2⟩, hV.2⟩
  have hT : MarkTested s.g.V.heap w M a := Classical.byContradiction hX
  by_cases haM : a ∈ M
  · exact hown a haM o ho
  have hP' : P o.1.rc = true → a ∈ M := fun e => by
    rcases hT with rfl | h | ⟨m, hm, om, hom, hb⟩
    · exact hM.root o ho e
    · exact h
    · exact hM.closed m hm om hom a hb o ho e
  have hsh : isUnshared o.1.rc = false := hP _ (by
    cases e : P o.1.rc
    · rfl
    · exact absurd (hP' e) haM)
  have hD : a ∉ s.g.D := by
    rcases hT with rfl | h | ⟨m, hm, om, hom, hb⟩
    · have h8 := (hV.1.ok ho).1.2.1
      exact (hq.1 (by simp only [IsScalar]; omega)).2
    · exact absurd h haM
    · exact ((hq.2 m hm).2 om hom a hb).2
  exact hV.1.objAt ho fun h => h.elim hD fun hv =>
    hv (.root (.inr ⟨⟨o, ho, hsh, .inr (hnm a hT haM)⟩, hD⟩))

/-- `lean_mark_persistent` skips a persistent count, which is shared. -/
theorem hasRc_skip : ∀ rc, hasRc rc = false → isUnshared rc = false := fun rc h => by
  simp only [hasRc, bne_eq_false_iff_eq] at h; subst h; decide

/-- A slot write keeps the object's extent. -/
theorem SlotWrite.extent {h : ObjHdr} {b b' : ObjBody} (hs : SlotWrite b b') :
    Obj.extent (h, b') = Obj.extent (h, b) := by
  cases hs <;> rfl

/-- Replacing the object at `x` by one of the same extent, writing only
`x`'s storage, keeps the layout when the new object is encoded. -/
theorem AllocView.LaidOff.setObj {X : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    {x : Nat} {o o₁ : Obj} (hV : V.LaidOff A X rd) (hx : V.heap x = some o)
    (he : o₁.extent = o.extent)
    (hw : WritesOnly rd rd' x o.extent) (ho : ¬ X x → ObjAt A rd x o → ObjAt A rd' x o₁) :
    ({ V with heap := V.heap.set x o₁ } : AllocView).LaidOff A X rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  have hox := hE.ok hx
  have hset : ∀ c oc, (V.heap.set x o₁) c = some oc →
      (c = x ∧ oc = o₁) ∨ (c ≠ x ∧ V.heap c = some oc) := fun c oc h => by
    simp only [LeanHeap.set] at h; split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    · exact .inr ⟨by assumption, h⟩
  have hext : ∀ c oc, (V.heap.set x o₁) c = some oc →
      ∃ o₀, V.heap c = some o₀ ∧ oc.extent = o₀.extent := fun c oc h => by
    rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact ⟨o, hx, he⟩
    · exact ⟨oc, h, rfl⟩
  refine ⟨⟨fun c oc h hX => ?_, fun c oc h => ?_, fun c d oc od hc hd hne => ?_⟩, hnd,
    fun q hq => ?_, hbnd,
    fun bk hbk => (hblive bk hbk).of_sub (fun o' h => ?_) (fun c o' h => hext c o' h)
      (fun _ h => h), hW.of_agree hw (by have := hox.1.2.2; omega)⟩
  · rcases hset c oc h with ⟨rfl, rfl⟩ | ⟨hcx, h⟩
    · exact ho hX (hE.objAt hx hX)
    · refine (hE.objAt h hX).frame fun y h1 h2 => hw y ?_
      rcases hE.2.2 x c o oc hx h (Ne.symm hcx) with h3 | h3 <;> omega
  · obtain ⟨oc₀, hc₀, hec⟩ := hext c oc h
    rw [hec]; exact hE.ok hc₀
  · obtain ⟨oc₀, hc₀, hec⟩ := hext c oc hc
    obtain ⟨od₀, hd₀, hed⟩ := hext d od hd
    rw [hec, hed]; exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hqH, hqP⟩ := hb q hq
    refine ⟨h0, hok, fun c oc hc => ?_, hqP⟩
    obtain ⟨oc₀, hc₀, hec⟩ := hext c oc hc
    rw [hec]; exact hqH c oc₀ hc₀
  · by_cases e : bk.1 = x
    · rw [e] at h ⊢; rw [hx] at h; cases h
      exact ⟨o₁, by simp [LeanHeap.set], he⟩
    · exact ⟨o', by simp [LeanHeap.set, e, h], rfl⟩

/-- Replacing the body of the object at `x` by one of the same extent,
writing only `x`'s storage, keeps the layout when the new object is
encoded. -/
theorem AllocView.LaidOff.slotWrite {X : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    {x : Nat} {o : Obj} {b : ObjBody} (hV : V.LaidOff A X rd) (hx : V.heap x = some o)
    (he : Obj.extent (o.1, b) = o.extent)
    (hw : WritesOnly rd rd' x o.extent) (ho : ObjAt A rd x o → ObjAt A rd' x (o.1, b)) :
    ({ V with heap := V.heap.set x (o.1, b) } : AllocView).LaidOff A X rd' :=
  hV.setObj hx he hw fun _ => ho

/-- Writing at most the header word of the object at `a`, the view
unchanged, keeps the layout with `a` an exception. -/
theorem AllocView.LaidOff.writeIn {X : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    {a n : Nat} {o : Obj} (hV : V.LaidOff A X rd) (ha : V.heap a = some o) (hn : n ≤ 8)
    (hw : WritesOnly rd rd' a n) : V.LaidOff A (fun b => X b ∨ b = a) rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  obtain ⟨hoka, h8a⟩ := hE.ok ha
  refine ⟨⟨fun c oc hc hX => ?_, hE.2.1, hE.2.2⟩, hnd, hb, hbnd, hblive,
    hW.of_agree hw (by have := hoka.2.2; omega)⟩
  have hca : c ≠ a := fun e => hX (.inr e)
  refine (hE.objAt hc fun h => hX (.inl h)).frame fun x h1 h2 => hw x ?_
  rcases hE.2.2 a c o oc ha hc (Ne.symm hca) with h | h <;> omega

/-- Writing within the storage of the object at `a`, the view unchanged,
keeps the layout with `a` an exception. -/
theorem AllocView.LaidOff.writeWithin {X : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    {a q n : Nat} {o : Obj} (hV : V.LaidOff A X rd) (ha : V.heap a = some o) (hq : a ≤ q)
    (hqn : q + n ≤ a + o.extent) (hw : WritesOnly rd rd' q n) :
    V.LaidOff A (fun b => X b ∨ b = a) rd' := by
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  obtain ⟨hoka, h8a⟩ := hE.ok ha
  refine ⟨⟨fun c oc hc hX => ?_, hE.2.1, hE.2.2⟩, hnd, hb, hbnd, hblive,
    hW.of_agree hw (by have := hoka.2.2; omega)⟩
  have hca : c ≠ a := fun e => hX (.inr e)
  refine (hE.objAt hc fun h => hX (.inl h)).frame fun x h1 h2 => hw x ?_
  rcases hE.2.2 a c o oc ha hc (Ne.symm hca) with h | h <;> omega

/-- **An operation in flight's step keeps the layout but for a writer's
destination after it**: a writer's start writes its destination's size
field, a store one slot within its capacity; a resolution and a commit are count
updates; the others write nothing. -/
theorem PendStep.laidOff {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s')
    {X : Nat → Prop} (hV : s.V.LaidOff A X s.rd) :
    s'.V.LaidOff A (fun a => X a ∨ ∃ w ∈ s'.writers, a = w.dst) s'.rd := by
  cases h with
  | @start _ _ w hd cap _ _ hheap _ _ _ _ _ _ _ _ _ _ _ hV' _ _ _ _ _ _ _ hpd hw =>
    have hmem : w ∈ s'.writers := by
      unfold GState.writers; rw [hpd]; simp [PendingOp.writer?]
    rw [hV']
    refine (hV.writeWithin hheap (by simp) (by simp [Obj.extent, Layout.offSize, Layout.arrayDataOff]; omega)
      hw).mono fun b hb => hb.imp_right fun e => ⟨w, hmem, e⟩
  | @store _ _ w hd cap xs a hmem hcur hheap hlen _ _ _ _ hV' _ _ _ _ _ _ _ hpd hw _ _ _ hsz =>
    have hmem' : w.stored a ∈ s'.writers := by
      unfold GState.writers; rw [hpd]
      exact List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨_, hmem, rfl⟩, by simp [PendingOp.writer?]⟩
    rw [hV']
    have hl := (hV.mono (Y := fun b => X b ∨ b = w.dst) fun _ h => .inl h).setObj hheap
      (o₁ := (hd, .array cap (xs ++ [a]))) rfl
      (fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega))
      (fun hX _ => absurd (.inr rfl) hX)
    exact hl.mono fun b (hb : X b ∨ b = w.dst) => hb.imp_right fun e => ⟨_, hmem', e⟩
  | resolve _ _ _ _ _ _ _ _ _ _ hinc _ hadj =>
    exact (hadj.laid (hV.incRefN hinc)).mono fun _ h => .inl h
  | finish _ _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | begin _ _ _ _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | @commit _ _ a n l o _ _ _ ho hrc hk _ _ hinc =>
    obtain ⟨o', ho', hV', hw, hbt⟩ := hinc
    rw [ho] at ho'; cases ho'
    have hinc' : RcUpdate (fun _ => o.1.rc - n) a s.V s.rd s'.V s'.rd := ⟨o, ho, hV', hw, hbt⟩
    refine (hV.rcUpdate hinc' fun _ _ _ => ⟨?_, ?_⟩).mono fun _ h => .inl h
    · have : Layout.intMin ≤ Layout.rcStuckSt := by decide
      omega
    · have : (0 : Int) ≤ Layout.intMax := by decide
      omega
  | @getOpen _ _ x w hd size _ hx _ _ _ _ _ _ _ hV' _ _ _ _ _ _ _ _ hw hobj =>
    rw [hV']
    exact (hV.setObj hx (o₁ := (hd, .sealed .ref size [0])) rfl hw fun _ h => hobj h).mono
      fun _ h => .inl h
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · obtain ⟨hV', hrd, -⟩ := hsc hs
      rw [hV', hrd]; exact hV.mono fun _ h => .inl h
    · obtain ⟨_, -, -, -, -, -, hinc, -⟩ := hpt hs
      exact (hV.incRefN hinc).mono fun _ h => .inl h
  | getCheck _ _ _ _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | @getCommit _ _ x w l o _ _ _ _ ho hrc hk _ _ hinc =>
    obtain ⟨o', ho', hV', hw, hbt⟩ := hinc
    rw [ho] at ho'; cases ho'
    have hinc' : RcUpdate (fun _ => o.1.rc - 1) w s.V s.rd s'.V s'.rd := ⟨o, ho, hV', hw, hbt⟩
    refine (hV.rcUpdate hinc' fun _ _ _ => ⟨?_, ?_⟩).mono fun _ h => .inl h
    · have : Layout.intMin ≤ Layout.rcStuckSt := by decide
      omega
    · have : (0 : Int) ≤ Layout.intMax := by decide
      omega
  | getSkip _ _ _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | @getClose _ _ x w hd size _ _ hx _ _ _ hV' _ _ _ _ _ _ _ _ hw hobj =>
    rw [hV']
    exact (hV.setObj hx (o₁ := (hd, .sealed .ref size [w])) rfl hw fun _ h => hobj h).mono
      fun _ h => .inl h
  | relCheck _ _ _ _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | staleCheck _ _ _ _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | @relCommit _ _ _ a o _ _ _ ho hst hrc _ _ hinc =>
    obtain ⟨o', ho', hV', hw, hbt⟩ := hinc
    rw [ho] at ho'; cases ho'
    have hinc' : RcUpdate (fun _ => o.1.rc + 1) a s.V s.rd s'.V s'.rd := ⟨o, ho, hV', hw, hbt⟩
    refine (hV.rcUpdate hinc' fun _ _ _ => ⟨?_, ?_⟩).mono fun _ h => .inl h
    · have : Layout.intMin ≤ Layout.rcStuckSt := by decide
      omega
    · have : (0 : Int) ≤ Layout.intMax := by decide
      omega
  | relAbort _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | staleAbort _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h

/-- **A deletion step keeps the layout**, whatever the exceptions, but
for the objects being deleted after it: `start` writes the count word
of the object it deletes, `scanFinal` the link of the object it pushes,
both on the deletion list after it; `scanLive` is a count update, `free`
a free. -/
theorem DelStep.laid {X : Nat → Prop} {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s')
    (hV : s.V.LaidOff A X s.rd) : s'.V.LaidOff A (fun a => X a ∨ a ∈ s'.D) s'.rd := by
  cases h with
  | @start _ _ a o ho _ _ _ _ _ _ _ _ hV' hw _ _ _ _ hD _ =>
    rw [hV']
    exact (hV.writeIn ho (by omega) hw).mono fun b hb =>
      hb.elim .inl fun e => .inr (by rw [hD, e]; exact List.mem_cons_self)
  | @scanLive _ _ i a k w r o ow rc' _ _ _ _ _ hwo _ hdec hup =>
    refine (hV.rcUpdate hup fun hX _ _ => ?_).mono fun _ h => .inl h
    have hr := (hV.1.objAt hwo hX).2.1
    simp only [Obj.WF] at hr
    exact decRef_range ⟨hr.1, hr.2.1⟩ hdec
  | @scanFinal _ _ i a k w r o ow _ _ _ _ _ hwo _ _ _ _ _ _ _ _ hV' hw _ _ hD _ _ =>
    rw [hV']
    exact (hV.writeIn hwo (by omega) hw).mono fun b hb =>
      hb.elim .inl fun e => .inr (by rw [hD, e]; exact List.mem_cons_self)
  | scanCheck _ _ _ _ _ _ _ _ _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | @scanCommit _ _ i a k w t r o ow _ _ _ _ _ hwo hst hrc _ _ hinc =>
    obtain ⟨o', ho', hV', hw, hbt⟩ := hinc
    rw [hwo] at ho'; cases ho'
    have hinc' : RcUpdate (fun _ => ow.1.rc + 1) w s.V s.rd s'.V s'.rd := ⟨ow, hwo, hV', hw, hbt⟩
    refine (hV.rcUpdate hinc' fun _ _ _ => ⟨?_, ?_⟩).mono fun _ h => .inl h
    · have : Layout.intMin ≤ Layout.rcStuckSt := by decide
      omega
    · have : (0 : Int) ≤ Layout.intMax := by decide
      omega
  | scanAbort _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | free _ _ _ _ _ _ hf => exact (hV.freeObject hf).mono fun _ h => .inl h
  | pop _ _ _ _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h
  | finish _ hV' hrd => rw [hV', hrd]; exact hV.mono fun _ h => .inl h

/-- What a holder of references the thread's others leave sees after
an adoption it saw before, and it does not see the adopted object: no
thread holds a reference to its address, no object refers to it
(`Unreferenced`, the address absent before), and it is unshared at a
count of 1. -/
theorem AllocStep.sees_adopt {s s' : GState} {a : Nat} {o : Obj} (hinv : s.Inv)
    (ha : s.V.heap a = none) (hrc : o.1.rc = 1) (hV : s'.V = s.V.publish a o) (hL : s'.L = s.L)
    (hD : s'.D = s.D) (hmk : s'.marks = s.marks) {R : Nat → Nat} (hR : R a = 0) {y : Nat}
    (hy : s'.Sees R y) :
    y ≠ a ∧ s.Sees R y := by
  obtain ⟨-, -, href⟩ := hinv.1.unref (.inr ha)
  have hset : ∀ z, z ≠ a → s'.V.heap z = s.V.heap z := fun z hz => by
    rw [hV, AllocView.publish_heap]; simp [LeanHeap.set, hz]
  induction hy with
  | @root z hr =>
    have hza : z ≠ a := by
      rintro rfl
      rcases hr with hr | ⟨⟨o', ho', hu, -⟩, -⟩
      · omega
      · rw [hV, AllocView.publish_heap] at ho'; simp [LeanHeap.set] at ho'
        subst ho'; rw [hrc] at hu; exact absurd hu (by decide)
    refine ⟨hza, .root ?_⟩
    rcases hr with hr | ⟨⟨o', ho', hu, hm⟩, hzD⟩
    · exact .inl hr
    · exact .inr ⟨⟨o', by rw [← hset z hza]; exact ho', hu,
        hm.imp_right fun h h' => h (GState.marked_of_eq hmk h')⟩, by rw [← hD]; exact hzD⟩
  | @edge y z oy _ hoy hlt hP ih =>
    obtain ⟨hya, ihs⟩ := ih
    have hy' : s.V.heap y = some oy := by rw [← hset y hya]; exact hoy
    rw [hL] at hlt
    refine ⟨?_, .edge ihs hy' hlt hP⟩
    rintro rfl
    rw [href y oy hy'] at hlt
    exact Nat.lt_irrefl _ hlt

/-- What a holder sees after a step that only erases objects of count
not 0, keeping the ledger and the deletion list, it saw before: no
shared root is new, and every owning edge was there. -/
theorem GState.Sees.of_erase {s s' : GState} (hH : ∀ x o, s'.V.heap x = some o → s.V.heap x = some o)
    (hL : s'.L = s.L) (hD : s'.D = s.D) (hmk : s'.marks = s.marks) {R : Nat → Nat} {y : Nat}
    (hy : s'.Sees R y) : s.Sees R y := by
  induction hy with
  | root hr =>
    rcases hr with hr | ⟨⟨o, ho, hu, hm⟩, hzD⟩
    · exact .root (.inl hr)
    · exact .root (.inr ⟨⟨o, hH _ _ ho, hu, hm.imp_right fun h h' => h (GState.marked_of_eq hmk h')⟩,
        by rw [← hD]; exact hzD⟩)
  | edge _ hoy hlt hP ih => rw [hL] at hlt; exact .edge ih (hH _ _ hoy) hlt hP

/-- **An allocator step keeps the layout** off the deletion list and
what the references the thread's others leave do not see: a block's
bytes and their writes are pending (`AllocView.LaidOff.addPending`,
`writePending`, `freePending`), and the adopted object, its bytes not
asked, is seen by none of them (`AllocStep.sees_adopt`). -/
theorem AllocStep.laidOff {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s')
    (hinv : s.Inv) (hmk : s'.marks = s.marks) (R : Nat → Nat) (hR : ∀ q, R q + c q ≤ s.held q)
    (hV : s.V.LaidOff A (fun a => a ∈ s.D ∨ ¬ s.Sees R a) s.rd) :
    s'.V.LaidOff A (fun a => a ∈ s'.D ∨ ¬ s'.Sees R a) s'.rd := by
  have same : s'.V.heap = s.V.heap → s'.L = s.L → s'.D = s.D →
      ∀ a, (a ∈ s.D ∨ ¬ s.Sees R a) → a ∈ s'.D ∨ ¬ s'.Sees R a := fun hH hL hD a h => by
    have hS : s'.Sees R = s.Sees R := by unfold GState.Sees GState.Marked; rw [hH, hL, hD, hmk]
    rw [hS, hD]; exact h
  cases h with
  | alloc h0 hok hap hV' hw _ hL hD =>
    rw [hV']
    exact (hV.addPending h0 hok hap hw).mono (same (by rw [hV']) hL hD)
  | reserve hok hap hV' hw _ hL hD =>
    rw [hV']
    exact (hV.addPending (by unfold miMallocExtent; decide) hok hap hw).mono
      (same (by rw [hV']) hL hD)
  | init _ hp hq hqm hV' hw _ hL hD =>
    rw [hV']
    exact (hV.writePending hp hq hqm hw).mono (same (by rw [hV']) hL hD)
  | free _ hp hV' hw _ hL hD =>
    rw [hV']
    exact (hV.freePending hp hw).mono (same (by rw [hV']) hL hD)
  | @adopt _ _ a o _ hp ha hwf hrc _ hV' hrd _ hL hD =>
    have hRa : R a = 0 := by
      have := hR a
      have h0 := (hinv.1.unref (.inr ha)).1
      omega
    rw [hV', hrd]
    refine ((hV.mono (Y := fun b => (b ∈ s.D ∨ ¬ s.Sees R b) ∨ b = a) fun _ h => .inl h).adopt
      hp (Obj.extent_ge hwf) (.inr rfl)).mono fun b hb => ?_
    rw [hD]
    by_cases hs : s'.Sees R b
    · obtain ⟨hba, hs0⟩ := AllocStep.sees_adopt hinv ha hrc hV' hL hD hmk hRa hs
      rcases hb with (hb | hb) | hb
      · exact .inl hb
      · exact absurd hs0 hb
      · exact absurd hb hba
    · exact .inr hs
  | @retire _ _ a o ho _ _ hb _ _ hV' hrd _ hL hD =>
    rw [hV', hrd]
    refine (hV.retire ho hb).1.mono fun b hb' => ?_
    rw [hD]
    refine hb'.imp_right fun hs hs' => hs (GState.Sees.of_erase (fun x o' hx => ?_) hL hD hmk hs')
    rw [hV'] at hx
    simp only [AllocView.retire, LeanHeap.erase] at hx
    split at hx
    · cases hx
    · exact hx

/-- **Every other thread's step keeps the layout**, whatever the
exceptions (with the objects being deleted after it), but an assumed
step: a primitive and a marking by their contracts, a slot write by its
byte premises, a deletion step as `DelStep.laid`. An assumed step keeps
the layout off the deletion list and what references among the other
threads' do not see, by its premise. An operation in flight's step is
returned as it is (`PendStep`): a writer's step keeps the layout off its
destination (`PendStep.laidOff`), an acquisition's writes only a count
word. -/
theorem EnvStepP.laidOff {P : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepP A Ψ Q P hf c p s s') (hinv : s.Inv) :
    (∀ X : Nat → Prop, s.V.LaidOff A X s.rd →
      s'.V.LaidOff A (fun a => X a ∨ a ∈ s'.D) s'.rd) ∨
      (∀ R : Nat → Nat, (∀ q, R q + c q ≤ s.held q) →
        s.V.LaidOff A (fun a => a ∈ s.D ∨ ¬ s.Sees R a) s.rd →
        s'.V.LaidOff A (fun a => a ∈ s'.D ∨ ¬ s'.Sees R a) s'.rd) ∨
      PendStep A c p s s' := by
  cases h with
  | pending h => exact .inr (.inr h)
  | prim h => exact .inl fun _ hV => (h.1.laid hV).mono fun _ h => .inl h
  | stale h =>
    obtain ⟨g₁, hg, ha, -⟩ := h
    exact .inl fun _ hV => (ha.laid (hg.1.laid hV)).mono fun _ h => .inl h
  | mark hm _ _ _ _ => exact .inl fun _ hV => (hm.laid hV).mono fun _ h => .inl h
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl => exact .inr (.inl hl)
  | @write _ _ _ _ x o b hx hsw _ _ _ hV' _ _ _ _ _ _ _ _ _ hw ho =>
    exact .inl fun _ hV => by
      rw [hV']; exact (hV.slotWrite hx (SlotWrite.extent hsw) hw ho).mono fun _ h => .inl h
  | del h => exact .inl fun _ hV => h.laid hV
  | alloc h hmk => exact .inr (.inl fun R hR hV => h.laidOff hinv hmk R hR hV)
  | slot hy ha _ _ _ _ hV' _ _ _ _ hw ho =>
    exact .inl fun _ hV => by rw [hV']; exact (hV.setObj hy ha.extent hw fun _ => ho).mono fun _ h => .inl h
  | update hu =>
    exact .inl fun _ hV => by
      rw [hu.view]; exact (hV.setObj hu.obj hu.act.extent hu.writes fun _ => hu.objAt).mono fun _ h => .inl h
  | walk hw =>
    obtain ⟨N, hW⟩ := hw.writes
    refine .inl fun _ hV => (hV.markWrites (fun c hc => ?_)
      (fun c _ o ho hX => markMtRc_range (Obj.rcRange (hV.1.objAt ho hX).2.1)) hW.2.2.1).mono
      fun _ h => .inl h
    obtain ⟨o, ho, -⟩ := (hW.2.1 c hc).2.2.2.1
    simp [LeanHeap.Live, ho]
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp => exact .inl fun _ hV => (hp.1.laid hV).mono fun _ h => .inl h
    | spendDel _ _ _ hdl => exact .inl fun _ hV => hdl.laid hV
    | release _ _ _ _ e => subst e; exact .inl fun _ hV => hV.mono fun _ h => .inl h
    | erase _ _ _ _ _ e => subst e; exact .inl fun _ hV => hV.mono fun _ h => .inl h
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; exact .inl fun _ hV => hV.mono fun _ h => .inl h
    | spendAbort _ _ _ _ e => subst e; exact .inl fun _ hV => hV.mono fun _ h => .inl h
    | @spendCommit _ _ _ a _ _ o _ _ _ _ _ _ ho hst hrc _ _ hinc =>
      refine .inl fun _ hV => ?_
      obtain ⟨o', ho', hV', hw, hbt⟩ := hinc
      rw [ho] at ho'; cases ho'
      have hinc' : RcUpdate (fun _ => o.1.rc + 1) a s.V s.rd s'.V s'.rd := ⟨o, ho, hV', hw, hbt⟩
      refine (hV.rcUpdate hinc' fun _ _ _ => ⟨?_, ?_⟩).mono fun _ h => .inl h
      · have : Layout.intMin ≤ Layout.rcStuckSt := by decide
        omega
      · have : (0 : Int) ≤ Layout.intMax := by decide
        omega

/-- `EnvStep.laidOff` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.laidOff {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hinv : s.Inv) :
    (∀ X : Nat → Prop, s.V.LaidOff A X s.rd →
      s'.V.LaidOff A (fun a => X a ∨ a ∈ s'.D) s'.rd) ∨
      (∀ R : Nat → Nat, (∀ q, R q + c q ≤ s.held q) →
        s.V.LaidOff A (fun a => a ∈ s.D ∨ ¬ s.Sees R a) s.rd →
        s'.V.LaidOff A (fun a => a ∈ s'.D ∨ ¬ s'.Sees R a) s'.rd) ∨
      PendStep A c p s s' :=
  EnvStepP.laidOff (P := fun _ => False) h hinv

/-- **An allocator step of the call's keeps the layout**, whatever the
exceptions: a new block apart from everything, writes inside a pending
block, a pending block freed, or one adopted as the object it holds,
encoded where it stands (`reads`: the call reads what it publishes). -/
theorem AllocStep.laidOwn {X : Nat → Prop} {c p : Nat → Nat} {s s' : GState}
    (h : AllocStep A c p s s')
    (hreads : ∀ x o, s.V.heap x = none → s'.V.heap x = some o → ObjAt A s'.rd x o)
    (hV : s.V.LaidOff A X s.rd) : s'.V.LaidOff A X s'.rd := by
  cases h with
  | alloc h0 hok hap hV' hw => rw [hV']; exact hV.addPending h0 hok hap hw
  | reserve hok hap hV' hw =>
    rw [hV']; exact hV.addPending (by unfold miMallocExtent; decide) hok hap hw
  | init _ hp hq hqm hV' hw => rw [hV']; exact hV.writePending hp hq hqm hw
  | free _ hp hV' hw => rw [hV']; exact hV.freePending hp hw
  | @adopt _ _ a o _ hp ha _ _ _ hV' hrd =>
    have ha' : s'.V.heap a = some o := by rw [hV', AllocView.publish_heap]; simp [LeanHeap.set]
    have ho := hreads a o ha ha'
    rw [hrd] at ho
    rw [hV', hrd]; exact hV.publish hp ho
  | retire ho _ _ hb _ _ hV' hrd => rw [hV', hrd]; exact (hV.retire ho hb).1

/-- **The call's own steps keep the run's layout**: a primitive keeps
the layout off the exceptions restricted to the objects present before
it, and what the call may see after it is fresh or was visible before
(`OwnStepM.visible_back`). At a general run index `P`; `OwnWalk.laid` is its instance at `P = ⊥`. -/
theorem OwnWalk.laidP {Pw : Nat → Prop} {Q Q₁ : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hd : DisciplineP Q₁ Pw hf s) (hV : s.Laid A hf) : s'.Laid A hf := by
  obtain ⟨N, hW⟩ := hw.step.writes
  have hl : s'.g.V.LaidOff A (fun a => a ∈ s.g.D ∨ ¬ Visible hf s a) s'.g.rd :=
    hV.markWrites (fun c hc => by
        obtain ⟨o, ho, -⟩ := (hW.2.1 c hc).2.2.2.1; simp [LeanHeap.Live, ho])
      (fun c _ o ho hX => markMtRc_range (Obj.rcRange (hV.1.objAt ho hX).2.1)) hW.2.2.1
  refine hl.mono_on fun a _ hX => ?_
  rw [hw.step.kept.1]
  rcases hX with hX | hX
  · exact .inl hX
  · exact .inr fun hv => hX (hw.visible_back hd hv).2

/-- **The call's own steps keep the run's layout**: a primitive keeps
the layout off the exceptions restricted to the objects present before
it, and what the call may see after it is fresh or was visible before
(`OwnStepM.visible_back`). -/
theorem OwnWalk.laid {Q Q₁ : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hd : Discipline Q₁ hf s) (hV : s.Laid A hf) : s'.Laid A hf :=
  OwnWalk.laidP hw hd hV

/-- `OwnStepM.laid` at a general run index `P`. -/
theorem OwnStepM.laidP {Pw : Nat → Prop} {Qm Q Q₁ : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hd : DisciplineP Q₁ Pw hf s) (hV : s.Laid A hf) :
    s'.Laid A hf := by
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · exact hw.laidP hd hV
  have hD := hF.D
  have hl : s'.g.V.LaidOff A
      (fun a => (a ∈ s.g.D ∨ ¬ Visible hf s a) ∧ (s.g.V.heap a).isSome) s'.g.rd := by
    cases h with
    | prim hp => exact hp.1.laid hV.present
    | alloc ha _ _ _ _ _ hreads => exact ha.laidOwn (fun x o h h' => (hreads x o h h').1) hV.present
    | update hu =>
      rw [hu.view]; exact hV.present.setObj hu.obj hu.act.extent hu.writes fun _ => hu.objAt
    | thunk obj write _ _ _ _ _ _ view _ _ _ _ _ _ _ _ _ _ _ _ _ writes objAt =>
      rw [view]; exact hV.present.slotWrite obj (SlotWrite.extent write) writes objAt
    | refx hrefx =>
      obtain ⟨obj, write, _, _, _, _, _, view, _, _, _, _, _, _, _, _, _, _, _, _, writes, objAt,
          _, _, _, _, _, _⟩ := hrefx
      rw [view]; exact hV.present.slotWrite obj (SlotWrite.extent write) writes objAt
    | walk step => exact absurd hF.marks step.marks_ne
  refine hl.mono_on fun a _ hX =>
    (Classical.em (Visible hf s' a)).elim (fun hv => .inl ?_) .inr
  rw [hD]
  rcases h.visible_back hd hv with ⟨-, hv0⟩ | ⟨h0, -⟩
  · exact hX.1.resolve_right (not_not_intro hv0)
  · simp [h0] at hX

theorem OwnStepM.laid {Qm Q Q₁ : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hd : Discipline Q₁ hf s) (hV : s.Laid A hf) :
    s'.Laid A hf :=
  OwnStepM.laidP h hd hV

/-- **Other threads' steps keep the run's layout.** What the call may
see after the step was present and visible before it, or marked by it,
or is fresh (`OtherStep.visible_back`); a marked object is encoded
before the step (`EnvStep.shares`), so the layout before it holds off
the exceptions restricted to present, unmarked objects, and a step
keeps that. An assumed step keeps the layout off what the call's and
the caller's references do not see, by its premise: they are among the
references its own consumed ones leave (`OtherStep`).
At a general run index `P`; `OtherStep.laid` is its instance at `P = ⊥`. -/
theorem OtherStepP.laid {Pw : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineP Q Pw hf s) (hV : s.Laid A hf) :
    s'.Laid A hf := by
  obtain ⟨M, -, hvb, hMo, -, -, -⟩ := h.visible_back hd
  have hm : s'.mine = s.mine := h.mine_eq
  have hM : s.g.V.LaidOff A (· ∉ M) s.g.rd :=
    ⟨⟨fun a o ho haM => hMo a (Classical.byContradiction haM) o ho, hV.1.2⟩, hV.2⟩
  -- an exception before, allocated after and off the deletion list, is not visible after
  have hX₀ : ∀ a, (s'.g.V.heap a).isSome → a ∉ s'.g.D →
      ((a ∈ s.g.D ∨ ¬ Visible hf s a) ∧ (s.g.V.heap a).isSome) ∧ a ∉ M → ¬ Visible hf s' a :=
    fun a ha' haD' hX hv => by
      rcases hvb a hv with ⟨-, hv0 | haM⟩ | ⟨h0, -⟩
      · rcases hX.1.1 with haD | hnv
        · have := h.1.D_back haD haD'; rw [this] at ha'; cases ha'
        · exact hnv hv0
      · exact hX.2 haM
      · simp [h0] at hX
  rcases h.1.laidOff hd.inv with hl | hl | hl
  · refine (hl _ (hV.present.inter hM)).mono_on fun a ha' hX => ?_
    by_cases haD' : a ∈ s'.g.D
    · exact .inl haD'
    rcases hX with hX | hX
    · exact .inr (hX₀ a ha' haD' hX)
    · exact absurd hX haD'
  · have h' := hl (fun r => s.mine r + hf r) (fun q => by have := h.notCall q; omega) hV
    show s'.g.V.LaidOff A (fun a => a ∈ s'.g.D ∨ ¬ s'.g.Sees (fun r => s'.mine r + hf r) a) s'.g.rd
    rw [hm]; exact h'
  · -- a writer's step: its destination after it is hidden (`PendingEdgesWF.hidden`)
    have hd' := (h.discipline hd).2.1
    refine (hl.laidOff (hV.present.inter hM)).mono_on fun a ha' hX => ?_
    by_cases haD' : a ∈ s'.g.D
    · exact .inl haD'
    rcases hX with hX | ⟨w, hw, rfl⟩
    · exact .inr (hX₀ _ ha' haD' hX)
    · exact .inr (hd'.pendingEdge.hidden w hw)

/-- **Other threads' steps keep the run's layout.** What the call may
see after the step was present and visible before it, or marked by it,
or is fresh (`OtherStep.visible_back`); a marked object is encoded
before the step (`EnvStep.shares`), so the layout before it holds off
the exceptions restricted to present, unmarked objects, and a step
keeps that. An assumed step keeps the layout off what the call's and
the caller's references do not see, by its premise: they are among the
references its own consumed ones leave (`OtherStep`). -/
theorem OtherStep.laid {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) (hV : s.Laid A hf) :
    s'.Laid A hf :=
  OtherStepP.laid h hd hV

/-- **A run keeps the layout of its bytes**: from a state of the
discipline laid out off its deletion list and what the call may not
see, the run's bytes at the end lay out its heap off its deletion list
and what the call may not see there. -/
theorem GRun.laid {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
    (hV : s.Laid A hf) : s'.Laid A hf := by
  induction h with
  | done => exact hV
  | own hs _ ih => exact ih (hs.discipline hd).2.1 (hs.laid hd hV)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.laid hd hV)

/-! ## The storage tokens

Every step keeps the storage tokens well formed (`GState.TokensOK`): an
allocator step makes and spends them, and every other step keeps them
and the pending blocks they name; a primitive's frees are of objects,
never of a pending block, in bytes that lay out the view (a pending
block is apart from every object). -/

/-- A drop changes no pending block. -/
theorem DropBy.pending_eq {f : Int → Option Int} {a : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hd : DropBy f a V rd (.ok (V', rd'))) : V'.pending = V.pending := by
  obtain ⟨oa, ha, hm⟩ := hd
  split at hm
  · split at hm
    · obtain ⟨rfl, -⟩ := hm; rfl
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm; rfl
  · obtain ⟨F, H', hD, rfl, -⟩ := hm; rfl

/-- A copy's view: the source's drop after the copy's publication,
which records no pending block. -/
theorem AllocView.addObj_pending (V : AllocView) (p : Nat) (o : Obj) :
    (V.addObj p o).pending = V.pending := rfl

theorem copySarray_pending {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    V'.pending = V.pending := by
  obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := h
  rw [hd.pending_eq]; rfl

theorem copyString_pending {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopyString E a cap V rd (.ok (r, V', rd'))) :
    V'.pending = V.pending := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  rw [hd.pending_eq]; rfl

theorem copyArray_pending {E : RuntimeEnv A} {a r : Nat} {expand : Bool} {V V' : AllocView}
    {rd rd' : ByteReader} (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    V'.pending = V.pending := by
  obtain ⟨_, _, _, _, _, _, _, _, hif⟩ := h
  split at hif
  · obtain ⟨rfl, -⟩ := hif; rfl
  · obtain ⟨V₂, _, ⟨rfl, -⟩, hd⟩ := hif
    rw [hd.pending_eq]; rfl

/-- **A primitive changes no pending block**, in bytes that lay out the
view (whatever the exceptions): its frees are of objects, and a pending
block is apart from every object. -/
theorem Prim.pending_eq {X : Nat → Prop} {c p : Nat → Nat} {s : GState} {V' : AllocView}
    {rd' : ByteReader} {L' : List InFlight} (h : Prim A c p s V' rd' L')
    (hV : s.V.LaidOff A X s.rd) : V'.pending = s.V.pending := by
  cases h with
  | incRefN _ _ _ _ _ _ h => obtain ⟨_, _, rfl, -⟩ := h; rfl
  | decRefLive _ _ _ _ h => obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; rfl
  | decRef _ h => exact h.pending_eq
  | decRefCold _ _ h => exact h.pending_eq
  | scratch => rfl
  | freeObject _ _ h => obtain ⟨_, _, _, _, rfl, -⟩ := h; rfl
  | @miFree _ _ q _ op _ _ _ hq h =>
    rcases h with ⟨n, hn, -, -⟩ | ⟨_, _, _, _, rfl, -⟩
    · obtain ⟨h0, -, hH, -⟩ := hV.2.2.1 _ hn
      have := hV.1.ok hq
      rcases hH q op hq with h | h <;> simp at h <;> omega
    · rfl
  | copySarray _ _ h => exact copySarray_pending h
  | copyString _ _ h => exact copyString_pending h
  | copyArray _ _ _ h => exact copyArray_pending h
  | sarrayEnsure _ _ h =>
    obtain ⟨o, _, h⟩ := h
    split at h
    · cases h; rfl
    · exact copySarray_pending h
  | stringEnsure _ _ h =>
    obtain ⟨o, _, h⟩ := h
    split at h
    · cases h; rfl
    · exact copyString_pending h
  | arrayEnsure _ _ _ h =>
    obtain ⟨o, _, h⟩ := h
    split at h
    · cases h; rfl
    · exact copyArray_pending h

/-- A marking changes no pending block. -/
theorem EnvMark.pending_eq {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') : V'.pending = s.V.pending := by
  cases h with
  | markMt _ _ _ _ _ hm => obtain ⟨_, _, rfl, -⟩ := hm.ok; rfl
  | markPersistent _ _ _ _ hm => obtain ⟨_, _, rfl, -⟩ := hm.ok; rfl

/-- A deletion step changes no pending block. -/
theorem DelStep.pending_eq {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s') :
    s'.V.pending = s.V.pending := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ hV => rw [hV]
  | scanLive _ _ _ _ _ _ _ _ hup => obtain ⟨_, _, hV, -⟩ := hup; rw [hV]
  | scanFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]
  | scanCheck _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]
  | scanCommit _ _ _ _ _ _ _ _ _ _ hup => obtain ⟨_, _, hV, -⟩ := hup; rw [hV]
  | scanAbort _ _ _ hV => rw [hV]
  | free _ _ _ _ _ _ hf => obtain ⟨_, _, _, _, hV, -⟩ := hf; rw [hV]; rfl
  | pop _ _ _ _ hV => rw [hV]
  | finish _ hV => rw [hV]

/-- Keeping the tokens and every pending block keeps them well formed. -/
theorem GState.TokensOK.keep {s s' : GState} (h : s.TokensOK) (hraw : s'.raw = s.raw)
    (hresv : s'.resv = s.resv) (hp : s'.V.pending = s.V.pending) : s'.TokensOK := by
  unfold GState.TokensOK; rw [hraw, hresv, hp]; exact h

/-- An allocator step keeps the tokens well formed, with the pending
blocks without duplicates (as bytes that lay out the view have them): a
new block is apart from every pending one, and gets its token; an
adoption or a free spends the token of the pending block it takes. -/
theorem AllocStep.tokens {X : Nat → Prop} {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s')
    (hV : s.V.LaidOff A X s.rd) (ht : s.TokensOK) : s'.TokensOK := by
  have hpnd := hV.2.1
  obtain ⟨hnd, hmem, hext, hall⟩ := ht
  have fresh : ∀ {q n : Nat}, 0 < n → s.V.Apart q n → (q, n) ∉ s.raw ++ s.resv := fun h0 hap hm => by
    rcases hap.2.1 _ (hmem _ hm) with h | h <;> simp at h <;> omega
  have hndr : s.raw.Nodup := (List.nodup_append.mp hnd).1
  have hnds : s.resv.Nodup := (List.nodup_append.mp hnd).2.1
  -- spending the token `x` of a pending block
  have spend : ∀ {x : Nat × Nat}, x ∈ s.raw ++ s.resv →
      (s.raw.erase x ++ s.resv.erase x).Nodup ∧
        (∀ b ∈ s.raw.erase x ++ s.resv.erase x, b ∈ s.V.pending.erase x) ∧
        (∀ b ∈ s.resv.erase x, b.2 = miMallocExtent 0) ∧
        ∀ b ∈ s.V.pending.erase x, b ∈ s.raw.erase x ++ s.resv.erase x := by
    intro x hx
    have hsub : (s.raw.erase x ++ s.resv.erase x).Sublist (s.raw ++ s.resv) :=
      List.erase_sublist.append List.erase_sublist
    have hne : ∀ b ∈ s.raw.erase x ++ s.resv.erase x, b ≠ x := fun b hb e => by
      subst e
      rcases List.mem_append.mp hb with hb | hb
      · exact (List.Nodup.not_mem_erase hndr) hb
      · exact (List.Nodup.not_mem_erase hnds) hb
    refine ⟨hsub.nodup hnd, fun b hb => (List.mem_erase_of_ne (hne b hb)).mpr (hmem b (hsub.subset hb)),
      fun b hb => hext b (List.erase_sublist.subset hb), fun b hb => ?_⟩
    have hbx : b ≠ x := ((hpnd.mem_erase_iff).mp hb).1
    rcases List.mem_append.mp (hall b (List.mem_of_mem_erase hb)) with h | h
    · exact List.mem_append_left _ ((List.mem_erase_of_ne hbx).mpr h)
    · exact List.mem_append_right _ ((List.mem_erase_of_ne hbx).mpr h)
  cases h with
  | alloc h0 _ hap hV _ _ _ _ _ hraw hresv =>
    unfold GState.TokensOK; rw [hraw, hresv, hV]
    refine ⟨List.nodup_cons.mpr ⟨fresh h0 hap, hnd⟩, fun b hb => ?_, hext, fun b hb => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem b hb)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hall b hb)
  | reserve _ hap hV _ _ _ _ _ hraw hresv =>
    unfold GState.TokensOK; rw [hraw, hresv, hV]
    have h0 : 0 < miMallocExtent 0 := by unfold miMallocExtent; decide
    have hf := fresh h0 hap
    refine ⟨?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
    · refine List.nodup_append.mpr ⟨hndr, List.nodup_cons.mpr ⟨fun hm => hf
        (List.mem_append_right _ hm), hnds⟩, fun a ha b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact fun e => hf (e ▸ List.mem_append_left _ ha)
      · exact (List.nodup_append.mp hnd).2.2 a ha b hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_cons_of_mem _ (hmem b (List.mem_append_left _ hb))
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem b (List.mem_append_right _ hb))
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact hext b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp (hall b hb) with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  | init _ _ _ _ hV _ _ _ _ _ hraw hresv =>
    unfold GState.TokensOK; rw [hraw, hresv, hV]; exact ⟨hnd, hmem, hext, hall⟩
  | @adopt _ _ a o hr _ _ _ _ _ hV _ _ _ _ _ hraw hresv =>
    unfold GState.TokensOK; rw [hraw, hresv, hV]
    have hxs : (a, o.extent) ∉ s.resv := fun hm =>
      (List.nodup_append.mp hnd).2.2 _ hr _ hm rfl
    have k := spend (x := (a, o.extent)) (List.mem_append_left _ hr)
    rw [List.erase_of_not_mem hxs] at k
    exact k
  | @free _ _ q n hr _ hV _ _ _ _ _ hraw hresv =>
    unfold GState.TokensOK; rw [hraw, hresv, hV]
    exact spend (x := (q, n)) (by rcases hr with hr | hr <;> simp [hr])
  | @retire _ _ a o ho _ _ hb _ _ hV' _ _ _ _ _ hraw hresv =>
    unfold GState.TokensOK; rw [hraw, hresv, hV']
    have hf : (a, o.extent) ∉ s.raw ++ s.resv := fun hm => (hV.retire ho hb).2 (hmem _ hm)
    refine ⟨List.nodup_cons.mpr ⟨hf, hnd⟩, fun b hb => ?_, hext, fun b hb => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem b hb)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hall b hb)

/-- **Every other thread's step keeps the storage tokens well formed**,
in bytes that lay out the view. -/
theorem EnvStepP.tokens {P : Nat → Prop} {X Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepP A Ψ Q P hf c p s s') (hV : s.V.LaidOff A X s.rd) (ht : s.TokensOK) :
    s'.TokensOK := by
  cases h with
  | prim h => exact ht.keep h.store.1 h.store.2 (h.1.pending_eq hV)
  | stale h =>
    obtain ⟨g₁, hg, ha, -⟩ := id h
    exact ht.keep h.store.1 h.store.2 (by rw [ha.blocks.2]; exact hg.1.pending_eq hV)
  | mark hm _ _ _ _ _ hraw hresv => exact ht.keep hraw hresv hm.pending_eq
  | assumed _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ hraw hresv => exact ht.keep hraw hresv hp
  | write _ _ _ _ _ hV' _ _ _ _ _ _ _ _ _ _ _ hraw hresv =>
    exact ht.keep hraw hresv (by rw [hV'])
  | del h hraw hresv => exact ht.keep hraw hresv h.pending_eq
  | pending h => exact ht.keep h.kept.2.2.1 h.kept.2.2.2.1 h.blocks.2
  | alloc h => exact h.tokens hV ht
  | slot _ _ _ _ _ _ hV' _ _ _ _ _ _ hraw hresv => exact ht.keep hraw hresv (by rw [hV'])
  | walk hw =>
    obtain ⟨N, hW⟩ := hw.writes
    exact ht.keep hw.kept.2.2.1 hw.kept.2.2.2 (by rw [hW.2.2.1.1])
  | update hu => exact ht.keep hu.raw hu.resv (by rw [hu.view])
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp => exact ht.keep hp.store.1 hp.store.2 (hp.1.pending_eq hV)
    | spendDel _ _ _ hdl hraw hresv _ _ => exact ht.keep hraw hresv hdl.pending_eq
    | release _ _ _ _ e => subst e; exact ht
    | erase _ _ _ _ _ e => subst e; exact ht
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; exact ht
    | spendAbort _ _ _ _ e => subst e; exact ht
    | spendCommit _ _ _ _ _ _ _ _ _ _ _ hup _ _ _ _ _ hraw hresv =>
      obtain ⟨_, _, hV', _⟩ := hup; exact ht.keep hraw hresv (by rw [hV'])

/-- `EnvStep.tokens` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.tokens {X Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hV : s.V.LaidOff A X s.rd) (ht : s.TokensOK) :
    s'.TokensOK :=
  EnvStepP.tokens (P := fun _ => False) h hV ht

/-- The call's own step keeps the storage tokens well formed. -/
theorem OwnStepM.tokens {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hV : s.Laid A hf) (ht : s.g.TokensOK) : s'.g.TokensOK := by
  cases h with
  | prim hp => exact ht.keep hp.store.1 hp.store.2 (hp.1.pending_eq hV)
  | alloc ha => exact ha.tokens hV ht
  | update hu => exact ht.keep hu.raw hu.resv (by rw [hu.view])
  | thunk _ _ _ _ _ _ _ _ view _ _ _ _ _ _ _ _ _ _ raw resv =>
    exact ht.keep raw resv (by rw [view])
  | refx hrefx =>
    obtain ⟨_, _, _, _, _, _, _, view, _, _, _, _, _, _, _, _, _, raw, resv, _, _, _, _, _, _, _,
        _, _⟩ := hrefx
    exact ht.keep raw resv (by rw [view])
  | walk step =>
    obtain ⟨N, hW⟩ := step.writes
    exact ht.keep step.kept.2.2.1 step.kept.2.2.2 (by rw [hW.2.2.1.1])

/-- **Along a run, the storage tokens stay well formed**: from a state
of the discipline laid out, with well-formed tokens. So a reservation's
token is never a raw block's, a reservation is always of `mi_malloc(0)`'s
size, and a token always names a pending block: none outlives its block
to name one allocated later. -/
theorem GRun.tokens {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
    (hV : s.Laid A hf) (ht : s.g.TokensOK) : s'.g.TokensOK := by
  induction h with
  | done => exact ht
  | own hs _ ih => exact ih (hs.discipline hd).2.1 (hs.laid hd hV) (hs.tokens hV ht)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.laid hd hV) (hs.1.tokens hV ht)

/-! ## The bytes of pending blocks

No step writes a byte of a pending block but an allocator step, and that
only of the block its token names (`init`, `free`) or of a new block
(`alloc`, `reserve`): in bytes that lay out the view, a pending block is
apart from every object and allocation record, every modelled step but
an allocator one writes only objects, the blocks it frees and fresh
blocks, and an assumed step may write elsewhere but keeps every pending
block's bytes by its premise. Every pending block has a token, and the
call's and its caller's are `RunState.mineTok` and `hfTok`: the call's
own steps write only its own tokens' blocks (`OwnStepM.pendKept`) and the
other threads' steps change neither (`OtherStep.tokens`). Along a run from
a state of the discipline whose bytes lay out the view, with well-formed
tokens (`GState.TokensOK`, a premise), so, the bytes of the caller's
tokens' blocks are kept (`GRun.pendingBytes`). -/

/-- Writes apart from every pending block keep their bytes. -/
theorem WritesOnly.pendKept {V : AllocView} {rd rd' : ByteReader} {p n : Nat}
    (hw : WritesOnly rd rd' p n) (hap : ∀ q ∈ V.pending, p + n ≤ q.1 ∨ q.1 + q.2 ≤ p) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x :=
  fun q hq x h1 h2 => hw x (by rcases hap q hq with h | h <;> omega)

/-- In bytes that lay out the view, writes within an object keep the
bytes of every pending block. -/
theorem AllocView.LaidOff.pendKept_obj {V : AllocView} {X : Nat → Prop} {rd rd' : ByteReader}
    {a m : Nat} {o : Obj} (hV : V.LaidOff A X rd) (ha : V.heap a = some o) (hm : m ≤ o.extent)
    (hw : WritesOnly rd rd' a m) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x :=
  hw.pendKept fun q hq => by
    rcases (hV.2.2.1 q hq).2.2.1 a o ha with h | h
    · exact .inr h
    · exact .inl (by omega)

/-- In bytes that lay out the view, writes within an allocation record
keep the bytes of every pending block. -/
theorem AllocView.LaidOff.pendKept_block {V : AllocView} {X : Nat → Prop} {rd rd' : ByteReader}
    {p n : Nat} (hV : V.LaidOff A X rd) (hb : (p, n) ∈ V.blocks) (hw : WritesOnly rd rd' p n) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x :=
  hw.pendKept fun q hq => (hV.2.2.2.2.1 _ hb).2.2.1 q hq

/-- Writes within a block apart from everything keep the bytes of every
pending block. -/
theorem AllocView.Apart.pendKept {V : AllocView} {rd rd' : ByteReader} {p n : Nat}
    (hap : V.Apart p n) (hw : WritesOnly rd rd' p n) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x :=
  hw.pendKept hap.2.1

/-- In bytes that lay out the view, a write of the count words of
objects only keeps the bytes of every pending block. -/
theorem AllocView.LaidOff.pendKept_counts {V : AllocView} {X : Nat → Prop}
    {rd rd' : ByteReader} {W : Nat → Prop} (hV : V.LaidOff A X rd)
    (hW : ∀ c, W c → ∃ o, V.heap c = some o)
    (hw : ∀ x, (∀ c, W c → x < c ∨ c + 4 ≤ x) → rd' x = rd x) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  intro q hq x h1 h2
  refine hw x fun c hc => ?_
  obtain ⟨o, ho⟩ := hW c hc
  have := (hV.1.ok ho).2
  rcases (hV.2.2.1 q hq).2.2.1 c o ho with h | h <;> omega

theorem pendKept_trans {V : AllocView} {rd rd₁ rd' : ByteReader}
    (h₁ : ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd₁ x = rd x)
    (h₂ : ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd₁ x) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x :=
  fun q hq x h1 h2 => (h₂ q hq x h1 h2).trans (h₁ q hq x h1 h2)

/-- A count update of an object keeps the bytes of every pending block. -/
theorem RcUpdate.pendKept {V V' : AllocView} {X : Nat → Prop} {rd rd' : ByteReader}
    {f : Int → Int} {a : Nat} (hV : V.LaidOff A X rd) (h : RcUpdate f a V rd V' rd') :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  obtain ⟨o, ho, -, hw, -⟩ := h
  exact hV.pendKept_obj ho (by have := (hV.1.ok ho).2; omega) hw

/-- Stale tests' adjustments, count writes, keep the bytes of every pending
block. -/
theorem IncAdjusts.pendKept {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {X : Nat → Prop}
    {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ} {P₀ P P' : List ρ}
    (h : IncAdjusts A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') (hV : V.LaidOff A X rd) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  induction h with
  | refl => exact fun _ _ _ _ _ => rfl
  | tail h₀ h₁ ih =>
    intro q hq x hx1 hx2
    obtain ⟨_, _, hu, -⟩ := h₁.rcUpdate
    rw [RcUpdate.pendKept (h₀.laid hV) hu q (by rw [h₀.blocks.2]; exact hq) x hx1 hx2]
    exact ih hV q hq x hx1 hx2

/-- A drop keeps the bytes of every pending block: it writes counts and
frees objects with their allocation records. -/
theorem DropBy.pendKept {f : Int → Option Int} {a : Nat} {V V' : AllocView} {X : Nat → Prop}
    {rd rd' : ByteReader} (hV : V.LaidOff A X rd) (hd : DropBy f a V rd (.ok (V', rd'))) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  obtain ⟨oa, ha, hm⟩ := hd
  split at hm
  · split at hm
    · obtain ⟨-, rfl⟩ := hm; exact fun _ _ _ _ _ => rfl
    · exact hm.pendKept hV
  · obtain ⟨F, H', hD, -, hB⟩ := hm
    intro q hq x h1 h2
    have hobj := (hV.2.2.1 q hq).2.2.1
    refine hB.1 x (fun c _ o ho => ?_) (fun c _ n hcn => ?_) (fun c o _ ho _ _ => ?_)
    · rcases hobj c o ho with h | h <;> omega
    · rcases (hV.2.2.2.2.1 _ hcn).2.2.1 q hq with h | h <;> simp at h <;> omega
    · have := (hV.1.ok ho).2
      rcases hobj c o ho with h | h <;> omega

/-- In bytes that lay out the view, writes of some objects' count words
keep the bytes of every pending block. -/
theorem AllocView.LaidOff.pendKept_rcs {V : AllocView} {X : Nat → Prop}
    {rd rd' : ByteReader} {P : Nat → Obj → Prop} (hV : V.LaidOff A X rd)
    (hw : ∀ x, (∀ c o, V.heap c = some o → P c o → x < c ∨ c + 4 ≤ x) → rd' x = rd x) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  intro q hq x h1 h2
  refine hw x fun c o ho _ => ?_
  have := (hV.1.ok ho).2
  rcases (hV.2.2.1 q hq).2.2.1 c o ho with h | h <;> omega

theorem copySarray_pendKept {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {X : Nat → Prop} {rd rd' : ByteReader} (hV : V.LaidOff A X rd)
    (h : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  obtain ⟨_, _, _, _, hf, rd₁, hw, ho, hd⟩ := h
  have hk := DropBy.pendKept (hV.addObj hf hw ho).1 hd
  exact pendKept_trans (hf.2.2.2.pendKept hw) hk

theorem copyString_pendKept {E : RuntimeEnv A} {a cap r : Nat} {V V' : AllocView}
    {X : Nat → Prop} {rd rd' : ByteReader} (hV : V.LaidOff A X rd)
    (h : CopyString E a cap V rd (.ok (r, V', rd'))) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  obtain ⟨_, _, _, _, _, hf, rd₁, hw, ho, hd⟩ := h
  have hk := DropBy.pendKept (hV.addObj hf hw ho).1 hd
  exact pendKept_trans (hf.2.2.2.pendKept hw) hk

theorem copyArray_pendKept {E : RuntimeEnv A} {a r : Nat} {expand : Bool} {V V' : AllocView}
    {X : Nat → Prop} {rd rd' : ByteReader} (hV : V.LaidOff A X rd)
    (h : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    ∀ q ∈ V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = rd x := by
  obtain ⟨hh, cap, elems, ha, hf, rd₁, hw, ho, hif⟩ := h
  obtain ⟨hV₁, hr⟩ := hV.addObj hf hw ho
  refine pendKept_trans (hf.2.2.2.pendKept hw) ?_
  split at hif
  · obtain ⟨-, hw'⟩ := hif
    have hne : a ≠ r := fun e => by rw [e, hr] at ha; cases ha
    have ha' : (V.addObj r (copyArrayObj hh (expandCap cap expand) elems)).heap a =
        some (hh, .array cap elems) := by
      simp [AllocView.addObj, LeanHeap.set, hne, ha]
    exact hV₁.pendKept_obj ha' (Nat.le_refl _) hw'
  · obtain ⟨V₂, rd₂, hinc, hd⟩ := hif
    have hV₂ := hV₁.incEach hinc
    obtain ⟨rfl, hwi, -⟩ := hinc
    have hk := DropBy.pendKept hV₂ hd
    exact pendKept_trans (hV₁.pendKept_rcs hwi) hk

/-- **A primitive keeps the bytes of every pending block**, in bytes
that lay out the view: it writes objects' count words, the objects it
frees (their allocation records) and the fresh blocks of its copies. -/
theorem Prim.pendKept {X : Nat → Prop} {c p : Nat → Nat} {s : GState} {V' : AllocView}
    {rd' : ByteReader} {L' : List InFlight} (h : Prim A c p s V' rd' L')
    (hV : s.V.LaidOff A X s.rd) :
    ∀ q ∈ s.V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = s.rd x := by
  cases h with
  | scratch hw =>
    intro q hq x h1 h2
    refine Classical.byContradiction fun hne => ?_
    rcases (hw x hne).1.2.1 q hq with h | h <;> omega
  | incRefN _ _ _ _ _ _ h => unfold IncRefN at h; exact RcUpdate.pendKept hV h
  | decRefLive _ _ _ _ h => obtain ⟨_, _, _, _, h⟩ := h; exact RcUpdate.pendKept hV h
  | decRef _ h => exact DropBy.pendKept hV h
  | decRefCold _ _ h => exact DropBy.pendKept hV h
  | freeObject _ _ h =>
    obtain ⟨_, _, _, hb, -, hw⟩ := h; exact hV.pendKept_block hb hw
  | @miFree _ _ q _ op _ _ _ hq h =>
    rcases h with ⟨n, hn, -, -⟩ | ⟨_, _, _, hb, -, hw⟩
    · obtain ⟨h0, -, hH, -⟩ := hV.2.2.1 _ hn
      have := hV.1.ok hq
      rcases hH q op hq with h | h <;> simp at h <;> omega
    · exact hV.pendKept_block hb hw
  | copySarray _ _ h => exact copySarray_pendKept hV h
  | copyString _ _ h => exact copyString_pendKept hV h
  | copyArray _ _ _ h => exact copyArray_pendKept hV h
  | sarrayEnsure _ _ h =>
    obtain ⟨o, _, h⟩ := h
    split at h
    · cases h; exact fun _ _ _ _ _ => rfl
    · exact copySarray_pendKept hV h
  | stringEnsure _ _ h =>
    obtain ⟨o, _, h⟩ := h
    split at h
    · cases h; exact fun _ _ _ _ _ => rfl
    · exact copyString_pendKept hV h
  | arrayEnsure _ _ _ h =>
    obtain ⟨o, _, h⟩ := h
    split at h
    · cases h; exact fun _ _ _ _ _ => rfl
    · exact copyArray_pendKept hV h

/-- A marking keeps the bytes of every pending block: it writes marked
objects' count words. -/
theorem EnvMark.pendKept {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} {X : Nat → Prop} (h : EnvMark A M s V' rd' L')
    (hV : s.V.LaidOff A X s.rd) :
    ∀ q ∈ s.V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → rd' x = s.rd x := by
  cases h with
  | markMt _ _ _ _ _ hm =>
    obtain ⟨M', hM', -, hw, -⟩ := hm.ok
    exact hV.pendKept_counts (W := (· ∈ M')) (fun c hc => (hM'.live hc).imp fun _ h => h.1)
      fun x hx => hw x hx
  | markPersistent _ _ _ _ hm =>
    obtain ⟨M', hM', -, hw, -⟩ := hm.ok
    exact hV.pendKept_counts (W := (· ∈ M')) (fun c hc => (hM'.live hc).imp fun _ h => h.1)
      fun x hx => hw x hx

/-- **An operation in flight's step keeps every pending block's bytes**: it
writes within its destination's storage, or a count word, of allocated
objects, apart from the pending blocks. -/
theorem PendStep.pendKept {c p : Nat → Nat} {s s' : GState} {X : Nat → Prop}
    (h : PendStep A c p s s') (hV : s.V.LaidOff A X s.rd) :
    ∀ q ∈ s.V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → s'.rd x = s.rd x := by
  cases h with
  | @start _ _ w hd cap _ _ hheap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw =>
    exact hV.pendKept_obj hheap (m := Obj.extent (hd, .array cap []))
      (Nat.le_refl _) fun x hx => hw x (by simp only [Obj.extent, Layout.offSize, Layout.arrayDataOff] at hx ⊢; omega)
  | @store _ _ w hd cap xs a _ hcur hheap hlen _ _ _ _ _ _ _ _ _ _ _ _ _ hw _ _ _ hsz =>
    exact hV.pendKept_obj hheap (Nat.le_refl _) fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega)
  | resolve _ _ _ _ _ _ _ _ _ _ hinc _ hadj =>
    intro q hq x h1 h2
    obtain ⟨_, _, hV₁, -⟩ := id hinc
    rw [hadj.pendKept (hV.incRefN hinc) q (by rw [hV₁]; exact hq) x h1 h2]
    exact RcUpdate.pendKept (f := fun rc => incRefN rc _) hV hinc q hq x h1 h2
  | finish _ _ _ _ _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]
  | begin _ _ _ _ _ _ _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]
  | commit _ _ _ _ _ _ _ hinc => exact RcUpdate.pendKept hV hinc
  | getOpen hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw => exact hV.pendKept_obj hx (Nat.le_refl _) hw
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · obtain ⟨-, hrd, -⟩ := hsc hs
      exact fun _ _ _ _ _ => by rw [hrd]
    · obtain ⟨_, -, -, -, -, -, hinc, -⟩ := hpt hs
      exact RcUpdate.pendKept (f := fun rc => incRefN rc _) hV hinc
  | getCheck _ _ _ _ _ _ _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]
  | getCommit _ _ _ _ _ _ _ _ hinc => exact RcUpdate.pendKept hV hinc
  | getSkip _ _ _ _ _ _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]
  | getClose _ hx _ _ _ _ _ _ _ _ _ _ _ _ hw => exact hV.pendKept_obj hx (Nat.le_refl _) hw
  | relCheck _ _ _ _ _ _ _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]
  | staleCheck _ _ _ _ _ _ _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]
  | relCommit _ _ _ _ _ _ _ _ hinc => exact RcUpdate.pendKept hV hinc
  | relAbort _ _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]
  | staleAbort _ _ hrd => exact fun _ _ _ _ _ => by rw [hrd]

/-- A deletion step keeps the bytes of every pending block: it writes
objects' count words and links, and frees objects with their allocation
records. -/
theorem DelStep.pendKept {c : Nat → Nat} {s s' : GState} {X : Nat → Prop}
    (h : DelStep A c s s') (hV : s.V.LaidOff A X s.rd) :
    ∀ q ∈ s.V.pending, ∀ x, q.1 ≤ x → x < q.1 + q.2 → s'.rd x = s.rd x := by
  cases h with
  | start ha _ _ _ _ _ _ _ _ _ hw =>
    exact hV.pendKept_obj ha (by have := (hV.1.ok ha).2; omega) hw
  | scanLive _ _ _ _ _ _ _ _ hup => exact RcUpdate.pendKept hV hup
  | scanFinal _ _ _ _ _ hw₀ _ _ _ _ _ _ _ _ _ hw =>
    exact hV.pendKept_obj hw₀ (by have := (hV.1.ok hw₀).2; omega) hw
  | scanCheck _ _ _ _ _ _ _ _ _ _ _ _ _ hrd => rw [hrd]; exact fun _ _ _ _ _ => rfl
  | scanCommit _ _ _ _ _ _ _ _ _ _ hup => exact RcUpdate.pendKept hV hup
  | scanAbort _ _ _ _ hrd => rw [hrd]; exact fun _ _ _ _ _ => rfl
  | free _ _ _ _ _ _ hf => obtain ⟨_, _, _, hb, -, hw⟩ := hf; exact hV.pendKept_block hb hw
  | pop _ _ _ _ _ hrd => rw [hrd]; exact fun _ _ _ _ _ => rfl
  | finish _ _ hrd => rw [hrd]; exact fun _ _ _ _ _ => rfl

/-- A block apart from nothing: the empty one at address 0. -/
theorem AllocView.apart_zero (V : AllocView) : V.Apart 0 0 :=
  ⟨fun _ _ _ => .inl (Nat.zero_le _), fun _ _ => .inl (Nat.zero_le _),
    fun _ _ => .inl (Nat.zero_le _)⟩

/-- **What an allocator step writes**: one block, a token's pending
block or one apart from everything (a new one, or the empty one). -/
theorem AllocStep.writes {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') :
    ∃ q m, (((q, m) ∈ s.raw ++ s.resv ∧ (q, m) ∈ s.V.pending) ∨ s.V.Apart q m) ∧
      WritesOnly s.rd s'.rd q m := by
  cases h with
  | @alloc _ _ q m _ _ hap _ hw => exact ⟨q, m, .inr hap, hw⟩
  | @reserve _ _ q _ hap _ hw => exact ⟨q, _, .inr hap, hw⟩
  | @init _ _ q n q' m hr hp h1 h2 _ hw =>
    exact ⟨q, n, .inl ⟨List.mem_append_left _ hr, hp⟩, fun x hx => hw x (by omega)⟩
  | adopt _ _ _ _ _ _ _ hrd => exact ⟨0, 0, .inr s.V.apart_zero, fun x _ => by rw [hrd]⟩
  | retire _ _ _ _ _ _ _ hrd => exact ⟨0, 0, .inr s.V.apart_zero, fun x _ => by rw [hrd]⟩
  | @free _ _ q n hr hp _ hw =>
    exact ⟨q, n, .inl ⟨by rcases hr with hr | hr <;> simp [hr], hp⟩, hw⟩

/-- **Every other thread's step writes at most one pending block, a
token's**: in bytes that lay out the view, there is a block, a token's
pending block or one apart from everything, such that every other
pending block keeps its bytes. All but an allocator step keep every
pending block's bytes. -/
theorem EnvStepP.pendWrites {P : Nat → Prop} {X Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepP A Ψ Q P hf c p s s') (hV : s.V.LaidOff A X s.rd) :
    ∃ q m, (((q, m) ∈ s.raw ++ s.resv ∧ (q, m) ∈ s.V.pending) ∨ s.V.Apart q m) ∧
      ∀ b ∈ s.V.pending, b ≠ (q, m) → ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.rd x = s.rd x := by
  have none : (∀ b ∈ s.V.pending, ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.rd x = s.rd x) →
      ∃ q m, (((q, m) ∈ s.raw ++ s.resv ∧ (q, m) ∈ s.V.pending) ∨ s.V.Apart q m) ∧
        ∀ b ∈ s.V.pending, b ≠ (q, m) → ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.rd x = s.rd x :=
    fun hall => ⟨0, 0, .inr s.V.apart_zero, fun b hb _ => hall b hb⟩
  cases h with
  | prim h => exact none (h.1.pendKept hV)
  | stale h =>
    obtain ⟨g₁, hg, ha, -⟩ := h
    refine none fun q hq x h1 h2 => ?_
    rw [ha.pendKept (hg.1.laid hV) q (by rw [hg.1.pending_eq hV]; exact hq) x h1 h2]
    exact hg.1.pendKept hV q hq x h1 h2
  | mark hm => exact none (hm.pendKept hV)
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpb => exact none hpb
  | write hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw => exact none (hV.pendKept_obj hx (Nat.le_refl _) hw)
  | del h => exact none (h.pendKept hV)
  | pending h => exact none (h.pendKept hV)
  | slot hy _ _ _ _ _ _ _ _ _ _ hw => exact none (hV.pendKept_obj hy (Nat.le_refl _) hw)
  | update hu => exact none (hV.pendKept_obj hu.obj (Nat.le_refl _) hu.writes)
  | walk hw =>
    obtain ⟨N, hW⟩ := hw.writes
    exact none (hV.pendKept_counts (W := (· ∈ N))
      (fun c hc => by obtain ⟨o, ho, -⟩ := (hW.2.1 c hc).2.2.2.1; exact ⟨o, ho⟩)
      fun x hx => hW.2.2.1.2.1 x hx)
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp => exact none (hp.1.pendKept hV)
    | spendDel _ _ _ hdl => exact none (hdl.pendKept hV)
    | release _ _ _ _ e => subst e; exact none fun _ _ _ _ _ => rfl
    | erase _ _ _ _ _ e => subst e; exact none fun _ _ _ _ _ => rfl
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; exact none fun _ _ _ _ _ => rfl
    | spendAbort _ _ _ _ e => subst e; exact none fun _ _ _ _ _ => rfl
    | spendCommit _ _ _ _ _ _ _ _ _ _ _ hup => exact none (RcUpdate.pendKept hV hup)
  | alloc h =>
    obtain ⟨q, m, hqm, hw⟩ := h.writes
    refine ⟨q, m, hqm, fun b hb hne x h1 h2 => hw x ?_⟩
    rcases hqm with ⟨-, hqp⟩ | hap
    · rcases (hV.2.2.1 b hb).2.2.2 _ hqp (Ne.symm hne) with e | e <;> simp at e <;> omega
    · rcases hap.2.1 b hb with e | e <;> omega

/-- `EnvStep.pendWrites` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.pendWrites {X Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hV : s.V.LaidOff A X s.rd) :
    ∃ q m, (((q, m) ∈ s.raw ++ s.resv ∧ (q, m) ∈ s.V.pending) ∨ s.V.Apart q m) ∧
      ∀ b ∈ s.V.pending, b ≠ (q, m) → ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.rd x = s.rd x :=
  EnvStepP.pendWrites (P := fun _ => False) h hV

/-- The call's own step keeps the bytes of every pending block but its
own: a primitive writes none, and an allocator step only the call's. -/
theorem OwnStepM.pendKept {Qm : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hV : s.Laid A hf) (ht : s.g.TokensOK) :
    ∀ q ∈ s.g.V.pending, ¬ s.mineTok q → ∀ x, q.1 ≤ x → x < q.1 + q.2 → s'.g.rd x = s.g.rd x := by
  intro q hq hnm
  cases h with
  | prim hp => exact hp.1.pendKept hV q hq
  | alloc _ _ _ hoth => exact (hoth q (ht.2.2.2 q hq) hnm).2.2
  | update hu => exact hV.present.pendKept_obj hu.obj (Nat.le_refl _) hu.writes q hq
  | thunk obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ writes =>
    exact hV.present.pendKept_obj obj (Nat.le_refl _) writes q hq
  | refx hrefx =>
    obtain ⟨obj, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, writes, _, _, _, _, _, _,
        _⟩ := hrefx
    exact hV.present.pendKept_obj obj (Nat.le_refl _) writes q hq
  | walk step =>
    obtain ⟨N, hW⟩ := step.writes
    exact hV.pendKept_counts (W := (· ∈ N))
      (fun c hc => by obtain ⟨o, ho, -⟩ := (hW.2.1 c hc).2.2.2.1; exact ⟨o, ho⟩)
      (fun x hx => hW.2.2.1.2.1 x hx) q hq

/-- **Along a run, the caller's tokens keep their blocks' bytes**: from a
state of the discipline laid out, with well-formed tokens, a block the
caller holds a token of (`hfTok`) stays the caller's token, an allocator
block, pending, and its bytes as they were, through every step of the
run, the call's (which writes only its own tokens' blocks,
`OwnStepM.pendKept`) and every other thread's (which changes no token of
the call's or the caller's, `OtherStep.tokens`). -/
theorem GRun.pendingBytes {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
    (hV : s.Laid A hf) (ht : s.g.TokensOK) {b : Nat × Nat} (hb : s.hfTok b) :
    s'.hfTok b ∧ b ∈ s'.g.raw ++ s'.g.resv ∧ b ∈ s'.g.V.pending ∧
      ∀ x, b.1 ≤ x → x < b.1 + b.2 → s'.g.rd x = s.g.rd x := by
  induction h with
  | done =>
    have hm := hd.tokens.2 b (.inr hb)
    exact ⟨hb, hm, ht.2.1 b hm, fun _ _ _ => rfl⟩
  | own hs _ ih =>
    have hm := hd.tokens.2 b (.inr hb)
    have hk := hs.pendKept hV ht b (ht.2.1 b hm) fun hmt => hd.tokens.1 b hmt hb
    obtain ⟨h1, h2, h3, h4⟩ := ih (hs.discipline hd).2.1 (hs.laid hd hV) (hs.tokens hV ht)
      (by rw [hs.hfTok_eq hd.inv]; exact hb)
    exact ⟨h1, h2, h3, fun x hx1 hx2 => (h4 x hx1 hx2).trans (hk x hx1 hx2)⟩
  | env hs _ ih =>
    have hk := (hs.tokens b (.inr hb)).2.2
    obtain ⟨h1, h2, h3, h4⟩ := ih (hs.discipline hd).2.1 (hs.laid hd hV) (hs.1.tokens hV ht)
      (by rw [hs.hfTok_eq]; exact hb)
    exact ⟨h1, h2, h3, fun x hx1 hx2 => (h4 x hx1 hx2).trans (hk x hx1 hx2)⟩

/-! ## Closure of a footprint -/

/-- **The structural part, exactly**: in bytes that lay out `H`, the
heap cut down to `p`'s footprint is encoded if and only if no slot of an
object of the footprint dangles (every reference of it is to an object
of `H`). -/
theorem LeanHeap.LaidOut.footOf_encodes_iff {H : LeanHeap} {rd : ByteReader} {p : Nat}
    (hL : H.LaidOut A rd) :
    Encodes A (H.footOf p) rd ↔
      ∀ y o, Footprint H p y → H y = some o → ∀ r ∈ o.2.refs, H.Live r := by
  have hlive : ∀ r, Footprint H p r → ((H.footOf p).Live r ↔ H.Live r) := fun r hr => by
    simp only [LeanHeap.Live, LeanHeap.footOf, hr, ite_true]
  constructor
  · intro hE y o hy ho r hr
    have hy' : H.footOf p y = some o := by simp only [LeanHeap.footOf, hy, ite_true]; exact ho
    exact (hlive r (.edge hy ho hr)).mp (hE.2.1 y o hy' r hr)
  · intro hcl
    refine ⟨fun a o h => hL.objAt (LeanHeap.footOf_some h).2, fun y o h r hr => ?_,
      fun a b oa ob ha hb hne => hL.2 a b oa ob (LeanHeap.footOf_some ha).2
        (LeanHeap.footOf_some hb).2 hne⟩
    obtain ⟨hy, hy'⟩ := LeanHeap.footOf_some h
    exact (hlive r (.edge hy hy' hr)).mpr (hcl y o hy hy' r hr)

/-- **The structural part, off the exceptions**: in bytes that lay out
`H` off `X`, the heap cut down to a footprint off `X` is encoded if and
only if no slot of an object of the footprint dangles. -/
theorem LeanHeap.LaidOff.footOf_encodes_iff {X : Nat → Prop} {H : LeanHeap} {rd : ByteReader}
    {p : Nat} (hL : H.LaidOff A X rd) (hX : ∀ y, Footprint H p y → ¬ X y) :
    Encodes A (H.footOf p) rd ↔
      ∀ y o, Footprint H p y → H y = some o → ∀ r ∈ o.2.refs, H.Live r := by
  have hL' : (H.footOf p).LaidOut A rd :=
    ⟨fun a o h => hL.objAt (LeanHeap.footOf_some h).2 (hX a (LeanHeap.footOf_some h).1),
      fun a b oa ob ha hb hne => hL.2.2 a b oa ob (LeanHeap.footOf_some ha).2
        (LeanHeap.footOf_some hb).2 hne⟩
  have hlive : ∀ r, Footprint H p r → ((H.footOf p).Live r ↔ H.Live r) := fun r hr => by
    simp only [LeanHeap.Live, LeanHeap.footOf, hr, ite_true]
  constructor
  · intro hE y o hy ho r hr
    have hy' : H.footOf p y = some o := by simp only [LeanHeap.footOf, hy, ite_true]; exact ho
    exact (hlive r (.edge hy ho hr)).mp (hE.2.1 y o hy' r hr)
  · intro hcl
    refine hL'.encodes fun y o h r hr => ?_
    obtain ⟨hy, hy'⟩ := LeanHeap.footOf_some h
    exact (hlive r (.edge hy hy' hr)).mpr (hcl y o hy hy' r hr)

section Discipline

variable {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}

/-- Under the discipline, what is physically reachable from a visible
object is visible: a visible object is no `stale` source
(`Discipline.noStale`), so each of its slots is an owning edge. -/
theorem Discipline.footprint_visible (hd : Discipline Q hf s) {w : Nat} (hw : Visible hf s w)
    {y : Nat} (hy : Footprint s.g.V.heap w y) : Visible hf s y := by
  induction hy with
  | root h => rw [h.1]; exact hw
  | @edge a b o _ ho hb ih =>
    exact .edge ih ho (by rw [hd.noStale ih b]; exact List.count_pos_iff.mpr hb) trivial

/-- A footprint is of an address that is not a tagged scalar. -/
theorem Footprint.nonscalar {H : LeanHeap} {w y : Nat} (h : Footprint H w y) : ¬ IsScalar w := by
  induction h with
  | root h => obtain ⟨rfl, h⟩ := h; exact h
  | edge _ _ _ ih => exact ih

/-- At a state of the discipline laid out off its deletion list and what
the call may not see, the heap cut down to the footprint of a visible
object (or of a scalar, whose footprint is empty) is encoded in its
bytes: what the footprint reaches is visible (so off the deletion list,
`Visible.live`). -/
theorem Discipline.footEncodes_visible (hd : Discipline Q hf s) (hV : s.Laid A hf)
    {w : Nat} (hw : ¬ IsScalar w → Visible hf s w) : Encodes A (s.g.V.heap.footOf w) s.g.rd := by
  have hv : ∀ y, Footprint s.g.V.heap w y → Visible hf s y := fun _ hy =>
    hd.footprint_visible (hw hy.nonscalar) hy
  exact (hV.1.footOf_encodes_iff fun y hy hX =>
      hX.elim (Visible.live hd.inv.1 hd.held_ge (hv y hy)).2 (· (hv y hy))).mpr
    fun _ _ hy ho _ hr => (Visible.live hd.inv.1 hd.held_ge (hv _ (.edge hy ho hr))).1

end Discipline

/-- What a heap with the same shapes along `w`'s footprint reaches from
`w`, the first reaches. -/
theorem Footprint.back_of_shapes {H H' : LeanHeap} {w a : Nat}
    (hag : ∀ a, Footprint H w a → SameShape H H' a) (h : Footprint H' w a) : Footprint H w a := by
  induction h with
  | root h => exact Reachable.root h
  | @edge a b o _ ho hb ih =>
    obtain ⟨hd, bd⟩ := o
    obtain ⟨hd', ho', -, -⟩ := SameShape.some (H := H') (H' := H) (hag a ih).symm ho
    exact Reachable.edge ih ho' hb

/-! ## A run's safe publication -/

section Run

variable {Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat} {s s' : RunState}

/-- A footprint protected at the run's entry is protected at its end:
the run is a `Rely` step on `Q`, which keeps the shapes along it. -/
theorem GRun.footprint_protected (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) {w : Nat} (hQ : ∀ a, Footprint s.g.V.heap w a → Q a) :
    ∀ a, Footprint s'.g.V.heap w a → Q a := by
  have hr := (h.call hd).2.2.2.2
  exact fun a ha => hQ a (Footprint.back_of_shapes (fun b hb => (hr b (hQ b hb)).1) ha)

/-- **The structural part, derived**: from the discipline and the
layout at entry, the run's own bytes at the end encode the heap cut down
to the footprint of an object the call may see at the end (`Visible`:
one the call or its caller holds, or one reached from such through
owning edges, a borrowed field included), unless it is a scalar: what
its footprint reaches is visible. -/
theorem GRun.footEncodes (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) (hV : s.Laid A hf) {w : Nat} (hw : ¬ IsScalar w → Visible hf s' w) :
    Encodes A (s'.g.V.heap.footOf w) s'.g.rd :=
  (h.call hd).1.footEncodes_visible (h.laid hd hV) hw

/-- An object the caller holds a reference to is visible. -/
theorem Visible.of_held {hf : Nat → Nat} {s : RunState} {w : Nat} (hw : 0 < hf w) :
    Visible hf s w :=
  .root (.inl (by omega))

/-- **The run's bytes are safely published** on the footprint of an
object visible at the end: `SafelyPublished` of `s'.g.rd`, with no
publication premise. -/
theorem GRun.safelyPublished_run (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) (hV : s.Laid A hf) {w : Nat} (hw : ¬ IsScalar w → Visible hf s' w) :
    SafelyPublished A s'.g.V.heap w s'.g.rd :=
  .of_encodes (h.footEncodes hd hV hw)

/-- The run's bytes are safely published on the footprint of what the
call may see at the end (`Visible`), protected or not. -/
theorem GRun.safelyPublished_visible (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) (hV : s.Laid A hf) {w : Nat} (hw : Visible hf s' w) :
    SafelyPublished A s'.g.V.heap w s'.g.rd :=
  .of_encodes ((h.call hd).1.footEncodes_visible (h.laid hd hV) fun _ => hw)

/-- And on the footprint of what the call reaches at the end
(`CallAccessible`). -/
theorem GRun.safelyPublished_reach (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) (hV : s.Laid A hf) {w : Nat} (hw : CallAccessible hf s' w) :
    SafelyPublished A s'.g.V.heap w s'.g.rd :=
  h.safelyPublished_visible hd hV hw.visible

/-- **Reading a protected object through the run's bytes**: `GRun.valueAt`
with the reader `s'.g.rd`, the run's own bytes, and no publication
premise; the layout at entry is asked instead, and that the object is
visible at the end (unless `w` is a scalar): held by the call or its
caller, or reached from such, as a field borrowed from a held object
is. -/
theorem GRun.valueAt_run {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {w : Nat}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
    (hV : s.Laid A hf) (hw : ¬ IsScalar w → Visible hf s' w)
    (hQ : ∀ a, Footprint s.g.V.heap w a → Q a)
    (hx : LeanRepr.boxed s.g.V.heap x w) :
    ValueAt A s'.g.rd w x ∧ LeanRepr.boxed s'.g.V.heap x w ∧
      (¬ IsScalar w → ∀ o o', s.g.V.heap w = some o → s'.g.V.heap w = some o' → o.1.rc < 0 →
        (hf w : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧
          ((hf w : Int) ≤ -o'.1.rc ∨ o'.1.rc ≤ Layout.rcStickyDrop)) :=
  h.valueAt hd hQ hx (h.safelyPublished_run hd hV hw)

/-- `GRun.valueAt_run` for an object the caller holds a reference to. -/
theorem GRun.valueAt_run_held {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {w : Nat}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
    (hV : s.Laid A hf) (hw : ¬ IsScalar w → 0 < hf w) (hQ : ∀ a, Footprint s.g.V.heap w a → Q a)
    (hx : LeanRepr.boxed s.g.V.heap x w) :
    ValueAt A s'.g.rd w x ∧ LeanRepr.boxed s'.g.V.heap x w ∧
      (¬ IsScalar w → ∀ o o', s.g.V.heap w = some o → s'.g.V.heap w = some o' → o.1.rc < 0 →
        (hf w : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧
          ((hf w : Int) ≤ -o'.1.rc ∨ o'.1.rc ≤ Layout.rcStickyDrop)) :=
  h.valueAt_run hd hV (fun hs => .of_held (hw hs)) hQ hx

/-- In a run's end state, agreement along the cut-down heap's stable
footprint and along the whole heap's are the same premise: the layout
puts no object at a tagged scalar's address. -/
theorem GRun.readerAgrees_footOf_iff (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) (hV : s.Laid A hf) {w : Nat} {rd : ByteReader} :
    ReaderAgrees (s'.g.V.heap.footOf w) w rd s'.g.rd ↔ ReaderAgrees s'.g.V.heap w rd s'.g.rd :=
  LeanObjectModel.readerAgrees_footOf_iff fun a o ho => by
    have h8 := ((h.laid hd hV).1.ok ho).1.2.1
    simp only [IsScalar]; omega

/-- **Reading through the reading thread's reader, given only the
visibility premise**: `GRun.valueAt` for a reader `rd` that agrees with
the run's bytes along the cut-down heap's stable footprint
(`ReaderAgrees`; the whole heap's is the same, `GRun.readerAgrees_footOf_iff`). That
premise is exactly what happens-before edges from each object's
initialisation and from each ownership handoff to the call must give,
discharged with the C memory model in kim-em/lean-c-ffi-proofs
(`lean-verified-c-compiler`'s milestone 10), not here. -/
theorem GRun.valueAt_agrees {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {w : Nat}
    {rd : ByteReader} (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) (hV : s.Laid A hf) (hw : ¬ IsScalar w → Visible hf s' w)
    (hQ : ∀ a, Footprint s.g.V.heap w a → Q a)
    (hx : LeanRepr.boxed s.g.V.heap x w) (hag : ReaderAgrees (s'.g.V.heap.footOf w) w rd s'.g.rd) :
    ValueAt A rd w x ∧ LeanRepr.boxed s'.g.V.heap x w ∧
      (¬ IsScalar w → ∀ o o', s.g.V.heap w = some o → s'.g.V.heap w = some o' → o.1.rc < 0 →
        (hf w : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧
          ((hf w : Int) ≤ -o'.1.rc ∨ o'.1.rc ≤ Layout.rcStickyDrop)) :=
  h.valueAt hd hQ hx (.of_readerAgrees (h.footEncodes hd hV hw) hag)

end Run

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `Discipline.footEncodes_visible` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.footEncodes_visible : type_of% @Discipline.footEncodes_visible := @Discipline.footEncodes_visible

/-- `Discipline.footprint_visible` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.footprint_visible : type_of% @Discipline.footprint_visible := @Discipline.footprint_visible

end LeanObjectModel
