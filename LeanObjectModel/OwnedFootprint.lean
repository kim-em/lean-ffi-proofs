/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalFrame
public import LeanObjectModel.RelyPublish

/-!
# The owned footprint, and calls that write among other threads (milestone 5)

`Footprint H w` (`Ownership.lean`) is what a representation fact at `w`
reads: everything physically reachable from `w`, through every slot,
`stale` ones included. `Interleaved.valueAt_rc` (`RelyRC.lean`) protects
that set, and asks the call's own steps to be `Rely` steps on it: a
read-only call. The global forms of a call's run, application and
forcing (`CallGlobal.lean`, `ApplyGlobal.lean`, framed by
`GlobalFrame.lean`) keep less, and ask less: they keep what the
references outside the call reach through owning edges
(`GlobalProtected`, `OwnedReach` on the entry ledger), and may write or
free an object reached only through a `stale` edge (one the call holds
at count 1). And they move counts of protected objects as `Rely` does
not allow: `Rely` lets a multi-threaded count move within its bound,
but keeps a single-threaded one fixed, which the call's own increments
and drops of its single-threaded objects change. This file states what a call among
other threads needs over the owned reach.

- **The owned footprint** (`OwnedFootprint H L w`): the objects reached
  from `w` through owning edges, an edge from `y` to `x` owning when the
  ledger `L` has fewer `stale y x` entries than `y` has slots to `x`. It
  is inside the physical footprint (`OwnedFootprint.footprint`), and is
  all of it when each source–target pair of it keeps an owning slot
  (`FootClean`, `Footprint.ownedFootprint`); the owned footprint of a word the caller
  keeps is protected (`OwnedFootprint.globalProtected`, on a ledger with
  no more `stale` entries on its edges; across forcing, when it avoids
  the thunk, `OwnedFootprint.globalProtectedOff`), and the protected
  objects are the owned footprints of the references outside
  (`GlobalProtected.ownedFootprint`). It depends on the heap only
  through the shapes along it (`OwnedFootprint.of_shape`), so other
  threads' `Rely` steps keep it (`OwnedFootprint.rely`).
- **What `Rely` needs, restated** (`Interleaved.sameShape`): of the
  other threads' steps, `Rely` on the protected set `Q` (its shapes);
  of the call's own steps, only that they keep the shapes of `Q`, from
  any state whose shapes on `Q` are those at entry, not `Rely` (their
  counts move as they will). Then a word whose physical footprint is in
  `Q` keeps its representation (`Interleaved.boxed_on`) and, read
  through a safely published reader, its value (`Interleaved.valueAt_on`).
  With `Q` the owned footprint (`Interleaved.valueAt_owned`), the other
  threads' RC steps need protect only it (`EnvRC (OwnedFootprint H L p)`,
  implied by `EnvRC (Footprint H p)`, `EnvRC.mono`), and the word read
  must have a clean footprint (`FootClean`): `ValueAt` and
  `SafelyPublished` read the physical footprint (and `LeanHeap.footOf`,
  the cut-down heap, is not redefined). What is kept is the shapes along
  it, not its objects verbatim: the counts in the cut-down heap at the
  end may differ from those at entry, and its encoding is the premise
  at the end.
- **From the global forms** (`GlobalFrame.sameShape_ownedFootprint`,
  `HeapFrame.sameShape_ownedFootprintOff`): the frame a call's run or an
  application keeps (`GlobalFrame`, from `CallPost.globalFrame`,
  `Apply.globalFrame`), and the one forcing keeps (on
  `GlobalProtectedOff`, from `ThunkForce.globalFrame`), give the own-step
  premise of `Interleaved.sameShape` on the owned footprint of a word
  the caller keeps, when the segment's ledger has no more `stale`
  entries on the footprint's edges than the entry ledger.
- **With the ledger carried** (`FrameSeg`, `GRun.sameShape_owned`,
  `GRun.valueAt_on`, `GRun.valueAt_owned`): over run states, which carry the ledger, a
  call's run interleaves segments of its own transitions, each framed
  (`GlobalFrame`, or `GlobalProtectedOff` across forcing) over the
  ledger of the state it starts from, with the other threads' steps.
  The invariant at each boundary is that the shapes of the entry owned
  footprint are those at entry and no `stale` entry about an edge from
  it was added; then it is inside the next segment's protected objects.
  The call's segments add none (`stale_le_of_skips`, its skips). The
  other threads' side is a premise of the run (`henv`), shapes and
  `stale` entries both, an obligation of its own: `Rely` gives the
  shapes, and `EnvStep.stale_eq` the `stale` entries of a modelled step
  only from a state in deletion shape (`GState.DelShape`) for a source
  off the deletion list, of the protected objects or retained, that
  survives the step, which `henv`'s
  hypotheses do not give (a deletion's scan can leave the heap as it is
  and add a `stale` entry from its active object, which is on the
  list).
- **Under the discipline** (`Discipline.footClean`): a `Visible` object
  is no `stale` source, nor is anything it reaches, so its footprint is
  clean, and the owned and physical footprints are one
  (`Discipline.ownedFootprint_iff`); `GRun`'s lemmas over
  `OwnStep`/`OtherStep` (`RelyPublish.lean`) need no owned form.

The heap-level forms (`Interleaved`) do not carry the ledger: `EnvRC`
picks each step's RC state afresh, so a later segment's ledger is not
related to the entry one there, and the bridges take the `stale` bound
as a premise (`hs`); the run-state forms carry it. What is not here:
interference inside a segment (an application or a forcing is one
segment, sequential), the segments' own premises at each boundary
(`CallReads`, the operations' ledger conditions), and that the
discipline (`Discipline`) holds for runs whose own steps are such
segments rather than `OwnStep`s, so the layout of the bytes at the end
(`GRun.laid`) is not derived for them: the reader's publication is a
premise.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Owning reach, generally -/

section Reach

variable {H H' : LeanHeap} {L L' : List InFlight} {P P' roots roots' : Nat → Prop}

/-- Owning reach depends on the heap only through the shapes along it. -/
theorem OwnedReach.iff_of_shape (hsh : ∀ c, OwnedReach H L P roots c → SameShape H H' c)
    {c : Nat} : OwnedReach H' L P roots c ↔ OwnedReach H L P roots c := by
  constructor
  · intro h
    induction h with
    | root h => exact .root h
    | @edge y x o' _ ho' hlt hP ih =>
      obtain ⟨hd, b⟩ := o'
      obtain ⟨hd', hy, -, -⟩ := SameShape.some (H := H') (H' := H) (hsh y ih).symm ho'
      exact .edge ih hy hlt hP
  · intro h
    induction h with
    | root h => exact .root h
    | @edge y x o hy ho hlt hP ih =>
      obtain ⟨hd, b⟩ := o
      obtain ⟨hd', hy', -, -⟩ := (hsh y hy).some ho
      exact .edge ih hy' hlt hP

/-- A ledger with no more `stale` entries on the edges, more roots and a
weaker side condition reach more. -/
theorem OwnedReach.mono
    (hs : ∀ y x, OwnedReach H L P roots y → L'.count (.stale y x) ≤ L.count (.stale y x))
    (hr : ∀ r, roots r → roots' r) (hP : ∀ x, P x → P' x) {x : Nat}
    (h : OwnedReach H L P roots x) : OwnedReach H L' P' roots' x := by
  induction h with
  | root h => exact .root (hr _ h)
  | @edge y x o hy ho hlt hPx ih => exact .edge ih ho (Nat.lt_of_le_of_lt (hs y x hy) hlt) (hP x hPx)

end Reach

/-! ## The owned footprint -/

/-- **The owned footprint** of `w` on the ledger `L` (trusted,
docs/TRUST.md): the addresses reached from `w`, when `w` is not a tagged
scalar (as `Footprint`: `w` itself is in it whether or not an object is
there, null included, and every later address is a slot of an object of
`H`), through owning edges (`OwnedReach`: an edge from `y` to `x` is
owning when `L` has fewer `stale y x` entries than `y` has slots to
`x`). It is `Footprint` with the `stale` edges left out: a `stale`
edge's reference is elsewhere, and its target may be an object a call
holds at count 1, which it may write in place or free. -/
def OwnedFootprint (H : LeanHeap) (L : List InFlight) (w : Nat) : Nat → Prop :=
  OwnedReach H L (fun _ => True) fun a => a = w ∧ ¬ IsScalar a

/-- **Every edge of `w`'s footprint is owning** (trusted, docs/TRUST.md):
for each object `y` physically reachable from `w` and each address `x`
one of its slots holds (whether or not an object is still there: freeing
a `stale` slot's target does not make the slot owning), the ledger has fewer `stale y x` entries than `y` has
slots to `x`, so the physical and owned footprints are one
(`FootClean.ownedFootprint_iff`). It is a test on source–target pairs,
not on slots: `y` with two slots to `x` and one `stale y x` entry passes,
one of its slots discounted, since what is reached is the same. -/
def FootClean (H : LeanHeap) (L : List InFlight) (w : Nat) : Prop :=
  ∀ y o x, Footprint H w y → H y = some o → x ∈ o.2.refs →
    L.count (.stale y x) < o.2.refs.count x

section Owned

variable {H H' : LeanHeap} {L L₁ : List InFlight} {w a : Nat}

theorem OwnedFootprint.root (hw : ¬ IsScalar w) : OwnedFootprint H L w w := OwnedReach.root ⟨rfl, hw⟩

/-- The owned footprint is inside the physical one. -/
theorem OwnedFootprint.footprint (h : OwnedFootprint H L w a) : Footprint H w a :=
  OwnedReach.reachable h

/-- A clean footprint is owned. -/
theorem Footprint.ownedFootprint (hc : FootClean H L w) (h : Footprint H w a) :
    OwnedFootprint H L w a :=
  Reachable.ownedReach (fun y o x hy ho hx => hc y o x hy ho hx) h

theorem FootClean.ownedFootprint_iff (hc : FootClean H L w) :
    OwnedFootprint H L w a ↔ Footprint H w a :=
  ⟨OwnedFootprint.footprint, Footprint.ownedFootprint hc⟩

/-- A footprint no object of which is a `stale` source is clean. -/
theorem FootClean.of_noStale (h : ∀ y, Footprint H w y → ∀ x, L.count (.stale y x) = 0) :
    FootClean H L w := fun y _ x hy _ hx => by
  rw [h y hy x]; exact List.count_pos_iff.mpr hx

/-- What the owned footprint of an object in an owned footprint reaches
is in the latter. -/
theorem OwnedFootprint.trans {u : Nat} (hu : OwnedFootprint H L w u) (h : OwnedFootprint H L u a) :
    OwnedFootprint H L w a :=
  OwnedReach.trans_roots (fun _ ⟨hr, _⟩ => hr ▸ hu) h

/-- **The owned footprint depends on the heap only through the shapes
along it.** -/
theorem OwnedFootprint.of_shape (hsh : ∀ c, OwnedFootprint H L w c → SameShape H H' c) {c : Nat} :
    OwnedFootprint H' L w c ↔ OwnedFootprint H L w c :=
  OwnedReach.iff_of_shape hsh

/-- Other threads' steps keep the owned footprint they protect. -/
theorem OwnedFootprint.rely {held : Nat → Nat} (hr : Rely (OwnedFootprint H L w) held H H')
    {c : Nat} : OwnedFootprint H' L w c ↔ OwnedFootprint H L w c :=
  OwnedFootprint.of_shape fun c hc => (hr c hc).1

/-- **The owned footprint of a word the caller keeps is protected**, on
a ledger `L₁` with no more `stale` entries on its edges than `L`. -/
theorem OwnedFootprint.globalProtected {ext : Nat → Nat} (hw : ¬ IsScalar w → 0 < ext w)
    (hs : ∀ y x, OwnedFootprint H L w y → L₁.count (.stale y x) ≤ L.count (.stale y x))
    (h : OwnedFootprint H L w a) : GlobalProtected ext L₁ H a :=
  OwnedReach.mono hs (fun _ ⟨hr, hns⟩ => hr ▸ hw (hr ▸ hns)) (fun _ h => h) h

/-- Across forcing the thunk `t`: the owned footprint of a word the
caller keeps, when it avoids `t`. -/
theorem OwnedFootprint.globalProtectedOff {ext : Nat → Nat} {t : Nat}
    (hw : ¬ IsScalar w → 0 < ext w) (ht : ∀ y, OwnedFootprint H L w y → y ≠ t)
    (hs : ∀ y x, OwnedFootprint H L w y → L₁.count (.stale y x) ≤ L.count (.stale y x))
    (h : OwnedFootprint H L w a) : GlobalProtectedOff t ext L₁ H a := by
  have ha' := h
  induction h with
  | root hr => obtain ⟨rfl, hns⟩ := hr; exact .root ⟨hw hns, ht _ ha'⟩
  | @edge y x o hy ho hlt _ ih =>
    exact .edge (ih hy) ho (Nat.lt_of_le_of_lt (hs y x hy) hlt) (ht x ha')

/-- **The protected objects are the owned footprints of the references
outside the call**, when none of those is a tagged scalar. -/
theorem GlobalProtected.ownedFootprint {ext : Nat → Nat} (hns : ∀ q, 0 < ext q → ¬ IsScalar q) :
    GlobalProtected ext L H a ↔ ∃ w, 0 < ext w ∧ OwnedFootprint H L w a := by
  constructor
  · intro h
    induction h with
    | root h => exact ⟨_, h, .root (hns _ h)⟩
    | edge _ ho hlt _ ih =>
      obtain ⟨w, hw, hy⟩ := ih
      exact ⟨w, hw, .edge hy ho hlt trivial⟩
  · rintro ⟨w, hw, h⟩
    exact OwnedFootprint.globalProtected (fun _ => hw) (fun _ _ _ => Nat.le_refl _) h

end Owned

/-! ## What `Rely` needs of a call that writes -/

section Interleaved

variable {own env own' env' : LeanHeap → LeanHeap → Prop} {Q : Nat → Prop} {H H' : LeanHeap}

/-- More steps, more runs. -/
theorem Interleaved.mono (hown : ∀ H₁ H₂, own H₁ H₂ → own' H₁ H₂)
    (henv : ∀ H₁ H₂, env H₁ H₂ → env' H₁ H₂) (h : Interleaved own env H H') :
    Interleaved own' env' H H' := by
  induction h with
  | done H => exact .done H
  | own hs _ ih => exact .own (hown _ _ hs) ih
  | env hs _ ih => exact .env (henv _ _ hs) ih

/-- **The shapes of `Q` survive a run of a call that writes, among other
threads**: the other threads' steps keep them (`Rely`'s shapes), and
the call's own steps keep them from any state whose shapes on `Q` are
those at entry. Nothing is asked of the call's own count moves. -/
theorem Interleaved.sameShape
    (hown : ∀ H₁ H₂, (∀ a, Q a → SameShape H H₁ a) → own H₁ H₂ → ∀ a, Q a → SameShape H₁ H₂ a)
    (henv : ∀ H₁ H₂, env H₁ H₂ → ∀ a, Q a → SameShape H₁ H₂ a) (hrun : Interleaved own env H H') :
    ∀ a, Q a → SameShape H H' a := by
  suffices ∀ {H₁}, Interleaved own env H₁ H' → (∀ a, Q a → SameShape H H₁ a) →
      ∀ a, Q a → SameShape H H' a from this hrun fun _ _ => rfl
  clear hrun
  intro H₁ h
  induction h with
  | done => exact id
  | own hs _ ih => exact fun h₀ => ih fun a ha => (h₀ a ha).trans (hown _ _ h₀ hs a ha)
  | env hs _ ih => exact fun h₀ => ih fun a ha => (h₀ a ha).trans (henv _ _ hs a ha)

/-- A representation whose physical footprint is in `Q` survives such a
run. -/
theorem Interleaved.boxed_on {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {u : Nat}
    (hown : ∀ H₁ H₂, (∀ a, Q a → SameShape H H₁ a) → own H₁ H₂ → ∀ a, Q a → SameShape H₁ H₂ a)
    (henv : ∀ H₁ H₂, env H₁ H₂ → ∀ a, Q a → SameShape H₁ H₂ a) (hrun : Interleaved own env H H')
    (hfp : ∀ a, Footprint H u a → Q a) (hx : LeanRepr.boxed H x u) : LeanRepr.boxed H' x u :=
  LeanRepr.Local.frame (fun a ha => hrun.sameShape hown henv a (hfp a ha)) hx

/-- And its value is read at the end through a safely published reader. -/
theorem Interleaved.valueAt_on {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {u : Nat}
    {rd' : ByteReader}
    (hown : ∀ H₁ H₂, (∀ a, Q a → SameShape H H₁ a) → own H₁ H₂ → ∀ a, Q a → SameShape H₁ H₂ a)
    (henv : ∀ H₁ H₂, env H₁ H₂ → ∀ a, Q a → SameShape H₁ H₂ a) (hrun : Interleaved own env H H')
    (hfp : ∀ a, Footprint H u a → Q a) (hx : LeanRepr.boxed H x u)
    (hpub : SafelyPublished A H' u rd') : ValueAt A rd' u x ∧ LeanRepr.boxed H' x u := by
  have hb := hrun.boxed_on hown henv hfp hx
  exact ⟨⟨H'.footOf u, hpub, LeanRepr.Local.frame (fun _ ha => LeanHeap.footOf_sameShape ha) hb⟩, hb⟩

end Interleaved

/-! ## Other threads' RC steps on the owned footprint -/

/-- Fewer protected objects, more steps that leave them alone. -/
theorem RCEnvStep.mono {Q Q' : Nat → Prop} {L : List InFlight} {H H' : LeanHeap}
    (h : RCEnvStep Q L H H') (hq : ∀ a, Q' a → Q a) : RCEnvStep Q' L H H' := by
  cases h with
  | commitInc hL ho hrc hst hk => exact .commitInc hL ho hrc hst hk
  | commitDec hL ho hrc hst => exact .commitDec hL ho hrc hst
  | noWrite => exact .noWrite
  | away he => exact .away fun a ha => he a (hq a ha)

/-- An other thread's RC step for a larger protected set is one for a
smaller: `EnvRC (Footprint H p)` gives `EnvRC (OwnedFootprint H L p)`. -/
theorem EnvRC.mono {Q Q' : Nat → Prop} {hc : Nat → Nat} {H H' : LeanHeap} (h : EnvRC Q hc H H')
    (hq : ∀ a, Q' a → Q a) : EnvRC Q' hc H H' := by
  obtain ⟨held, L, D, hG, hH, hQ, hs⟩ := h
  exact ⟨held, L, D, hG, hH, fun a o ha ho => hQ a o (hq a ha) ho, hs.mono hq⟩

/-- **A call that writes, among other threads' RC steps, reads a value
it holds through owning edges** (`Interleaved.valueAt_rc` beyond
read-only calls): the other threads' RC steps protect the owned
footprint of `p` on the entry ledger `L` (`Protects` only there); the
call's own steps keep its shapes from any state whose shapes on it are
those at entry, and may move counts as `Rely` does not allow (a
single-threaded one); and `p`'s footprint is clean on `L` (`FootClean`),
since `ValueAt` reads the physical footprint. Then `p` keeps its
representation, and a safely published reader reads its value. With
`p` clean, its physical and owned footprints are one, so nothing `p`
reaches is reached only through a `stale` edge: a call that writes or
frees such an object is the case of a word read apart from the
protected root (`Interleaved.valueAt_owned_field`, `Interleaved.valueAt_on`). -/
theorem Interleaved.valueAt_owned {own : LeanHeap → LeanHeap → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {hc : Nat → Nat} {L : List InFlight} {H H' : LeanHeap} {x : α} {p : Nat}
    {rd' : ByteReader}
    (hown : ∀ H₁ H₂, (∀ a, OwnedFootprint H L p a → SameShape H H₁ a) → own H₁ H₂ →
      ∀ a, OwnedFootprint H L p a → SameShape H₁ H₂ a)
    (hrun : Interleaved own (EnvRC (OwnedFootprint H L p) hc) H H') (hcl : FootClean H L p)
    (hx : LeanRepr.boxed H x p) (hpub : SafelyPublished A H' p rd') :
    ValueAt A rd' p x ∧ LeanRepr.boxed H' x p :=
  hrun.valueAt_on hown (fun _ _ he a ha => (he.rely a ha).1)
    (fun _ ha => Footprint.ownedFootprint hcl ha) hx hpub

/-- The same for a word `u` inside `p`'s owned footprint with a clean
footprint of its own (a field `p` owns, say), with `p`'s owned
footprint protected. -/
theorem Interleaved.valueAt_owned_field {own : LeanHeap → LeanHeap → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {hc : Nat → Nat} {L : List InFlight} {H H' : LeanHeap} {x : α} {p u : Nat}
    {rd' : ByteReader}
    (hown : ∀ H₁ H₂, (∀ a, OwnedFootprint H L p a → SameShape H H₁ a) → own H₁ H₂ →
      ∀ a, OwnedFootprint H L p a → SameShape H₁ H₂ a)
    (hrun : Interleaved own (EnvRC (OwnedFootprint H L p) hc) H H')
    (hu : ¬ IsScalar u → OwnedFootprint H L p u) (hcl : FootClean H L u)
    (hx : LeanRepr.boxed H x u) (hpub : SafelyPublished A H' u rd') :
    ValueAt A rd' u x ∧ LeanRepr.boxed H' x u :=
  hrun.valueAt_on hown (fun _ _ he a ha => (he.rely a ha).1)
    (fun _ ha => (hu ha.nonscalar).trans (Footprint.ownedFootprint hcl ha)) hx hpub

/-! ## From the global forms of a call -/

section Frames

variable {ext : Nat → Nat} {L L₁ : List InFlight} {resv : List (Nat × Nat)} {V V' : AllocView}
  {rd rd' : ByteReader} {H : LeanHeap} {w : Nat}

/-- **The frame of a call's run or an application keeps the owned
footprint of a word the caller keeps**: from a state whose shapes on it
are those at entry, with no more `stale` entries on its edges than the
entry ledger `L`, the frame on the protected objects at the segment's
start (`GlobalFrame ext L₁`, from `CallPost.globalFrame`,
`Apply.globalFrame`) keeps its shapes. This is `Interleaved.sameShape`'s
own-step premise on `OwnedFootprint H L w`. -/
theorem GlobalFrame.sameShape_ownedFootprint (hf : GlobalFrame ext L₁ resv V rd V' rd')
    (hw : ¬ IsScalar w → 0 < ext w)
    (hs : ∀ y x, OwnedFootprint H L w y → L₁.count (.stale y x) ≤ L.count (.stale y x))
    (hsh : ∀ a, OwnedFootprint H L w a → SameShape H V.heap a) :
    ∀ a, OwnedFootprint H L w a → SameShape V.heap V'.heap a := fun a ha =>
  hf.shape a (OwnedFootprint.globalProtected hw
    (fun y x hy => hs y x ((OwnedFootprint.of_shape hsh).mp hy)) ((OwnedFootprint.of_shape hsh).mpr ha))

/-- Across forcing the thunk `t` (the frame of `ThunkForce.globalFrame`,
on `GlobalProtectedOff`): the owned footprint of a word the caller
keeps, when it avoids `t`. -/
theorem HeapFrame.sameShape_ownedFootprintOff {t : Nat}
    (hf : HeapFrame (GlobalProtectedOff t ext L₁ V.heap) resv V rd V' rd')
    (hw : ¬ IsScalar w → 0 < ext w) (ht : ∀ y, OwnedFootprint H L w y → y ≠ t)
    (hs : ∀ y x, OwnedFootprint H L w y → L₁.count (.stale y x) ≤ L.count (.stale y x))
    (hsh : ∀ a, OwnedFootprint H L w a → SameShape H V.heap a) :
    ∀ a, OwnedFootprint H L w a → SameShape V.heap V'.heap a := fun a ha =>
  hf.shape a (OwnedFootprint.globalProtectedOff hw
    (fun y hy => ht y ((OwnedFootprint.of_shape hsh).mp hy))
    (fun y x hy => hs y x ((OwnedFootprint.of_shape hsh).mp hy)) ((OwnedFootprint.of_shape hsh).mpr ha))

end Frames

/-! ## Calls among other threads, with the ledger carried

`Interleaved` runs over heaps, and `EnvRC` picks each step's RC state
afresh, so nothing relates the ledger a later segment of the call is
framed over to the entry ledger. Over run states (`GRun`, whose states
carry the ledger) it is related: a segment of the call's own
transitions (`FrameSeg`) is framed over the ledger of the state it
starts from, and the protected set (the owned footprint of `w` on the
entry ledger) stays inside that segment's protected objects as long as
its shapes are kept and no `stale` entry about an edge from it is
added. The call's own segments add none (`stale_le_of_skips`: a run's
own skips record no `stale` entry), and another thread's modelled step
adds none from an object off the deletion list, of `Q` or retained,
that survives it (`EnvStep.stale_eq`: a deletion adds one only from an
object being deleted, and a slot operation changes them only on a
source neither of `Q` nor retained). -/

/-- **A framed segment** (trusted, docs/TRUST.md): the frame a segment
of the call's own transitions over the global invariant keeps, seen
from a word `w` the caller keeps. It is the frame alone, an
abstraction: it does not tie `ext` to the state's holdings, ask the
global invariant at either end, or witness a call's transition (an
identical state is one, by `HeapFrame.refl`, for any `ext` with
`0 < ext w` when `w` is not a tagged scalar, whatever the state
holds).
`CallPost.globalFrame`, `Apply.globalFrame` and `ThunkForce.globalFrame`
supply the frame of one: they take the operation's transition, the
invariant at its entry with `ext` and its ledger conditions as premises,
and return the frame only. They do not tie a run state's holdings
(`s.g.held`, `s.mine`) to `ext`, nor its ledger at the end to the
operation's (`L ++ K`); a caller relating a `FrameSeg` run to a call's
execution establishes those itself. The frame: a call's run's or an
application's (`GlobalFrame`), with `0 < ext w` (`ext` the references
outside the call at the segment's start), or, across forcing a thunk
`t`, the frame on what is reached neither from `t` nor through it
(`GlobalProtectedOff`), which `w`'s owned footprint is inside (as it is
when it avoids `t`, `OwnedFootprint.globalProtectedOff`), on the ledger
of the state the segment starts from; and the segment adds no `stale`
entry. Its references consumed and produced (`c`, `p`) are not
constrained: this is a frame, not the accounting. -/
inductive FrameSeg (w : Nat) : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop
  | frame {ext : Nat → Nat} {resv : List (Nat × Nat)} {c p : Nat → Nat} {s s' : RunState} :
      (¬ IsScalar w → 0 < ext w) → GlobalFrame ext s.g.L resv s.g.V s.g.rd s'.g.V s'.g.rd →
      (∀ y x, s'.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x)) → FrameSeg w c p s s'
  | force {ext : Nat → Nat} {resv : List (Nat × Nat)} {t : Nat} {c p : Nat → Nat} {s s' : RunState} :
      (∀ a, OwnedFootprint s.g.V.heap s.g.L w a → GlobalProtectedOff t ext s.g.L s.g.V.heap a) →
      HeapFrame (GlobalProtectedOff t ext s.g.L s.g.V.heap) resv s.g.V s.g.rd s'.g.V s'.g.rd →
      (∀ y x, s'.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x)) → FrameSeg w c p s s'

/-- A call's own skips (`UntrackedSkips`) add no `stale` entry. -/
theorem stale_le_of_skips {H : LeanHeap} {L K : List InFlight} (hK : UntrackedSkips H K) (y x : Nat) :
    (L ++ K).count (.stale y x) ≤ L.count (.stale y x) :=
  Nat.le_of_eq (count_stale_append hK y x)

/-- **Another thread's modelled step changes no `stale` entry from an
object of `Q` or one the caller retains, off the deletion list, that
survives it**: its ledger is a `LedgerStepD` whose new `stale` entry is
from an object being deleted, or a slot operation's (`EnvStep.slot`),
whose `stale` entries change only on a source neither of `Q` nor
retained (`EnvStep.ledger`). -/
theorem EnvStep.stale_eq {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Q hf c p s s') (hsh : s.DelShape) {y : Nat} (hyD : y ∉ s.D)
    (hk : Q y ∨ Retained hf s y)
    (hy : (s'.V.heap y).isSome) (x : Nat) : s'.L.count (.stale y x) = s.L.count (.stale y x) := by
  obtain ⟨_, _, hL, _⟩ := h.ledger hsh
  rcases hL with hL | ⟨y', o, o', -, hQ', hR', -, -, -, -, hother⟩
  · exact hL.stale hy hyD x
  · have hne : y ≠ y' := by
      rintro rfl
      rcases hk with hk | hk
      · exact hQ' hk
      · exact hR' hk
    exact hother _ fun z e => hne (by cases e; rfl)

section Seg

variable {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {w : Nat}

/-- **The owned footprint at entry keeps its shapes through a call's
run among other threads**, its own segments framed over the global
invariant (`FrameSeg`): when the other threads' steps keep its shapes
(a `Rely` step on it, say) and add no `stale` entry about an edge from
it, from any state whose shapes on it are those at entry and whose
`stale` entries on its edges are no more than at entry. Then neither
are they at the end. -/
theorem GRun.sameShape_owned {s₀ s' : RunState} {c p : Nat → Nat}
    (henv : ∀ c p s s', (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s.g.V.heap a) →
      (∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x)) →
      env c p s s' →
      (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s.g.V.heap s'.g.V.heap a) ∧
      ∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s'.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x))
    (h : GRun (FrameSeg w) env c p s₀ s') :
    (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s'.g.V.heap a) ∧
      ∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s'.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x) := by
  suffices ∀ {c p s}, GRun (FrameSeg w) env c p s s' →
      (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s.g.V.heap a) →
      (∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x)) →
      (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s'.g.V.heap a) ∧
      ∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s'.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x) from
    this h (fun _ _ => rfl) fun _ _ _ => Nat.le_refl _
  clear h
  intro c p s h
  induction h with
  | done => exact fun h₁ h₂ => ⟨h₁, h₂⟩
  | @own c p c' p' s s₁ s₂ hs _ ih =>
    intro hsh hst
    have hcur : ∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → OwnedFootprint s.g.V.heap s.g.L w a :=
      fun a ha => OwnedReach.mono (fun y x hy => hst y x ((OwnedFootprint.of_shape hsh).mp hy))
        (fun _ h => h) (fun _ h => h) ((OwnedFootprint.of_shape hsh).mpr ha)
    have hseg : ∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s.g.V.heap s₁.g.V.heap a := by
      cases hs with
      | frame hw hf _ =>
        exact fun a ha => hf.shape a
          (OwnedFootprint.globalProtected hw (fun _ _ _ => Nat.le_refl _) (hcur a ha))
      | force hin hf _ => exact fun a ha => hf.shape a (hin a (hcur a ha))
    have hL : ∀ y x, s₁.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x) := by
      cases hs with
      | frame _ _ h => exact h
      | force _ _ h => exact h
    exact ih (fun a ha => (hsh a ha).trans (hseg a ha))
      fun y x hy => Nat.le_trans (hL y x) (hst y x hy)
  | @env c p c' p' s s₁ s₂ hs _ ih =>
    intro hsh hst
    obtain ⟨h₁, h₂⟩ := henv c p s s₁ hsh hst hs
    exact ih (fun a ha => (hsh a ha).trans (h₁ a ha)) fun y x hy => Nat.le_trans (h₂ y x hy) (hst y x hy)

/-- **A call that writes, among other threads, over the global
invariant reads a value it keeps**: `GRun.sameShape_owned`'s run, a word
`u` whose physical footprint at entry is inside the entry owned
footprint of `w` (a clean field `w` owns, say, though `w` has `stale`
edges elsewhere), read at the end through a safely published reader. -/
theorem GRun.valueAt_on {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {s₀ s' : RunState}
    {c p : Nat → Nat} {u : Nat} {rd : ByteReader}
    (henv : ∀ c p s s', (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s.g.V.heap a) →
      (∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x)) →
      env c p s s' →
      (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s.g.V.heap s'.g.V.heap a) ∧
      ∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s'.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x))
    (h : GRun (FrameSeg w) env c p s₀ s')
    (hfp : ∀ a, Footprint s₀.g.V.heap u a → OwnedFootprint s₀.g.V.heap s₀.g.L w a)
    (hx : LeanRepr.boxed s₀.g.V.heap x u) (hpub : SafelyPublished A s'.g.V.heap u rd) :
    ValueAt A rd u x ∧ LeanRepr.boxed s'.g.V.heap x u := by
  have hb : LeanRepr.boxed s'.g.V.heap x u := LeanRepr.Local.frame
    (fun a ha => (h.sameShape_owned henv).1 a (hfp a ha)) hx
  exact ⟨⟨_, hpub, LeanRepr.Local.frame (fun _ ha => LeanHeap.footOf_sameShape ha) hb⟩, hb⟩

/-- `GRun.valueAt_on` for the word `w` itself, with a clean footprint. -/
theorem GRun.valueAt_owned {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {s₀ s' : RunState}
    {c p : Nat → Nat} {rd : ByteReader}
    (henv : ∀ c p s s', (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s.g.V.heap a) →
      (∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x)) →
      env c p s s' →
      (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s.g.V.heap s'.g.V.heap a) ∧
      ∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y → s'.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x))
    (h : GRun (FrameSeg w) env c p s₀ s') (hcl : FootClean s₀.g.V.heap s₀.g.L w)
    (hx : LeanRepr.boxed s₀.g.V.heap x w) (hpub : SafelyPublished A s'.g.V.heap w rd) :
    ValueAt A rd w x ∧ LeanRepr.boxed s'.g.V.heap x w :=
  h.valueAt_on henv (fun _ ha => Footprint.ownedFootprint hcl ha) hx hpub

end Seg

/-! ## Under the discipline the two footprints are one -/

section Discipline

variable {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}

/-- **A visible object's footprint is clean** under the discipline:
what it reaches is visible (`Discipline.footprint_visible`), so no
`stale` source (`Discipline.noStale`). -/
theorem Discipline.footClean (hd : Discipline Q hf s) {w : Nat} (hw : Visible hf s w) :
    FootClean s.g.V.heap s.g.L w :=
  FootClean.of_noStale fun _ hy x => hd.noStale (hd.footprint_visible hw hy) x

theorem Discipline.ownedFootprint_iff (hd : Discipline Q hf s) {w a : Nat} (hw : Visible hf s w) :
    OwnedFootprint s.g.V.heap s.g.L w a ↔ Footprint s.g.V.heap w a :=
  (hd.footClean hw).ownedFootprint_iff

end Discipline

end LeanObjectModel
