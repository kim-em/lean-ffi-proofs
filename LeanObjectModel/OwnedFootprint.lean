/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalFrame
public import LeanObjectModel.RelyPublish
public import LeanObjectModel.OwnApply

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
- **Under the discipline** (`Discipline.footClean`): a `Visible` object
  is no `stale` source, nor is anything it reaches, so its footprint is
  clean, and the owned and physical footprints are one
  (`Discipline.ownedFootprint_iff`); `GRun`'s lemmas over
  `OwnStep`/`OtherStep` (`RelyPublish.lean`) need no owned form.

- **Derived, for runs of the call's own steps** (`GRun.ownedKept`,
  `GRun.sameShape_owned_run`, `GRun.stale_owned`,
  `GRun.sameShape_globalFrame`, `GRun.valueAt_owned_run`,
  `GRun.valueAt_field_run`, `GRun.interleaved`, `ApplyAux.valueAt_kept`):
  when the call's own steps are `OwnStep`s (a primitive, an allocator
  step, and so the closure and big-number contracts and a whole
  `lean_apply_n`, `ApplyAux.nestRun`, whose code's run is the lift
  `ILiftsAt.codeRunsAt` gives for a sequential execution of the code, the
  callee's own steps alone as `ILifts.trace` builds it, no other
  threads' step inside it; a return only an execution among other threads has, `PostI`'s
  and not `Post`'s, is not an `ApplyAux` outcome),
  interleaved with `OtherStep`s, from a
  state of the discipline, for a word the caller holds whose footprint
  it protects: the other threads' side (`henv`), the later ledger's
  bound (`hs`) at every state reached, and, given the layout at entry
  (`s₀.Laid`: the discipline constrains ownership, not the bytes), the
  publication of the run's own bytes at the end are derived, not
  assumed.

Forcing a single-threaded thunk is such a run too (`ThunkForce.ownRun`,
`OwnForce.lean`: its writes to the thunk are `OwnStepM.update`s), so
every operation's run among other threads is covered by these forms,
apart from the multi-threaded forcing (the next item, STATUS.md).

The heap-level forms (`Interleaved`) do not carry the ledger: `EnvRC`
picks each step's RC state afresh, so a later segment's ledger is not
related to the entry one there, and the `EnvRC` bridges take the `stale`
bound as a premise (`hs`); a run over run states projects onto an
`Interleaved` run of `Rely` steps (`GRun.interleaved_rely`), which needs
none.

**A model boundary: a parent with a `stale` edge.** A word the call
sees that is a `stale` source (a `stale` entry from it on the ledger)
is outside the discipline, by design: the discipline has no `stale`
source the call or its caller may see off the deletion list
(`Discipline.staleSource`). This is a test on the source, not on the
footprint's cleanness: a parent with two slots to one child, one of
them `stale`, has a clean footprint (`FootClean`, the other slot
owning) and is still excluded.
The runtime writes a `stale` edge only in the middle of an operation on
its source, by the thread deleting it or by the one thread holding it
(between a slot's drop and its store, or in a reset cell until it is
reused), so the caller of a call does not read through such a source
while the call runs: a caller holding one is in the discipline only
while the source stays invisible: that reference outside the frame it
lends the call (`hf`), and no reference of the call's or the caller's
reaching it through owning edges. The
run-state forms, which all start from the discipline, so say nothing
of it. A clean field of such a parent is read at the heap level only
(`Interleaved.valueAt_owned_field`, with the other threads' side and
the ledger bound as premises), which the tests keep as the boundary's
example. Not here either: the operations' own premises at each
boundary (`CallReads`, the operations' ledger conditions).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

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

/-! ## Another thread's step and the `stale` entries -/

/-- **Another thread's modelled step changes no `stale` entry from an
object of `Q` or one the caller retains, off the deletion list, that
survives it**: its ledger is a `LedgerStepD` whose new `stale` entry is
from an object being deleted, or a slot operation's (`EnvStepP.slot`),
whose `stale` entries change only on a source neither of `Q` nor
retained (`EnvStep.ledger`). -/
theorem EnvStepP.stale_eq {P : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepP A Ψ Q P hf c p s s') (hsh : s.DelShape) {y : Nat} (hyD : y ∉ s.D)
    (hk : Q y ∨ Retained hf s y)
    (hy : (s'.V.heap y).isSome) (x : Nat) : s'.L.count (.stale y x) = s.L.count (.stale y x) := by
  obtain ⟨_, _, hL, _⟩ := h.ledger hsh
  rcases hL with hL | ⟨y', o, o', -, hQ', hR', -, -, -, -, hother⟩ | ⟨-, hpl, -⟩
  · exact hL.stale hy hyD x
  · have hne : y ≠ y' := by
      rintro rfl
      rcases hk with hk | hk
      · exact hQ' hk
      · exact hR' hk
    exact hother _ fun z e => hne (by cases e; rfl)
  · exact hpl.count_eq (InFlight.untouched_stale y x)

/-- `EnvStep.stale_eq` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.stale_eq {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) {y : Nat} (hyD : y ∉ s.D)
    (hk : Q y ∨ Retained hf s y)
    (hy : (s'.V.heap y).isSome) (x : Nat) : s'.L.count (.stale y x) = s.L.count (.stale y x) :=
  EnvStepP.stale_eq (P := fun _ => False) h hsh hyD hk hy x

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

/-! ## Runs of the call's own steps: the premises derived

A run of the call's own steps (`OwnStep`) among the other threads'
(`OtherStep`), from a state of the discipline, keeps the discipline at
every state it reaches (`GRun.call`, `GRun.callMut`), so each of the other threads'
steps starts from a state of the discipline, which is what their frame
lemmas need (`OtherStep.frame`, `OtherStep.discipline`), and each own
step is a contract's run as much as a primitive: an application
(`ApplyAux.nestRun`, whose code's run, the one `ILiftsAt.codeRunsAt`
gives for a sequential execution of the code, is the callee's own steps
alone as `ILifts.trace` builds it, no other threads' step inside it), the closure and big-number contracts (`OwnRuns.lean`), composed
(`GRun.append`). There the premises a read among other threads needs
are derived, for a word `w` the caller holds whose footprint the call's own
steps protect (`Q₀`; the other threads' steps protect `Q`, which
contains it):
- the other threads' side (`henv`): the shapes of `w`'s entry owned
  footprint are kept to the end, and no `stale` entry from it is there
  (`GRun.ownedKept`): the run is a `Rely` step on `Q₀` (not on the rest
  of `Q`, which the call may update in place), and what `w`
  reaches is visible at every state of the discipline, so no `stale`
  source (`Discipline.noStale`);
- the bound on a later ledger (`hs`), at every state the run reaches
  (`GRun.stale_owned`), which is what the frame bridges ask
  (`GRun.sameShape_globalFrame`: a frame from a state the run reaches,
  over that state's ledger, whose references outside the call count `w`,
  keeps the entry owned footprint's shapes);
- given the layout at entry (`s₀.Laid`), the publication at the end:
  the run's own bytes encode what
  `w` reaches, and a field of it (`GRun.valueAt_owned_run`,
  `GRun.valueAt_field_run`, through `GRun.laid`), and for an application,
  its output bytes (`ApplyAux.valueAt_kept`);
- the layout at the end (`GRun.laidMut`, through `Discipline.mono`);
- at the heap level, the run projects onto an `Interleaved` run whose
  own and other steps are those of states of the discipline
  (`GRun.interleaved`), each a `Rely` step on `Q₀`, so
  `Interleaved.sameShape`'s premises are derived, with no ledger.

Under the discipline the owned footprint of a visible word is its
physical footprint (`Discipline.ownedFootprint_iff`): a word with a
`stale` edge, the model's boundary (above), is outside it. The runs are
`GRun.callMut`'s: the call's own steps protect `Q₀`, the other threads'
steps and the discipline `Q`, the rest of `Q` objects the caller lends
the call to update in place (`OwnStepM.update`), so an own step that
changes a single-threaded object the caller holds is covered; `Q₀ = Q`
is `GRun.call`'s case. Forcing a single-threaded thunk is such a run
(`ThunkForce.ownRun`, the thunk lent to its in-place writes). -/

section Derived

variable {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s₀ s' : RunState} {w : Nat}

/-- **What a run keeps of a word the caller holds**: from a state of the
discipline, for `w` held by the caller (unless a tagged scalar) with its
footprint protected by the call's own steps (`Q₀`; the other threads'
steps and the discipline protect `Q`, its rest objects the caller lends
the call to update in place, `GRun.callMut`), the shapes of its owned
footprint at entry are kept to the end, no `stale` entry from it is on
the ledger at the end (nor at entry), its footprint is clean at both
ends, and its owned footprint at the end is the one at entry, with no
premise on the other threads' side. A run of `GRun.call` is the case `Q₀ = Q`. -/
theorem GRun.ownedKept (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hw : ¬ IsScalar w → 0 < hf w) (hQ : ∀ a, Footprint s₀.g.V.heap w a → Q₀ a) :
    (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s'.g.V.heap a) ∧
      (∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y →
        s'.g.L.count (.stale y x) = 0 ∧ s₀.g.L.count (.stale y x) = 0) ∧
      FootClean s₀.g.V.heap s₀.g.L w ∧ FootClean s'.g.V.heap s'.g.L w ∧
      ∀ a, OwnedFootprint s'.g.V.heap s'.g.L w a ↔ OwnedFootprint s₀.g.V.heap s₀.g.L w a := by
  obtain ⟨hd', -, -, -, hr, -⟩ := h.callMut hd hQ₀ hM
  have hsh : ∀ a, Footprint s₀.g.V.heap w a → SameShape s₀.g.V.heap s'.g.V.heap a :=
    fun a ha => (hr a (hQ a ha)).1
  have hfw : ∀ a, Footprint s'.g.V.heap w a ↔ Footprint s₀.g.V.heap w a :=
    fun a => ⟨Footprint.back_of_shapes hsh, Footprint.sameShape_mono hsh⟩
  have hv : ∀ {s : RunState}, Discipline Q hf s → ¬ IsScalar w → Visible hf s w :=
    fun _ hns => .of_held (hw hns)
  have hc₀ : FootClean s₀.g.V.heap s₀.g.L w := fun y o x hy ho hx =>
    hd.footClean (hv hd hy.nonscalar) y o x hy ho hx
  have hc' : FootClean s'.g.V.heap s'.g.L w := fun y o x hy ho hx =>
    hd'.footClean (hv hd' hy.nonscalar) y o x hy ho hx
  refine ⟨fun a ha => hsh a ha.footprint, fun y x hy => ?_, hc₀, hc', fun a => ?_⟩
  · have hy₀ := hy.footprint
    have hy' := (hfw y).mpr hy₀
    exact ⟨hd'.noStale (hd'.footprint_visible (hv hd' hy'.nonscalar) hy') x,
      hd.noStale (hd.footprint_visible (hv hd hy₀.nonscalar) hy₀) x⟩
  · rw [hc'.ownedFootprint_iff, hc₀.ownedFootprint_iff]; exact hfw a

/-- **The owned footprint at entry keeps its shapes through a run of the
call's own steps among the other threads'**, with no premise on the other threads
(`henv`): the discipline at entry, `w` held by the caller with its
footprint protected by the call's own steps. -/
theorem GRun.sameShape_owned_run (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hw : ¬ IsScalar w → 0 < hf w) (hQ : ∀ a, Footprint s₀.g.V.heap w a → Q₀ a) :
    (∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₀.g.V.heap s'.g.V.heap a) ∧
      ∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y →
        s'.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x) := by
  obtain ⟨h1, h2, -⟩ := h.ownedKept hd hQ₀ hM hw hQ
  exact ⟨h1, fun y x hy => by rw [(h2 y x hy).1]; exact Nat.zero_le _⟩

/-- **The later ledger's bound (`hs`), derived**: at a state the run
reaches, the `stale` entries on the edges of the entry owned footprint
are no more than at entry (none at either). -/
theorem GRun.stale_owned (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hw : ¬ IsScalar w → 0 < hf w) (hQ : ∀ a, Footprint s₀.g.V.heap w a → Q₀ a) :
    ∀ y x, OwnedFootprint s₀.g.V.heap s₀.g.L w y →
      s'.g.L.count (.stale y x) ≤ s₀.g.L.count (.stale y x) :=
  (h.sameShape_owned_run hd hQ₀ hM hw hQ).2

/-- **A frame from a state a run reaches keeps the entry owned
footprint**: `GlobalFrame.sameShape_ownedFootprint` at the state `s₁` a
run of the call's own steps among the other threads' reaches from `s₀`,
the frame over `s₁`'s own ledger, with both its premises on the
segment's state (the shapes at `s₁` those at entry, `hsh`; the `stale`
bound, `hs`) derived from the run. The frame's own references outside
the call (`ext`) must still count `w` (`hext`): the run's `hf` says
nothing of an unrelated frame's, and a frame with `ext` zero protects
nothing. -/
theorem GRun.sameShape_globalFrame {ext : Nat → Nat} {resv : List (Nat × Nat)} {V' : AllocView}
    {rd' : ByteReader} {s₁ : RunState} (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s₁)
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hw : ¬ IsScalar w → 0 < hf w) (hQ : ∀ a, Footprint s₀.g.V.heap w a → Q₀ a)
    (hext : ¬ IsScalar w → 0 < ext w)
    (hf' : GlobalFrame ext s₁.g.L resv s₁.g.V s₁.g.rd V' rd') :
    ∀ a, OwnedFootprint s₀.g.V.heap s₀.g.L w a → SameShape s₁.g.V.heap V'.heap a := by
  obtain ⟨hsh, hs⟩ := h.sameShape_owned_run hd hQ₀ hM hw hQ
  exact hf'.sameShape_ownedFootprint hext hs hsh

/-- **A value whose footprint the call's own steps protect, read at the
end through the run's own bytes**, for a word `u` visible at the end
(`GRun.valueAt_run` for a run of `GRun.callMut`), the layout at entry
asked. -/
theorem GRun.valueAt_runMut {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {u : Nat}
    (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hV : s₀.Laid A hf) (hu : ¬ IsScalar u → Visible hf s' u)
    (hQ : ∀ a, Footprint s₀.g.V.heap u a → Q₀ a) (hx : LeanRepr.boxed s₀.g.V.heap x u) :
    ValueAt A s'.g.rd u x ∧ LeanRepr.boxed s'.g.V.heap x u := by
  obtain ⟨hd', -, -, -, hr, -⟩ := h.callMut hd hQ₀ hM
  have hb := LeanRepr.boxed_rely (hr.mono hQ) hx
  have hpub : SafelyPublished A s'.g.V.heap u s'.g.rd :=
    .of_encodes (hd'.footEncodes_visible (h.laidMut hd hQ₀ hM hV) hu)
  exact ⟨⟨s'.g.V.heap.footOf u, hpub,
    LeanRepr.Local.frame (fun _ ha => LeanHeap.footOf_sameShape ha) hb⟩, hb⟩

/-- **A value the caller holds, read at the end through the run's own
bytes**, with neither the other threads' side nor the reader's
publication a premise (the layout at entry asked instead),
and the owned footprint kept. -/
theorem GRun.valueAt_owned_run {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α}
    (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s') (hd : Discipline Q hf s₀)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hV : s₀.Laid A hf) (hw : ¬ IsScalar w → 0 < hf w)
    (hQ : ∀ a, Footprint s₀.g.V.heap w a → Q₀ a) (hx : LeanRepr.boxed s₀.g.V.heap x w) :
    ValueAt A s'.g.rd w x ∧ LeanRepr.boxed s'.g.V.heap x w ∧
      ∀ a, OwnedFootprint s'.g.V.heap s'.g.L w a ↔ OwnedFootprint s₀.g.V.heap s₀.g.L w a := by
  obtain ⟨h1, h2⟩ := h.valueAt_runMut hd hQ₀ hM hV (fun hs => .of_held (hw hs)) hQ hx
  exact ⟨h1, h2, (h.ownedKept hd hQ₀ hM hw hQ).2.2.2.2⟩

/-- **A field of a value the caller holds, read at the end through the
run's own bytes**: a word `u` whose
footprint at entry is inside the owned footprint of `w` (a field `w`
owns), with no premise on the other threads nor on the reader: `u` is
visible at the end, reached from `w` along the kept shapes. -/
theorem GRun.valueAt_field_run {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {u : Nat}
    (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s') (hd : Discipline Q hf s₀)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hV : s₀.Laid A hf) (hw : ¬ IsScalar w → 0 < hf w)
    (hQ : ∀ a, Footprint s₀.g.V.heap w a → Q₀ a)
    (hfp : ∀ a, Footprint s₀.g.V.heap u a → OwnedFootprint s₀.g.V.heap s₀.g.L w a)
    (hx : LeanRepr.boxed s₀.g.V.heap x u) :
    ValueAt A s'.g.rd u x ∧ LeanRepr.boxed s'.g.V.heap x u := by
  obtain ⟨hd', -, -, -, hr, -⟩ := h.callMut hd hQ₀ hM
  have hsh : ∀ a, Footprint s₀.g.V.heap w a → SameShape s₀.g.V.heap s'.g.V.heap a :=
    fun a ha => (hr a (hQ a ha)).1
  have hvis : ¬ IsScalar u → Visible hf s' u := fun hns => by
    have hu : Footprint s'.g.V.heap w u :=
      Footprint.sameShape_mono hsh (hfp u (Reachable.root ⟨rfl, hns⟩)).footprint
    exact hd'.footprint_visible (.of_held (hw hu.nonscalar)) hu
  exact h.valueAt_runMut hd hQ₀ hM hV hvis (fun a ha => hQ a (hfp a ha).footprint) hx

/-- **The heap-level form of a run**: a run of the call's own steps
among the other threads', from a state of the discipline, projects onto
an `Interleaved` run of its heaps whose own and other steps are those of
states of the discipline; each is a `Rely` step on `Q₀`
(`GRun.interleaved_rely`), which gives `Interleaved.sameShape`'s premises
with no ledger: at the heap level `EnvRC` picks each step's RC state
afresh, the projection keeps the run's. -/
theorem GRun.interleaved (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    Interleaved
      (fun H₁ H₂ => ∃ c p t t', Discipline Q hf t ∧ OwnStepM A Ψ Q₀ Q hf c p t t' ∧
        t.g.V.heap = H₁ ∧ t'.g.V.heap = H₂)
      (fun H₁ H₂ => ∃ c p t t', Discipline Q hf t ∧ OtherStep A Ψ Q hf c p t t' ∧
        t.g.V.heap = H₁ ∧ t'.g.V.heap = H₂)
      s₀.g.V.heap s'.g.V.heap := by
  induction h with
  | done => exact .done _
  | own hs _ ih =>
    exact .own ⟨_, _, _, _, hd, hs, rfl, rfl⟩ (ih (hs.discipline_mut hQ₀ hM hd).2.1)
  | env hs _ ih => exact .env ⟨_, _, _, _, hd, hs, rfl, rfl⟩ (ih (hs.discipline hd).2.1)

/-- Each step of the projected run is a `Rely` step on `Q₀`. -/
theorem GRun.interleaved_rely (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    Interleaved (Rely Q₀ hf) (Rely Q₀ hf) s₀.g.V.heap s'.g.V.heap :=
  (h.interleaved hd hQ₀ hM).mono
    (fun _ _ ⟨_, _, _, _, ht, hs, e₁, e₂⟩ => e₁ ▸ e₂ ▸ (hs.discipline_mut hQ₀ hM ht).1)
    (fun _ _ ⟨_, _, _, _, ht, hs, e₁, e₂⟩ => e₁ ▸ e₂ ▸ ((hs.discipline ht).1.mono hQ₀))

/-- **`Interleaved.valueAt_on` with its step premises derived**: a value
whose footprint at entry the call's own steps protect, read through a
safely published reader at the end of the projected run. -/
theorem GRun.valueAt_interleaved {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {u : Nat}
    {rd : ByteReader} (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hfp : ∀ a, Footprint s₀.g.V.heap u a → Q₀ a)
    (hx : LeanRepr.boxed s₀.g.V.heap x u) (hpub : SafelyPublished A s'.g.V.heap u rd) :
    ValueAt A rd u x ∧ LeanRepr.boxed s'.g.V.heap x u :=
  (h.interleaved_rely hd hQ₀ hM).valueAt_on (fun _ _ _ hr a ha => (hr a ha).1)
    (fun _ _ hr a ha => (hr a ha).1) hfp hx hpub

/-- **An application among other threads keeps a value the caller
holds** (`lean_apply_n`, any number of rounds, `ApplyAux.nestRun`): the
run `ApplyAux.nestRun` gives, whose code's runs are the lifts
`ILiftsAt.codeRunsAt` gives for the codes' sequential executions (the
`ApplyAux` outcomes; a return only an execution among other threads
has, `PostI`'s and not `Post`'s, is not covered), the callee's own
steps alone as `ILifts.trace` builds it, no other threads' step inside
the code's execution (an
application traced from the interleaving
the scheduler picks, its phases after the code from the code's own end,
is not this: see STATUS.md); from a laid-out state of the discipline
with well-formed tokens in which the call holds `f` and the arguments, a
word `w` the caller holds whose footprint it protects keeps its shapes
and its representation, and its value is read through the application's
own output bytes `rd'`, with no publication premise. -/
theorem ApplyAux.valueAt_kept {S : CodeSpecs} {E : RuntimeEnv A} {P : Nat → RunState → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {x : α} {fuel : Nat} {σ : RunState} {f : Nat} {args : List Nat} {r : Nat}
    {V' : AllocView} {rd' : ByteReader}
    (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hdom : ApplyDom A [] Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hargs : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    (hw : ¬ IsScalar w → 0 < hf w) (hQ : ∀ a, Footprint σ.g.V.heap w a → Q₀ a)
    (hx : LeanRepr.boxed σ.g.V.heap x w) :
    ValueAt A rd' w x ∧ LeanRepr.boxed V'.heap x w ∧
      ∀ a, OwnedFootprint σ.g.V.heap σ.g.L w a → SameShape σ.g.V.heap V'.heap a := by
  obtain ⟨c, p, u, hrun, huV, hurd, -, -⟩ :=
    ApplyAux.nestRun (Ψ := []) hQ₀ hM fuel σ h hdom hd hl ht hidle hargs
  replace hrun := hrun.of_above
  obtain ⟨h1, h2, -⟩ := hrun.valueAt_owned_run (Ψ := []) hd hQ₀ hM hl hw hQ hx
  have h3 := (hrun.ownedKept (Ψ := []) hd hQ₀ hM hw hQ).1
  subst huV hurd
  exact ⟨h1, h2, h3⟩

end Derived

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `Discipline.footClean` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.footClean : type_of% @Discipline.footClean := @Discipline.footClean

/-- `Discipline.ownedFootprint_iff` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.ownedFootprint_iff : type_of% @Discipline.ownedFootprint_iff := @Discipline.ownedFootprint_iff

end LeanObjectModel
