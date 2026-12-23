/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyGlobal
public import LeanObjectModel.RelyAccess
public import LeanObjectModel.BigTemp

/-!
# The caller's part over the global invariant (milestone 5)

The global form of the call summary's frame (`StepFrame`,
`CallSummary.lean`): what a caller keeps through a call over the global
invariant (`CallGlobal`), through an application and through the
forcing of a thunk (`ApplyGlobal.lean`), with no `RCSoundMT`.

- **The protected objects** (`GlobalProtected ext L H`): what the
  references outside the call (`ext`) reach through owning edges
  (`OwnedReach`), on the ledger `L` at the call's entry. Physical reach
  is not kept: a `stale` edge's ownership is elsewhere, and its target
  may be an object the call holds exclusively at count 1, which it may
  write in place or free (a `stale` edge from another thread's object
  into it, say). The run's own skips record no `stale` entry
  (`UntrackedSkips`), so the protected set is the same on `L` and on
  `L` followed by them (`count_stale_append`).
- **The frame** (`HeapFrame P resv V rd V' rd'`, on a set `P` of
  objects), between views and bytes so that it states a call's steps
  and the arms of an application alike: every object of `P` keeps its
  shape and its allocator blocks, none starts being tracked, and the
  bytes kept with them (`FrameByte`: the reserved blocks `resv`, and
  each one's but its `m_rc`) are unchanged. The caller's part
  (`GlobalFrame ext L resv V rd V' rd'`) is the frame on the protected
  objects at `V`. It composes (`GlobalFrame.trans`) and weakens to fewer
  references outside (`GlobalFrame.mono`).
- **Every operation of a call keeps it** under its ledger condition
  (`CallStep.globalFrame`): a protected object is never one the call
  holds at count 1 with only `stale` entries about it
  (`CallGlobal.not_protected`, from `GlobalInv.exclusive`), so a write
  in place or a free that changes anything but its count leaves the
  frame alone; and a drop under `DropLedgerOK` exhausts no protected
  object (`GlobalCount.protected_not_exhausts`: an outside reference or
  an owning edge from an object the drop cannot exhaust keeps its count
  above what the deletion removes), so its survivors change only in
  `m_rc`. The bytes come from the layout off the exceptions
  (`CallState.ReadsLaid`'s `LaidOff`), not from a whole-view `WF`. So
  does every state of a legal run (`LegalRun.globalFrame`) and a
  return (`CallPost.globalFrame`).
- **Application** (`ApplyAux.globalFrame`, `Apply.globalFrame`) keeps it
  on every return (an abort is not covered) through every arm: a release, `fix_args`'s fresh closure, the drops of
  a tagged scalar's arguments, the code's runs (with the tokens the
  application keeps over them among the references outside,
  `CodeCall.globalFrame`), and an over-application's retirement and free
  of an exclusive closure or increments and drop of a shared one.
  **Forcing** a thunk `t` (`ThunkForce.globalFrame`,
  `ThunkGetAny.globalFrame`, `ThunkGetOwn.globalFrame`) keeps the frame
  on what the references outside reach neither from `t` nor through it
  (`GlobalProtectedOff`): the thunk's slots are written and its closure
  handed to the application, which may free what only the closure
  reaches. A forced thunk's get keeps the whole frame
  (`ThunkGetAny.of_forced`, `ThunkGetOwn.heapFrame_forced`). The forms
  from the invariant at entry, as `ThunkForce.globalInv` and
  `ThunkGetOwn.globalInv` state theirs: `ThunkForce.globalFrame_inv`,
  `ThunkGetOwn.globalFrame_inv`.
- **Representations kept** (`CallPost.keeps_repr_global`,
  `Apply.keeps_repr_global`, `ThunkForce.keeps_repr_global`,
  `ThunkGetOwn.keeps_repr_global`): a local representation whose
  footprint is in the frame's objects survives
  (`HeapFrame.keeps_repr`); `Footprint.globalProtected` and
  `Footprint.globalProtectedOff` give that for a word the caller keeps
  (a reference outside the call, `0 < ext w`) when no entry of `L`
  discounts an edge of an object physically reachable from it (then its
  physical reach is owning reach) and, for forcing, the footprint avoids
  the thunk.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The frame -/

/-- **The objects the caller keeps** over the global invariant: what
the references outside the call (`ext`) reach through owning edges
(`OwnedReach`), on the ledger `L` at the call's entry. -/
def GlobalProtected (ext : Nat → Nat) (L : List InFlight) (H : LeanHeap) : Nat → Prop :=
  OwnedReach H L (fun _ => True) (0 < ext ·)

/-- The bytes kept with the objects of `P`: those of the reserved blocks
`resv`, and those of each object of `P` but its count (`m_rc`, the first
four bytes). -/
def FrameByte (P : Nat → Prop) (resv : List (Nat × Nat)) (V : AllocView) (x : Nat) : Prop :=
  (∃ b ∈ resv, b.1 ≤ x ∧ x < b.1 + b.2) ∨
    ∃ c o, P c ∧ V.heap c = some o ∧ c + 4 ≤ x ∧ x < c + o.extent

/-- **The objects of `P` are unchanged** from `V`, `rd` to `V'`, `rd'`:
each keeps its shape and its allocator blocks, and none starts being
tracked, and the bytes kept with them (`FrameByte`) their values. -/
structure HeapFrame (P : Nat → Prop) (resv : List (Nat × Nat)) (V : AllocView) (rd : ByteReader)
    (V' : AllocView) (rd' : ByteReader) : Prop where
  shape : ∀ c, P c → SameShape V.heap V'.heap c
  bytes : ∀ x, FrameByte P resv V x → rd' x = rd x
  blocks : ∀ c n, P c → (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks
  tracked : ∀ c o', P c → V'.heap c = some o' →
    (rcKind o'.1.rc).logical.isSome → ∃ o, V.heap c = some o ∧ (rcKind o.1.rc).logical.isSome

/-- **The caller's part is unchanged** from `V`, `rd` to `V'`, `rd'`: the
frame on the objects the caller keeps at `V` (`GlobalProtected`). -/
abbrev GlobalFrame (ext : Nat → Nat) (L : List InFlight) (resv : List (Nat × Nat))
    (V : AllocView) (rd : ByteReader) (V' : AllocView) (rd' : ByteReader) : Prop :=
  HeapFrame (GlobalProtected ext L V.heap) resv V rd V' rd'

/-- **Owning-edge reach (`OwnedReach`) that does not leave `X`**: an
object of `X` is reached, but no edge out of it is followed. -/
inductive OwnedReachOff (H : LeanHeap) (L : List InFlight) (P X roots : Nat → Prop) : Nat → Prop
  | root {a : Nat} : roots a → OwnedReachOff H L P X roots a
  | edge {y x : Nat} {o : Obj} : OwnedReachOff H L P X roots y → ¬ X y → H y = some o →
      L.count (.stale y x) < o.2.refs.count x → P x → OwnedReachOff H L P X roots x

/-- **The objects the caller keeps reached without passing an object of
`X`** (`GlobalProtected` with the cut `X`). -/
def GlobalProtectedCut (X : Nat → Prop) (ext : Nat → Nat) (L : List InFlight) (H : LeanHeap) :
    Nat → Prop :=
  OwnedReachOff H L (fun _ => True) X (0 < ext ·)

/-- **The objects the caller keeps across forcing `t`, reached without
passing an object of `X`** (`GlobalProtectedOff` with the cut `X`). -/
def GlobalProtectedOffCut (X : Nat → Prop) (t : Nat) (ext : Nat → Nat) (L : List InFlight)
    (H : LeanHeap) : Nat → Prop :=
  OwnedReachOff H L (· ≠ t) X (fun q => 0 < ext q ∧ q ≠ t)

/-- **The refs of `H`**: the objects whose body is a ref's (ST or MT, any
count). The cut set of the application frames with ref exchanges,
which do not see their codes' events. -/
def IsRefAt (H : LeanHeap) (c : Nat) : Prop :=
  ∃ (hd : ObjHdr) (size v : Nat), H c = some (hd, .sealed .ref size [v])

/-- The bytes kept with the objects of `P` across a change that may
exchange the refs of `X`: those of the reserved blocks `resv`; of each
object of `P` off `X` but its count; and of each object of `P` in `X`
only the four bytes after its count, not its slot. -/
def FrameByteCut (X P : Nat → Prop) (resv : List (Nat × Nat)) (V : AllocView) (x : Nat) : Prop :=
  (∃ b ∈ resv, b.1 ≤ x ∧ x < b.1 + b.2) ∨
    ∃ c o, P c ∧ V.heap c = some o ∧
      ((¬ X c ∧ c + 4 ≤ x ∧ x < c + o.extent) ∨ (X c ∧ c + 4 ≤ x ∧ x < c + 8))

/-- **The objects of `P` are unchanged but the slots of the refs of `X`**
from `V`, `rd` to `V'`, `rd'` (`HeapFrame` with the cut `X`): each off
`X` keeps its shape, each in `X` its ref shape (`RefShape`), all their
allocator blocks, none starts being tracked, and the bytes kept
(`FrameByteCut`) their values. -/
structure HeapFrameCut (X P : Nat → Prop) (resv : List (Nat × Nat)) (V : AllocView)
    (rd : ByteReader) (V' : AllocView) (rd' : ByteReader) : Prop where
  shape : ∀ c, P c → ¬ X c → SameShape V.heap V'.heap c
  refShape : ∀ c, P c → X c → RefShape V.heap V'.heap c
  bytes : ∀ x, FrameByteCut X P resv V x → rd' x = rd x
  blocks : ∀ c n, P c → (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks
  tracked : ∀ c o', P c → V'.heap c = some o' →
    (rcKind o'.1.rc).logical.isSome → ∃ o, V.heap c = some o ∧ (rcKind o.1.rc).logical.isSome

/-- **The caller's part reached without passing a ref of `X` is
unchanged** from `V`, `rd` to `V'`, `rd'` (`GlobalFrame` with the cut
`X`): the cut frame on `GlobalProtectedCut` at `V`. -/
abbrev GlobalFrameCut (X : Nat → Prop) (ext : Nat → Nat) (L : List InFlight)
    (resv : List (Nat × Nat)) (V : AllocView) (rd : ByteReader) (V' : AllocView)
    (rd' : ByteReader) : Prop :=
  HeapFrameCut X (GlobalProtectedCut X ext L V.heap) resv V rd V' rd'

section Frame

variable {ext ext' : Nat → Nat} {L L' : List InFlight} {resv resv' : List (Nat × Nat)}
  {P P' : Nat → Prop}

/-- The protected objects of a later heap are those of the earlier one,
when the earlier ones keep their shapes. -/
theorem GlobalProtected.of_shape {H H' : LeanHeap}
    (hsh : ∀ c, GlobalProtected ext L H c → SameShape H H' c) {c : Nat} :
    GlobalProtected ext L H' c ↔ GlobalProtected ext L H c := by
  constructor
  · intro h
    induction h with
    | root h => exact .root h
    | @edge y x o' _ ho' hlt _ ih =>
      obtain ⟨hd, b⟩ := o'
      obtain ⟨hd', hy, -, -⟩ := SameShape.some (H := H') (H' := H) (hsh y ih).symm ho'
      exact .edge ih hy hlt trivial
  · intro h
    induction h with
    | root h => exact .root h
    | @edge y x o hy ho hlt _ ih =>
      obtain ⟨hd, b⟩ := o
      obtain ⟨hd', hy', -, -⟩ := (hsh y hy).some ho
      exact .edge ih hy' hlt trivial

theorem GlobalProtected.live {H : LeanHeap} {held : Nat → Nat} {D : List Nat}
    (hG : GlobalCount H held L D) (hle : ∀ q, ext q ≤ held q) {c : Nat}
    (h : GlobalProtected ext L H c) : (H c).isSome :=
  OwnedReach.isSome hG (fun r hr => (hG.held_live (show 1 ≤ held r by
    have := hle r; have : 0 < ext r := hr; omega)).2 |> fun ⟨o, ho⟩ => by simp [ho]) h

/-- More references outside, more protected objects. -/
theorem GlobalProtected.mono {H : LeanHeap} (hext : ∀ q, 0 < ext q → 0 < ext' q) {c : Nat}
    (h : GlobalProtected ext L H c) : GlobalProtected ext' L H c :=
  OwnedReach.congr_stale (fun _ _ => rfl) hext h

/-- The protected objects depend on the ledger only through its `stale`
entries. -/
theorem GlobalProtected.congr {H : LeanHeap}
    (hs : ∀ y x, L.count (.stale y x) = L'.count (.stale y x)) {c : Nat}
    (h : GlobalProtected ext L H c) : GlobalProtected ext L' H c :=
  OwnedReach.congr_stale hs (fun _ h => h) h

theorem SameShape.extent' {H H' : LeanHeap} {c : Nat} {o : Obj} (h : SameShape H H' c)
    (ho : H c = Option.some o) : ∃ o', H' c = Option.some o' ∧ o'.extent = o.extent := by
  obtain ⟨hd, b⟩ := o
  obtain ⟨hd', ho', -, -⟩ := h.some ho
  exact ⟨_, ho', h.extent ho ho'⟩

/-- The bytes kept with `P` are the same set in a later view in which
the objects of `P` kept their shapes. -/
theorem FrameByte.of_shape {V V' : AllocView}
    (hsh : ∀ c, P c → SameShape V.heap V'.heap c) {x : Nat} :
    FrameByte P resv V' x ↔ FrameByte P resv V x := by
  constructor
  · rintro (h | ⟨c, o', hc, ho', h1, h2⟩)
    · exact .inl h
    · obtain ⟨o, ho, he⟩ := SameShape.extent' (H := V'.heap) (H' := V.heap) (hsh c hc).symm ho'
      exact .inr ⟨c, o, hc, ho, h1, by rw [he]; exact h2⟩
  · rintro (h | ⟨c, o, hc, ho, h1, h2⟩)
    · exact .inl h
    · obtain ⟨o', ho', he⟩ := (hsh c hc).extent' ho
      exact .inr ⟨c, o', hc, ho', h1, by rw [he]; exact h2⟩

theorem FrameByte.mono {V : AllocView} (hP : ∀ c, P c → P' c) (hres : ∀ b ∈ resv, b ∈ resv')
    {x : Nat} (h : FrameByte P resv V x) : FrameByte P' resv' V x :=
  h.elim (fun ⟨b, hb, h1⟩ => .inl ⟨b, hres b hb, h1⟩)
    fun ⟨c, o, hc, ho, h1⟩ => .inr ⟨c, o, hP c hc, ho, h1⟩

theorem HeapFrame.refl (P : Nat → Prop) (resv : List (Nat × Nat)) (V : AllocView)
    (rd : ByteReader) : HeapFrame P resv V rd V rd :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => h, fun _ o _ h ht => ⟨o, h, ht⟩⟩

theorem HeapFrame.trans {V₁ V₂ V₃ : AllocView} {rd₁ rd₂ rd₃ : ByteReader}
    (h₁ : HeapFrame P resv V₁ rd₁ V₂ rd₂) (h₂ : HeapFrame P resv V₂ rd₂ V₃ rd₃) :
    HeapFrame P resv V₁ rd₁ V₃ rd₃ :=
  ⟨fun c hc => (h₁.shape c hc).trans (h₂.shape c hc),
    fun x hx => (h₂.bytes x ((FrameByte.of_shape h₁.shape).mpr hx)).trans (h₁.bytes x hx),
    fun c n hc hn => h₂.blocks c n hc (h₁.blocks c n hc hn),
    fun c o hc ho ht => by
      obtain ⟨o₂, h₂', ht₂⟩ := h₂.tracked c o hc ho ht
      exact h₁.tracked c o₂ hc h₂' ht₂⟩

/-- A frame on more objects and more reserved blocks is one on fewer. -/
theorem HeapFrame.mono {V V' : AllocView} {rd rd' : ByteReader} (hP : ∀ c, P c → P' c)
    (hres : ∀ b ∈ resv, b ∈ resv') (h : HeapFrame P' resv' V rd V' rd') :
    HeapFrame P resv V rd V' rd' :=
  ⟨fun c hc => h.shape c (hP c hc), fun x hx => h.bytes x (hx.mono hP hres),
    fun c n hc hn => h.blocks c n (hP c hc) hn, fun c o hc ho ht => h.tracked c o (hP c hc) ho ht⟩

theorem GlobalFrame.refl (ext : Nat → Nat) (L : List InFlight) (resv : List (Nat × Nat))
    (V : AllocView) (rd : ByteReader) : GlobalFrame ext L resv V rd V rd :=
  HeapFrame.refl _ _ _ _

theorem GlobalFrame.trans {V₁ V₂ V₃ : AllocView} {rd₁ rd₂ rd₃ : ByteReader}
    (h₁ : GlobalFrame ext L resv V₁ rd₁ V₂ rd₂) (h₂ : GlobalFrame ext L resv V₂ rd₂ V₃ rd₃) :
    GlobalFrame ext L resv V₁ rd₁ V₃ rd₃ :=
  HeapFrame.trans h₁ (h₂.mono (fun _ hc => (GlobalProtected.of_shape h₁.shape).mpr hc)
    fun _ h => h)

/-- A frame for more references outside and more reserved blocks is one
for fewer. -/
theorem GlobalFrame.mono {V V' : AllocView} {rd rd' : ByteReader}
    (hext : ∀ q, 0 < ext q → 0 < ext' q) (hres : ∀ b ∈ resv, b ∈ resv')
    (h : GlobalFrame ext' L resv' V rd V' rd') : GlobalFrame ext L resv V rd V' rd' :=
  HeapFrame.mono (fun _ hc => hc.mono hext) hres h

/-- The frame depends on the ledger only through its `stale` entries. -/
theorem GlobalFrame.congr {V V' : AllocView} {rd rd' : ByteReader}
    (hs : ∀ y x, L.count (.stale y x) = L'.count (.stale y x))
    (h : GlobalFrame ext L resv V rd V' rd') : GlobalFrame ext L' resv V rd V' rd' :=
  HeapFrame.mono (fun _ hc => hc.congr fun y x => (hs y x).symm) (fun _ h => h) h

/-- The run's skips record no `stale` entry. -/
theorem count_stale_append {H : LeanHeap} {K : List InFlight} (hK : UntrackedSkips H K)
    (y x : Nat) : (L ++ K).count (.stale y x) = L.count (.stale y x) := by
  rw [List.count_append]
  have : K.count (.stale y x) = 0 := List.count_eq_zero_of_not_mem fun hm => by
    have := hK.src hm; simp [InFlight.src] at this
  omega

end Frame

/-! ### The cut frame -/

section FrameCut

variable {ext ext' : Nat → Nat} {L L' : List InFlight} {resv resv' : List (Nat × Nat)}
  {P P' X X' : Nat → Prop}

theorem OwnedReachOff.ownedReach {H : LeanHeap} {roots : Nat → Prop} {c : Nat}
    (h : OwnedReachOff H L P X roots c) : OwnedReach H L P roots c := by
  induction h with
  | root h => exact .root h
  | edge _ _ ho hlt hP ih => exact .edge ih ho hlt hP

theorem ownedReachOff_bot {H : LeanHeap} {roots : Nat → Prop} {c : Nat} :
    OwnedReachOff H L P (fun _ => False) roots c ↔ OwnedReach H L P roots c := by
  refine ⟨OwnedReachOff.ownedReach, fun h => ?_⟩
  induction h with
  | root h => exact .root h
  | edge _ ho hlt hP ih => exact .edge ih (fun h => h) ho hlt hP

theorem OwnedReachOff.mono_cut {H : LeanHeap} {roots : Nat → Prop} (hX : ∀ c, X c → X' c) {c : Nat}
    (h : OwnedReachOff H L P X' roots c) : OwnedReachOff H L P X roots c := by
  induction h with
  | root h => exact .root h
  | edge _ hn ho hlt hP ih => exact .edge ih (fun h => hn (hX _ h)) ho hlt hP

/-- The cut reach depends on the ledger only through its `stale` entries,
and grows with the roots. -/
theorem OwnedReachOff.congr_stale {H : LeanHeap} {roots roots' : Nat → Prop}
    (hs : ∀ y x, L.count (.stale y x) = L'.count (.stale y x)) (hr : ∀ r, roots r → roots' r)
    {x : Nat} (h : OwnedReachOff H L P X roots x) : OwnedReachOff H L' P X roots' x := by
  induction h with
  | root h => exact .root (hr _ h)
  | edge _ hn ho hlt hP ih => exact .edge ih hn ho (by rw [← hs]; exact hlt) hP

theorem GlobalProtectedCut.globalProtected {H : LeanHeap} {c : Nat}
    (h : GlobalProtectedCut X ext L H c) : GlobalProtected ext L H c :=
  OwnedReachOff.ownedReach h

/-- The cut reach of a later heap is that of the earlier one, when the
earlier one's objects off the cut keep their shapes. -/
theorem OwnedReachOff.of_shape {H H' : LeanHeap} {roots : Nat → Prop}
    (hsh : ∀ c, OwnedReachOff H L P X roots c → ¬ X c → SameShape H H' c) {c : Nat} :
    OwnedReachOff H' L P X roots c ↔ OwnedReachOff H L P X roots c := by
  constructor
  · intro h
    induction h with
    | root h => exact .root h
    | @edge y x o' _ hn ho' hlt hP ih =>
      obtain ⟨hd, b⟩ := o'
      obtain ⟨hd', hy, -, -⟩ := SameShape.some (H := H') (H' := H) (hsh y ih hn).symm ho'
      exact .edge ih hn hy hlt hP
  · intro h
    induction h with
    | root h => exact .root h
    | @edge y x o hy hn ho hlt hP ih =>
      obtain ⟨hd, b⟩ := o
      obtain ⟨hd', hy', -, -⟩ := (hsh y hy hn).some ho
      exact .edge ih hn hy' hlt hP

theorem FrameByteCut.mono {V : AllocView} (hP : ∀ c, P c → P' c) (hres : ∀ b ∈ resv, b ∈ resv')
    {x : Nat} (h : FrameByteCut X P resv V x) : FrameByteCut X P' resv' V x :=
  h.elim (fun ⟨b, hb, h1⟩ => .inl ⟨b, hres b hb, h1⟩)
    fun ⟨c, o, hc, ho, h1⟩ => .inr ⟨c, o, hP c hc, ho, h1⟩

/-- The bytes kept with the cut at `V` are kept with it at `V'`, when the
change keeps the cut's shapes. -/
theorem FrameByteCut.of_frame {V V' : AllocView} {rd rd' : ByteReader}
    (h : HeapFrameCut X P resv V rd V' rd') {x : Nat} (hx : FrameByteCut X P resv V x) :
    FrameByteCut X P resv V' x := by
  rcases hx with hx | ⟨c, o, hc, ho, hx⟩
  · exact .inl hx
  · rcases hx with ⟨hn, h1, h2⟩ | ⟨hX, h1, h2⟩
    · obtain ⟨o', ho', he⟩ := SameShape.extent' (h.shape c hc hn) ho
      exact .inr ⟨c, o', hc, ho', .inl ⟨hn, h1, by rw [he]; exact h2⟩⟩
    · rcases h.refShape c hc hX with hs | ⟨hd, hd', size, v, v', -, e', -, -⟩
      · obtain ⟨o', ho', -⟩ := SameShape.extent' hs ho
        exact .inr ⟨c, o', hc, ho', .inr ⟨hX, h1, h2⟩⟩
      · exact .inr ⟨c, _, hc, e', .inr ⟨hX, h1, h2⟩⟩

theorem HeapFrameCut.refl (X P : Nat → Prop) (resv : List (Nat × Nat)) (V : AllocView)
    (rd : ByteReader) : HeapFrameCut X P resv V rd V rd :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => .inl rfl, fun _ _ => rfl, fun _ _ _ h => h,
    fun _ o _ h ht => ⟨o, h, ht⟩⟩

theorem HeapFrameCut.trans {V₁ V₂ V₃ : AllocView} {rd₁ rd₂ rd₃ : ByteReader}
    (h₁ : HeapFrameCut X P resv V₁ rd₁ V₂ rd₂) (h₂ : HeapFrameCut X P resv V₂ rd₂ V₃ rd₃) :
    HeapFrameCut X P resv V₁ rd₁ V₃ rd₃ where
  shape c hc hn := (h₁.shape c hc hn).trans (h₂.shape c hc hn)
  refShape c hc hX := (h₁.refShape c hc hX).trans (h₂.refShape c hc hX)
  bytes x hx := (h₂.bytes x (FrameByteCut.of_frame h₁ hx)).trans (h₁.bytes x hx)
  blocks c n hc hn := h₂.blocks c n hc (h₁.blocks c n hc hn)
  tracked c o hc ho ht := by
    obtain ⟨o₂, h₂', ht₂⟩ := h₂.tracked c o hc ho ht
    exact h₁.tracked c o₂ hc h₂' ht₂

theorem HeapFrameCut.mono {V V' : AllocView} {rd rd' : ByteReader} (hP : ∀ c, P c → P' c)
    (hres : ∀ b ∈ resv, b ∈ resv') (h : HeapFrameCut X P' resv' V rd V' rd') :
    HeapFrameCut X P resv V rd V' rd' :=
  ⟨fun c hc hn => h.shape c (hP c hc) hn, fun c hc hX => h.refShape c (hP c hc) hX,
    fun x hx => h.bytes x (hx.mono hP hres), fun c n hc hn => h.blocks c n (hP c hc) hn,
    fun c o hc ho ht => h.tracked c o (hP c hc) ho ht⟩

/-- A full frame on more objects is a cut frame on fewer, the cut's
objects spanning their headers. -/
theorem HeapFrame.cut {V V' : AllocView} {rd rd' : ByteReader} (hP : ∀ c, P c → P' c)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h : HeapFrame P' resv V rd V' rd') :
    HeapFrameCut X P resv V rd V' rd' where
  shape c hc _ := h.shape c (hP c hc)
  refShape c hc _ := .inl (h.shape c (hP c hc))
  bytes x hx := h.bytes x (by
    rcases hx with hx | ⟨c, o, hc, ho, hx⟩
    · exact .inl hx
    · refine .inr ⟨c, o, hP c hc, ho, ?_⟩
      have := hext c o ho
      rcases hx with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> exact ⟨h1, by omega⟩)
  blocks c n hc hn := h.blocks c n (hP c hc) hn
  tracked c o' hc ho' ht := h.tracked c o' (hP c hc) ho' ht

theorem GlobalFrameCut.refl (X : Nat → Prop) (ext : Nat → Nat) (L : List InFlight)
    (resv : List (Nat × Nat)) (V : AllocView) (rd : ByteReader) :
    GlobalFrameCut X ext L resv V rd V rd :=
  HeapFrameCut.refl _ _ _ _ _

theorem GlobalFrameCut.trans {V₁ V₂ V₃ : AllocView} {rd₁ rd₂ rd₃ : ByteReader}
    (h₁ : GlobalFrameCut X ext L resv V₁ rd₁ V₂ rd₂) (h₂ : GlobalFrameCut X ext L resv V₂ rd₂ V₃ rd₃) :
    GlobalFrameCut X ext L resv V₁ rd₁ V₃ rd₃ :=
  HeapFrameCut.trans h₁ (h₂.mono (fun _ hc => (OwnedReachOff.of_shape h₁.shape).mpr hc)
    fun _ h => h)

/-- The cut frame depends on the ledger only through its `stale` entries. -/
theorem GlobalFrameCut.congr {V V' : AllocView} {rd rd' : ByteReader}
    (hs : ∀ y x, L.count (.stale y x) = L'.count (.stale y x))
    (h : GlobalFrameCut X ext L resv V rd V' rd') : GlobalFrameCut X ext L' resv V rd V' rd' :=
  HeapFrameCut.mono (fun _ hc => OwnedReachOff.congr_stale (fun y x => (hs y x).symm)
    (fun _ h => h) hc) (fun _ h => h) h

/-- A full frame is a cut frame, the cut's objects spanning their
headers. -/
theorem GlobalFrame.cut {V V' : AllocView} {rd rd' : ByteReader}
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h : GlobalFrame ext L resv V rd V' rd') :
    GlobalFrameCut X ext L resv V rd V' rd' :=
  HeapFrame.cut (fun _ hc => GlobalProtectedCut.globalProtected hc) hext h

end FrameCut

/-! ## Apartness from the layout -/

section Apart

variable {P : Nat → Prop} {resv : List (Nat × Nat)} {X : Nat → Prop}
  {V : AllocView} {rd : ByteReader}

/-- A kept byte is outside a range `[p, p + n)` apart from the reserved
blocks and from every object of `P` but its count. -/
theorem FrameByte.out {x p n : Nat} (h : FrameByte P resv V x)
    (hres : ∀ b ∈ resv, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p)
    (hobj : ∀ c o, P c → V.heap c = some o → p + n ≤ c + 4 ∨ c + o.extent ≤ p) :
    x < p ∨ p + n ≤ x := by
  rcases h with ⟨b, hb, h1, h2⟩ | ⟨c, o, hc, ho, h1, h2⟩
  · rcases hres b hb with h | h <;> omega
  · rcases hobj c o hc ho with h | h <;> omega

/-- An object's count field keeps clear of the kept bytes. -/
theorem FrameByte.rc_apart (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    {a : Nat} {oa : Obj} (ha : V.heap a = some oa) {x : Nat} (hx : FrameByte P resv V x) :
    x < a ∨ a + 4 ≤ x := by
  have h8 := (hV.1.ok ha).2
  refine hx.out (fun b hb => ?_) fun c o _ ho => ?_
  · rcases (hV.2.2.1 b (hres b hb)).2.2.1 a oa ha with h | h
    · exact .inr h
    · exact .inl (by omega)
  · by_cases hca : c = a
    · subst hca; exact .inl (Nat.le_refl _)
    · rcases hV.1.2.2 a c oa o ha ho (Ne.symm hca) with h | h
      · exact .inl (by omega)
      · exact .inr h

/-- The extent of an object not in `P` keeps clear of the kept bytes. -/
theorem FrameByte.obj_apart (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    {a : Nat} {oa : Obj} (ha : V.heap a = some oa) (hnp : ¬ P a)
    {x : Nat} (hx : FrameByte P resv V x) : x < a ∨ a + oa.extent ≤ x := by
  refine hx.out (fun b hb => ?_) fun c o hc ho => ?_
  · rcases (hV.2.2.1 b (hres b hb)).2.2.1 a oa ha with h | h
    · exact .inr h
    · exact .inl h
  · have hca : c ≠ a := fun e => hnp (e ▸ hc)
    rcases hV.1.2.2 a c oa o ha ho (Ne.symm hca) with h | h
    · exact .inl (by omega)
    · exact .inr h

/-- A recorded block of an object not in `P` keeps clear of the kept
bytes. -/
theorem FrameByte.block_apart (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    {a n : Nat} (hn : (a, n) ∈ V.blocks) (hnp : ¬ P a)
    {x : Nat} (hx : FrameByte P resv V x) : x < a ∨ a + n ≤ x := by
  obtain ⟨-, hO, hP, -⟩ := hV.2.2.2.2.1 _ hn
  refine hx.out (fun b hb => ?_) fun c o hc ho => ?_
  · rcases hP b (hres b hb) with h | h
    · exact .inl h
    · exact .inr h
  · have hca : c ≠ a := fun e => hnp (e ▸ hc)
    rcases hO c o ho hca with h | h
    · exact .inl (by simp only at h; omega)
    · exact .inr h

/-- A pending block other than the reserved ones keeps clear of the
kept bytes. -/
theorem FrameByte.pending_apart (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    {p n : Nat} (hp : (p, n) ∈ V.pending) (hne : (p, n) ∉ resv) {x : Nat}
    (hx : FrameByte P resv V x) : x < p ∨ p + n ≤ x := by
  obtain ⟨-, -, hH, hP⟩ := hV.2.2.1 _ hp
  refine hx.out (fun b hb => ?_) fun c o _ ho => ?_
  · have : b ≠ (p, n) := fun e => hne (e ▸ hb)
    exact hP b (hres b hb) this
  · rcases hH c o ho with h | h
    · exact .inl (by simp only at h; omega)
    · exact .inr h

/-- So does fresh storage apart from the view. -/
theorem FrameByte.fresh_apart (hres : ∀ b ∈ resv, b ∈ V.pending) {p n : Nat}
    (hap : V.Apart p n) {x : Nat} (hx : FrameByte P resv V x) : x < p ∨ p + n ≤ x := by
  refine hx.out (fun b hb => hap.2.1 b (hres b hb)) fun c o _ ho => ?_
  rcases hap.1 c o ho with h | h
  · exact .inl (by omega)
  · exact .inr h

/-- A transition that keeps the heap and the blocks and writes no kept
byte. -/
theorem HeapFrame.of_bytes {V' : AllocView} {rd' : ByteReader} (hh : V'.heap = V.heap)
    (hb : V'.blocks = V.blocks) (hw : ∀ x, FrameByte P resv V x → rd' x = rd x) :
    HeapFrame P resv V rd V' rd' :=
  ⟨fun c _ => by unfold SameShape; rw [hh], hw, fun c n _ hn => by rw [hb]; exact hn,
    fun c o _ ho ht => ⟨o, by rw [← hh]; exact ho, ht⟩⟩

/-- **A count update** (`RcUpdate`) keeps the frame, when an untracked
count stays untracked. -/
theorem RcUpdate.heapFrame {f : Int → Int} {a : Nat} {V' : AllocView} {rd' : ByteReader}
    (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending) (hu : RcUpdate f a V rd V' rd')
    (ht : ∀ o, V.heap a = some o → (rcKind (f o.1.rc)).logical.isSome →
      (rcKind o.1.rc).logical.isSome) :
    HeapFrame P resv V rd V' rd' := by
  obtain ⟨o, ha, rfl, hw, -⟩ := hu
  refine ⟨fun c _ => ?_, fun x hx => hw x (hx.rc_apart hV hres ha), fun c n _ hn => hn,
    fun c o' _ ho' hto => ?_⟩
  · simp only [SameShape, LeanHeap.setRc]; split
    · subst c; cases V.heap a <;> rfl
    · rfl
  · simp only [LeanHeap.setRc] at ho'
    split at ho'
    · subst c; rw [ha] at ho'; cases ho'
      exact ⟨o, ha, ht o ha hto⟩
    · exact ⟨o', ho', hto⟩

/-- An increment keeps an untracked count untracked. -/
theorem incIter_untracked {rc : Int} (hr : RcRange rc) (hu : (rcKind rc).logical = none) :
    ∀ k, (rcKind (incIter rc k)).logical = none
  | 0 => hu
  | k + 1 => incRefN_untracked (incIter_countStep hr k).2 (incIter_untracked hr hu k) 1

/-- **Increments of each object** (`IncEach`) keep the frame. -/
theorem IncEach.heapFrame {ws : List Nat} {V' : AllocView} {rd' : ByteReader}
    (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc) (h : IncEach ws V rd V' rd') :
    HeapFrame P resv V rd V' rd' := by
  have hsh := IncEach.sameShape h
  obtain ⟨rfl, hw, -⟩ := h
  refine ⟨fun c _ => hsh c, fun x hx => hw x fun c o ho _ => hx.rc_apart hV hres ho,
    fun c n _ hn => hn, fun c o' _ ho' hto => ?_⟩
  simp only at ho'
  cases hc : V.heap c with
  | none => rw [hc] at ho'; cases ho'
  | some o =>
    rw [hc] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'; subst ho'
    refine ⟨o, rfl, ?_⟩
    cases hl : (rcKind o.1.rc).logical with
    | some _ => rfl
    | none => rw [incIter_untracked (hrange c o hc) hl] at hto; cases hto

/-- **A free of an object not in `P`** (`FreeObject`) keeps the frame. -/
theorem FreeObject.heapFrame {a : Nat} {V' : AllocView} {rd' : ByteReader}
    (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    (hnp : ¬ P a) (hf : FreeObject a V rd (.ok (V', rd'))) :
    HeapFrame P resv V rd V' rd' := by
  obtain ⟨o, n, -, hn, rfl, hw⟩ := hf
  have hne : ∀ c, P c → c ≠ a := fun c hc e => hnp (e ▸ hc)
  refine ⟨fun c hc => ?_, fun x hx => hw x (hx.block_apart hV hres hn hnp), fun c n hc hn => ?_,
    fun c o' hc ho' hto => ?_⟩
  · simp [SameShape, AllocView.freeObj, LeanHeap.erase, hne c hc]
  · simp only [AllocView.freeObj, List.mem_filter, decide_eq_true_eq]; exact ⟨hn, hne c hc⟩
  · simp only [AllocView.freeObj, LeanHeap.erase, hne c hc, ite_false] at ho'
    exact ⟨o', ho', hto⟩

/-- A write inside a pending block other than the reserved ones. -/
theorem HeapFrame.writePending {p n q m : Nat} {V' : AllocView} {rd' : ByteReader}
    (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending) (hp : (p, n) ∈ V.pending)
    (hne : (p, n) ∉ resv) (hq : p ≤ q) (hm : q + m ≤ p + n) (hw : WritesOnly rd rd' q m)
    (hh : V'.heap = V.heap) (hb : V'.blocks = V.blocks) : HeapFrame P resv V rd V' rd' :=
  HeapFrame.of_bytes hh hb fun x hx => hw x (by
    rcases hx.pending_apart hV hres hp hne with h | h <;> omega)

end Apart

/-! ## A drop exhausts no protected object -/

/-- Counting over a sublist counts at most as much. -/
theorem sum_map_le_of_sub {f : Nat → Nat} {T S : List Nat} (hT : T.Nodup) (hS : S.Nodup)
    (hsub : ∀ x ∈ T, x ∈ S) : (T.map f).sum ≤ (S.map f).sum := by
  have hperm : (T ++ S.filter fun x => !decide (x ∈ T)).Perm S := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hT, hS.filter _,
      fun x hx y hy hxy => ?_⟩) hS).mpr fun x => ?_
    · subst hxy; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      exact hy.2 hx
    · simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (h | h)
        · exact hsub x h
        · exact h.1
      · intro h; by_cases hx : x ∈ T
        · exact .inl hx
        · exact .inr ⟨h, hx⟩
  rw [← (hperm.map f).sum_nat, List.map_append, List.sum_append]; omega

theorem sum_map_sub_add {f g : Nat → Nat} {S : List Nat} (h : ∀ y ∈ S, g y ≤ f y) :
    (S.map f).sum = (S.map fun y => f y - g y).sum + (S.map g).sum := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h b List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-- **What a drop can exhaust, the threads and the owning edges from
objects it cannot exhaust hold at most the dropped reference of**: for an
object `c` the drop of `a` can exhaust, not being deleted, its threads'
references plus the owning edges into it (its edges less their `stale`
entries) from any distinct objects `T` the drop cannot exhaust are at most
one for the root. Its count is at most its edges from objects the drop
exhausts, which have no `stale` entry (`DropLedgerOK`), plus one; the
invariant counts every edge less its `stale` entries, which all its
entries are, and the threads' references. -/
theorem GlobalCount.exhausts_owned {H : LeanHeap} {held : Nat → Nat} {L' : List InFlight}
    {D : List Nat} {a c : Nat} (h : GlobalCount H held L' D) (hL : DropLedgerOK L' H a)
    (hE : DropExhausts H a c) (hcD : c ∉ D) {T : List Nat} (hT : T.Nodup)
    (hTs : ∀ y ∈ T, (H y).isSome ∧ ¬ DropExhausts H a y) :
    held c + (T.map fun y => ((H y).map fun o => o.2.refs.count c).getD 0 -
      L'.count (.stale y c)).sum ≤ if c = a then 1 else 0 := by
  have hst := h.stale_le
  have hsc : ∀ x ∈ L', x.target = c → x.src.isSome := fun x hx e => (hL x hx c hE).1 e
  have hnosrc : ∀ y, DropExhausts H a y → ∀ x ∈ L', x.src ≠ some y :=
    fun y hy x hx => (hL x hx y hy).2
  obtain ⟨S, hS, hcount, -⟩ := h
  cases hE with
  | @mk _ o n R ho hn hRnd hRex hle =>
    have heq := hcount c o n ho hcD (rawCount_of_logical hn)
    have hL' : ∀ x ∈ L', x.target = c → ∃ y ∈ S, x = .stale y c := fun x hx hxa => by
      obtain ⟨y, rfl⟩ := InFlight.eq_stale hxa (hsc x hx hxa)
      exact ⟨y, stale_mem_support hS (fun src => hst src c) hx, rfl⟩
    have hl := ledgerAt_stale hS.1 hL'
    let e : Nat → Nat := fun y => ((H y).map fun o => o.2.refs.count c).getD 0
    let s : Nat → Nat := fun y => L'.count (.stale y c)
    have hse : ∀ y ∈ S, s y ≤ e y := fun y _ => hst y c
    have hsplit := sum_map_sub_add (S := S) hse
    have hR0 : ∀ y ∈ R, s y = 0 := fun y hy =>
      List.count_eq_zero_of_not_mem fun hm => hnosrc y (hRex y hy) _ hm rfl
    have hRe : (R.map fun y => e y - s y).sum = edgesFrom H R c := by
      unfold edgesFrom
      congr 1
      exact List.map_congr_left fun y hy => by simp only [hR0 y hy, Nat.sub_zero, e]
    have hRS : ∀ y ∈ R, y ∈ S := fun y hy => hS.2 y (by
      cases hRex y hy with
      | mk _ hy' _ _ _ _ => rw [hy']; rfl)
    have hnd : (R ++ T).Nodup := List.nodup_append.mpr ⟨hRnd, hT, fun x hx y hy hxy => by
      subst hxy; exact (hTs x hy).2 (hRex x hx)⟩
    have hsub := sum_map_le_of_sub (f := fun y => e y - s y) hnd hS.1 fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact hRS y hy
      · exact hS.2 y (hTs y hy).1
    rw [List.map_append, List.sum_append, hRe] at hsub
    have hedges : edgesFrom H S c = (S.map e).sum := rfl
    have hTe : (T.map fun y => ((H y).map fun o => o.2.refs.count c).getD 0 -
        L'.count (.stale y c)).sum = (T.map fun y => e y - s y).sum := rfl
    rw [hTe]
    have hl' : ledgerAt L' c + ((S.map s).sum : Int) = 0 := hl
    rw [hedges] at heq
    generalize (if c = a then 1 else 0) = k at hle ⊢
    omega

/-- **A drop exhausts no protected object**, nor is a protected object
being deleted: from the invariant, with the threads holding the
references outside `ext` and at least the dropped one besides, and the
drop's ledger condition. An outside reference, or an owning edge from an
object the drop cannot exhaust, keeps the count above what the deletion
removes. -/
theorem GlobalCount.protected_not_exhausts {H : LeanHeap} {held ext : Nat → Nat}
    {L' : List InFlight} {D : List Nat} {a : Nat} {P : Nat → Prop}
    (h : GlobalCount H held L' D) (hL : DropLedgerOK L' H a)
    (hle : ∀ q, ext q + single a q ≤ held q) {c : Nat}
    (hc : OwnedReach H L' P (0 < ext ·) c) : c ∉ D ∧ ¬ DropExhausts H a c := by
  induction hc with
  | @root c hr =>
    have hr : 0 < ext c := hr
    have h1 := hle c
    refine ⟨fun hD => ?_, fun hE => ?_⟩
    · have := h.held_deleting hD; omega
    · have hcD : c ∉ D := fun hD => by have := h.held_deleting hD; omega
      have := h.exhausts_owned hL hE hcD (T := []) List.nodup_nil (fun _ h => by cases h)
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at this
      unfold single at h1
      split at this <;> simp_all <;> omega
  | @edge y x o _ hy hlt _ ih =>
    have hxD : x ∉ D := fun hD => by
      have := (h.unref (.inl hD)).2.2 y o hy; omega
    refine ⟨hxD, fun hE => ?_⟩
    have := h.exhausts_owned hL hE hxD (T := [y]) (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      (fun z hz => by
        rw [List.mem_singleton] at hz; subst hz
        exact ⟨by simp [hy], ih.2⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hy,
      Option.map_some, Option.getD_some] at this
    have h1 := hle x
    unfold single at h1
    split at this <;> simp_all <;> omega

/-- **A drop keeps the frame on objects it exhausts none of** (`DecRef`),
each of them live: its count update writes only `m_rc`, and its
deletion frees none of them, whose survivors change only in `m_rc`
(`DeletionBytes`). -/
theorem DecRef.heapFrame {X P : Nat → Prop} {resv : List (Nat × Nat)} {a : Nat}
    {V V' : AllocView} {rd rd' : ByteReader}
    (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    (hlive : ∀ c, P c → (V.heap c).isSome) (hnE : ∀ c, P c → ¬ DropExhausts V.heap a c)
    (hd : DecRef a V rd (.ok (V', rd'))) : HeapFrame P resv V rd V' rd' := by
  have hd' := hd
  obtain ⟨oa, ha, hm⟩ := hd
  split at hm
  · next rc' hrc =>
    split at hm
    · obtain ⟨rfl, rfl⟩ := hm; exact HeapFrame.refl _ _ _ _
    · next hne =>
      refine RcUpdate.heapFrame hV hres hm fun o ho _ => ?_
      rw [ha] at ho; cases ho
      cases hl : (rcKind oa.1.rc).logical with
      | some _ => rfl
      | none => rw [decRef_untracked hl] at hrc; cases hrc; exact absurd rfl hne
  · obtain ⟨F, H', hD, rfl, hbytes⟩ := hm
    have hnF : ∀ c, P c → c ∉ F := fun c hc hm => hnE c hc (hD.dropExhausts hm)
    have hnp : ∀ c, c ∈ F → ¬ P c := fun c hc hp => hnF c hp hc
    refine ⟨fun c hc => DropBy.sameShape_of_live hd' ?_, fun x hx => ?_, fun c n hc hn => ?_,
      fun c o' hc ho' ht => ?_⟩
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hlive c hc)
      obtain ⟨rc', -, h'⟩ := hD.survivors c o ho (hnF c hc)
      show (H' c).isSome
      rw [h']; rfl
    · refine hbytes.1 x (fun c hcF o ho => hx.obj_apart hV hres ho (hnp c hcF))
        (fun c hcF n hn => hx.block_apart hV hres hn (hnp c hcF))
        fun c o _ ho _ _ => hx.rc_apart hV hres ho
    · simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hn, hnF c hc⟩
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hlive c hc)
      obtain ⟨rc', hk, h'⟩ := hD.survivors c o ho (hnF c hc)
      change H' c = some o' at ho'
      rw [h'] at ho'; cases ho'
      refine ⟨o, ho, ?_⟩
      cases hl : (rcKind o.1.rc).logical with
      | some _ => rfl
      | none => rw [decN_untracked hl] at hk; cases hk; rw [hl] at ht; cases ht

/-- **A drop keeps the frame** (`DecRef`), from the invariant with the
threads holding the references outside `ext` and at least the dropped
one besides, under the drop's ledger condition: it exhausts no
protected object (`GlobalCount.protected_not_exhausts`). -/
theorem DecRef.globalFrame {X : Nat → Prop} {ext held : Nat → Nat} {L' : List InFlight}
    {D : List Nat} {resv : List (Nat × Nat)} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending) (hG : GlobalCount V.heap held L' D)
    (hL : DropLedgerOK L' V.heap a) (hle : ∀ q, ext q + single a q ≤ held q)
    (hd : DecRef a V rd (.ok (V', rd'))) : GlobalFrame ext L' resv V rd V' rd' :=
  DecRef.heapFrame hV hres
    (fun c hc => GlobalProtected.live hG (fun q => by have := hle q; omega) hc)
    (fun c hc => (hG.protected_not_exhausts hL hle hc).2) hd

/-! ## A call's run -/

section Run

variable {E : RuntimeEnv A} {G R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
  {D : List Nat} {resv : List (Nat × Nat)}

/-- **An object the call holds at count 1 with only `stale` entries about
it is not protected**: the threads hold one reference to it, the call's
(`GlobalInv.exclusive`), and every edge to it is `stale`. -/
theorem CallGlobal.not_protected {s : CallState} (h : CallGlobal ext L D s K) {a : Nat} {o : Obj}
    (hh : 0 < s.held a) (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (hst : StaleOnly L a) :
    ¬ GlobalProtected ext L s.view.heap a := by
  have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
  obtain ⟨-, -, hheld, -, -, hU⟩ := h.inv.exclusive (own := s.held) (fun q => Nat.le_add_left _ _)
    hh (h.skips.staleOnly ho hta hst) ho h1
  have hheld : ext a + s.held a = 1 := hheld
  intro hp
  cases hp with
  | root hr => have : 0 < ext a := hr; omega
  | @edge y _ oy _ hy hlt _ =>
    have := hU y oy hy
    rw [count_stale_append h.skips] at this
    omega

/-- **Every operation of a call keeps the caller's part** (`GlobalFrame`),
under its ledger condition (`StepLedgerOK`), at a state over the global
invariant (`CallGlobal`) whose bytes lay out the view off exceptions the
call does not read (`CallState.ReadsLaid`, for the apartness of the
objects, the blocks and the pending blocks). -/
theorem CallStep.globalFrame {G₀ : Nat → Prop} {s t : CallState} (hs : CallStep E G₀ s t)
    (hok : StepLedgerOK G₀ L D s t) (h : CallGlobal ext L D s K) (hl : s.ReadsLaid A R resv) :
    GlobalFrame ext L resv s.view s.bytes t.view t.bytes := by
  obtain ⟨X, hX⟩ := hl.laidOff
  have hres : ∀ b ∈ resv, b ∈ s.view.pending := fun b hb => (hl.reserved b hb).1
  have hlive : ∀ c, GlobalProtected ext L s.view.heap c → (s.view.heap c).isSome := fun c hc =>
    GlobalProtected.live h.inv.1 (fun q => Nat.le_add_right _ _)
      ((hc.congr fun y x => (count_stale_append h.skips y x).symm))
  obtain ⟨-, hokD, hokX⟩ := hok
  cases hs with
  | retain _ _ hi =>
    simp only [IncRefN] at hi
    refine RcUpdate.heapFrame hX hres hi fun o ho ht => ?_
    cases hl : (rcKind o.1.rc).logical with
    | some _ => rfl
    | none => rw [incRefN_untracked (h.objs _ o ho).1 hl] at ht; cases ht
  | @drop a _ _ hh _ hd =>
    refine GlobalFrame.congr (count_stale_append h.skips) ?_
    exact DecRef.globalFrame hX hres h.inv.1 (h.skips.dropLedgerOK (hokD _ hh hd rfl)) (fun q => by
      show ext q + single a q ≤ ext q + s.held q
      by_cases e : q = a
      · subst e; simp only [single_self]; omega
      · rw [single_ne e]; omega) hd
  | alloc _ _ _ ha =>
    obtain ⟨-, -, -, hap, rfl, hw⟩ := ha
    exact HeapFrame.of_bytes rfl rfl fun x hx => hw x (hx.fresh_apart hres hap)
  | init hb hq hm hw =>
    exact HeapFrame.writePending hX hres (h.raw_pending _ hb)
      (fun hm => (hl.reserved _ hm).2.1 hb) hq hm hw rfl rfl
  | publish hraw =>
    have hpn := h.raw_free _ hraw
    refine ⟨fun c hc => ?_, fun _ _ => rfl, fun c n _ hn => List.mem_cons_of_mem _ hn,
      fun c o' hc ho' ht => ?_⟩
    · have e : c ≠ _ := fun e => by have := hlive c hc; rw [e, hpn] at this; cases this
      simp [SameShape, AllocView.publish, e]
    · have e : c ≠ _ := fun e => by have := hlive c hc; rw [e, hpn] at this; cases this
      simp only [AllocView.publish, e, ite_false] at ho'
      exact ⟨o', ho', ht⟩
  | @write a o o' rd' hh ho h1 h1' hext _ _ _ _ _ hw _ _ =>
    by_cases hnp : GlobalProtected ext L s.view.heap a
    · -- a protected object is not exclusive, so the write changes nothing past its count
      have hob : ((s.view.heap.set a o') a).map (fun o'' => ({ o''.1 with rc := o.1.rc }, o''.2)) =
          some o := Classical.byContradiction fun hne =>
        h.not_protected hh ho h1 (hokX a o hh ho h1 (.inl hne)).1 hnp
      have hbyte : ∀ x, a + 4 ≤ x → x < a + o.extent → rd' x = s.bytes x := fun x h1x h2x =>
        Classical.byContradiction fun hne =>
          h.not_protected hh ho h1 (hokX a o hh ho h1 (.inr ⟨x, h1x, h2x, hne⟩)).1 hnp
      simp only [LeanHeap.set, ite_true, Option.map_some, Option.some.injEq] at hob
      have hoo : o' = o := by
        rw [← hob]; obtain ⟨⟨rc, cs, ot, tg⟩, b⟩ := o'; simp only at h1' ⊢; rw [h1', h1]
      subst hoo
      have hset : s.view.heap.set a o' = s.view.heap := funext fun c => by
        by_cases e : c = a
        · subst e; simp [LeanHeap.set, ho]
        · simp [LeanHeap.set, e]
      refine HeapFrame.of_bytes hset rfl fun x hx => ?_
      by_cases hin : a + 4 ≤ x ∧ x < a + o'.extent
      · exact hbyte x hin.1 hin.2
      · refine hw x ?_
        rcases hx.rc_apart hX hres ho with h' | h' <;> omega
    · have hne : ∀ c, GlobalProtected ext L s.view.heap c → c ≠ a := fun c hc e => hnp (e ▸ hc)
      refine ⟨fun c hc => ?_, fun x hx => hw x (hx.obj_apart hX hres ho hnp), fun c n _ hn => hn,
        fun c o₂ hc ho₂ ht => ?_⟩
      · simp [SameShape, LeanHeap.set, hne c hc]
      · simp only [LeanHeap.set, hne c hc, ite_false] at ho₂
        exact ⟨o₂, ho₂, ht⟩
  | free hh ho h1 _ hf =>
    have hst := (hokX _ _ hh ho h1 (.inl (by
      obtain ⟨_, _, -, -, rfl, -⟩ := hf; simp [AllocView.freeObj, LeanHeap.erase]))).1
    exact FreeObject.heapFrame hX hres (h.not_protected hh ho h1 hst) hf
  | freeRaw hb hw =>
    exact HeapFrame.writePending hX hres (h.raw_pending _ hb)
      (fun hm => (hl.reserved _ hm).2.1 hb) (Nat.le_refl _) (Nat.le_refl _) hw rfl rfl
  | reserve hr =>
    obtain ⟨-, -, -, hap, rfl, hw⟩ := hr
    exact HeapFrame.of_bytes rfl rfl fun x hx => hw x (hx.fresh_apart hres hap)
  | freeReserved hb hw =>
    exact HeapFrame.writePending hX hres (h.resv_pending _ hb)
      (fun hm => (hl.reserved _ hm).2.2 hb) (Nat.le_refl _) (Nat.le_refl _) hw rfl rfl

/-- **Every state of a legal run keeps the caller's part as it was at the
run's start**, each step meeting its ledger condition (`RunLedgerOK`),
from a state over the global invariant with the layout of what it reads,
for read roots `R` that include the call's globals. -/
theorem LegalRun.globalFrame {G₀ : Nat → Prop} {s t : CallState} {tr : List CallState}
    (hr : LegalRun E G₀ s tr t) (hG₀ : ∀ g, G₀ g → R g) :
    ∀ {K : List InFlight}, RunLedgerOK G₀ L D s tr → CallGlobal ext L D s K →
      s.ReadsLaid A R resv →
      GlobalFrame ext L resv s.view s.bytes t.view t.bytes ∧
        ∀ u ∈ tr, GlobalFrame ext L resv s.view s.bytes u.view u.bytes := by
  induction hr with
  | refl s => exact fun _ _ _ => ⟨GlobalFrame.refl _ _ _ _ _, fun _ h => nomatch h⟩
  | step hs _ ih =>
    intro K hok h hl
    obtain ⟨hok₁, hok₂⟩ := hok
    have hf₁ := hs.globalFrame hok₁ h hl
    obtain ⟨K₁, -, h₁, hb⟩ := hs.callGlobal hG₀ hok₁ h
    obtain ⟨hf, hall⟩ := ih hok₂ h₁ (hs.readsLaid hl h hb)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)

/-- **A return keeps the caller's part** (`CallPost`), each step under its
ledger condition: the frame from the entry to the returned view and
bytes. -/
theorem CallPost.globalFrame {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {obs : CallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : RunLedgerOK G₀ L D (CallState.entry args V rd) obs.states)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : CallPost E G₀ P args V rd obs (.ok (r, V', rd'))) : GlobalFrame ext L resv V rd V' rd' := by
  obtain ⟨-, -, t, hrun, rfl, rfl, -⟩ := h
  exact (hrun.globalFrame hG₀ hok h₀ hl).1

/-- **And from the ledger premise at entry** (`CallReads`), whatever the
call's operations (`LegalRun.callGlobal_reads`). -/
theorem CallPost.globalFrame_reads {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {obs : CallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads R B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : CallPost E G₀ P args V rd obs (.ok (r, V', rd'))) : GlobalFrame ext L resv V rd V' rd' := by
  have h' := h
  obtain ⟨-, -, t, hrun, rfl, rfl, -⟩ := h'
  exact h.globalFrame hG₀ (hrun.callGlobal_reads hG₀ hG hB hR h₀).1 h₀ hl

/-- Every observed state of a call, a return's or an abort's, keeps the
caller's part as it was at entry. -/
theorem CallPost.globalFrame_trace {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {obs : CallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (hG₀ : ∀ g, G₀ g → R g)
    (hok : RunLedgerOK G₀ L D (CallState.entry args V rd) obs.states)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : CallPost E G₀ P args V rd obs out) :
    ∀ u ∈ obs.states, GlobalFrame ext L resv V rd u.view u.bytes := by
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ => exact (hrun.globalFrame hG₀ hok h₀ hl).2
  | .abort, ⟨⟨_, hrun⟩, _⟩ => exact (hrun.globalFrame hG₀ hok h₀ hl).2

/-! ### Sequential calls with marks (SEQMARK) -/

/-- The call's resets record no `stale` entry. -/
theorem count_stale_resets {H : LeanHeap} {Rs : List InFlight} (hR : UntrackedResets H Rs)
    (y x : Nat) : (L ++ Rs).count (.stale y x) = L.count (.stale y x) := by
  rw [List.count_append]
  have : Rs.count (.stale y x) = 0 := List.count_eq_zero_of_not_mem fun hm => by
    have := hR.src hm; simp [InFlight.src] at this
  omega

/-- **A mark keeps the caller's part** (`GlobalFrame`), every object's,
from a state whose bytes lay out the view: it writes only count words,
each apart from every byte kept (`FrameByte.rc_apart`), keeps every
object's shape and block, and starts tracking no count. -/
theorem CallState.ReadsLaid.globalFrame_markMt {s : CallState} {w : Nat} {V : AllocView}
    {rd : ByteReader} (hl : s.ReadsLaid A R resv) (hm : MarkMtResult w s.view s.bytes (.ret V rd)) :
    GlobalFrame ext L resv s.view s.bytes V rd := by
  obtain ⟨X, hX, -⟩ := hl.laid
  have hres : ∀ b ∈ resv, b ∈ s.view.pending := fun b hb => (hl.reserved b hb).1
  obtain ⟨M, hM, hV, hb, -⟩ := hm
  subst hV
  refine ⟨fun c _ => LeanHeap.markRc_sameShape c, fun x hx => hb x fun c hc => ?_,
    fun c n _ h => h, fun c o' _ ho' ht => ?_⟩
  · obtain ⟨o, ho, -⟩ := hM.live hc
    exact FrameByte.rc_apart hX hres ho hx
  · obtain ⟨o, h0, ht0, -⟩ := markRc_tracked ho' ht
    exact ⟨o, h0, ht0⟩

/-- **A failed mark keeps the caller's part** up to its failure
(`CallState.ReadsLaid.globalFrame_markMt`): the walk wrote only the
count words of the objects it marked before the refused request
(`MarkFails`, `MarkWrites` on `tw.done`), each live, and changed no
shape, block or other byte. -/
theorem CallState.ReadsLaid.globalFrame_markFailed {s : CallState} {w k : Nat} {V : AllocView}
    {rd : ByteReader} (hl : s.ReadsLaid A R resv)
    (hm : MarkMtResult w s.view s.bytes (.failed k V rd)) :
    GlobalFrame ext L resv s.view s.bytes V rd := by
  obtain ⟨X, hX, -⟩ := hl.laid
  have hres : ∀ b ∈ resv, b ∈ s.view.pending := fun b hb => (hl.reserved b hb).1
  obtain ⟨tw, hf, hV, hb, -⟩ := hm
  obtain ⟨-, hreach⟩ := hf.done
  subst hV
  refine ⟨fun c _ => LeanHeap.markRc_sameShape c, fun x hx => hb x fun c hc => ?_,
    fun c n _ h => h, fun c o' _ ho' ht => ?_⟩
  · obtain ⟨o, ho, -⟩ := (hreach c hc).live
    exact FrameByte.rc_apart hX hres ho hx
  · obtain ⟨o, h0, ht0, -⟩ := markRc_tracked ho' ht
    exact ⟨o, h0, ht0⟩

/-- **Every state of a sequential run of events keeps the caller's part
as it was at the run's start** (`LegalRun.globalFrame`), each event under
its condition (`EventLedgerOK`), from a state over the global invariant
with the layout of what it reads. -/
theorem IRun.globalFrame {G₀ : Nat → Prop} {s t : CallState} {evs : List CallEvent}
    (hr : IRun E G₀ s evs t) (hG₀ : ∀ g, G₀ g → R g) :
    ∀ {Rs K : List InFlight}, CallEvent.Seq s evs → EventLedgerOK G₀ L D s evs →
      CallGlobal ext (L ++ Rs) D s K → UntrackedResets s.view.heap Rs → s.ReadsLaid A R resv →
      GlobalFrame ext L resv s.view s.bytes t.view t.bytes ∧
        ∀ u ∈ CallEvent.states s evs, GlobalFrame ext L resv s.view s.bytes u.view u.bytes := by
  induction hr with
  | nil s => exact fun _ _ _ _ _ => ⟨GlobalFrame.refl _ _ _ _ _, fun _ h => nomatch h⟩
  | own hs _ ih =>
    intro Rs K hseq hok h hRs hl
    obtain ⟨hok₁, hok₂⟩ := hok
    have hf₁ := (hs.globalFrame (hok₁.resets hRs) h hl).congr (count_stale_resets hRs)
    obtain ⟨K₁, -, h₁, hb⟩ := hs.callGlobal hG₀ (hok₁.resets hRs) h
    obtain ⟨hf, hall⟩ := ih hseq hok₂ h₁ (hRs.mono hb.2) (hs.readsLaid hl h hb)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)
  | env _ _ => exact fun h _ _ _ _ => h.elim
  | mark _ _ _ _ _ _ ih =>
    intro Rs K hseq hok h hRs hl
    obtain ⟨hm, hseq'⟩ := hseq
    obtain ⟨hq, hok₂⟩ := hok
    have hf₁ : GlobalFrame ext L resv _ _ _ _ := hl.globalFrame_markMt hm
    obtain ⟨M, R₁, -, -, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    obtain ⟨hf, hall⟩ := ih hseq' hok₂ h₁ ((hRs.mono (StepBack.markMt (G := G₀) hm).2).append hU₁)
      (hl.markMt hm)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)
  | refSwap _ _ _ => exact fun h _ _ _ _ => h.elim

/-- **A sequential call's return keeps the caller's part**
(`CallPost.globalFrame`), its marks among its operations. -/
theorem SCallPost.globalFrame {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPost E G₀ P args V rd io (.ok (r, V', rd'))) : GlobalFrame ext L resv V rd V' rd' := by
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := h
  exact (hrun.globalFrame hG₀ hseq hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).1

/-- **And from the ledger premise at entry** (`CallPost.globalFrame_reads`),
whatever the call's operations and marks (`IRun.callGlobal_reads`). -/
theorem SCallPost.globalFrame_reads {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads R B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPost E G₀ P args V rd io (.ok (r, V', rd'))) : GlobalFrame ext L resv V rd V' rd' := by
  have h' := h
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := h'
  exact h.globalFrame hG₀ (hrun.callGlobal_reads hG₀ hG hB hseq hR (R := []) (by simpa using h₀)
    (UntrackedResets.nil _)).1 h₀ hl

/-- Every observed state of a sequential call, a return's or an
abort's, keeps the caller's part as it was at entry
(`CallPost.globalFrame_trace`): each state its events reach, not a
failed mark's end. The state at the failure is covered separately: over
the global invariant from `CallReads` (`SCallPost.globalInv_markFailed`),
or under the events' conditions with the further one that the failing
walk writes no object being deleted (`SCallPost.globalInv_markFailed_of`). -/
theorem SCallPost.globalFrame_trace {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {io : ICallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPost E G₀ P args V rd io out) :
    ∀ u ∈ CallEvent.states (CallState.entry args V rd) io.events,
      GlobalFrame ext L resv V rd u.view u.bytes := by
  obtain ⟨h, hseq, -⟩ := h
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ =>
    exact (hrun.globalFrame hG₀ hseq hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).2
  | .abort, ⟨_, hrun, _⟩ =>
    exact (hrun.globalFrame hG₀ hseq hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).2

/-- **A sequential call ending in a failed mark keeps the caller's part
at the failure** (SEQMARK-FAILFRAME; `SCallPost.globalFrame_trace` covers
the states its events reach): its events keep it to the failing mark's
start (`IRun.globalFrame`), and the walk's writes up to the refused
request keep it from there (`CallState.ReadsLaid.globalFrame_markFailed`,
the layout at the start from `IRun.readsLaid`). -/
theorem SCallPost.globalFrame_markFailed {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPost E G₀ P args V rd io .abort) {w : Nat} {prior : List Nat} {n : Nat}
    {Vf : AllocView} {rdf : ByteReader} (he : io.ending = some (.markFailed w prior n Vf rdf)) :
    GlobalFrame ext L resv V rd Vf rdf := by
  obtain ⟨⟨t, hrun, e, he', -⟩, hseq, hend⟩ := h
  rw [he] at he'; cases he'
  have hm := hend _ he
  rw [hrun.after] at hm
  have hf := (hrun.globalFrame hG₀ hseq hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).1
  have hlt := hrun.readsLaid hG₀ hseq hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl
  exact hf.trans (hlt.globalFrame_markFailed hm)

/-! ### Sequential calls with ref exchanges (REFST) -/

/-- **An exchange of a ref the caller does not keep keeps the caller's
part**: it replaces only the ref, header, extent and block kept, writing
only the ref's extent, which the kept objects and the reserved blocks
avoid (`FrameByte.obj_apart`). An exchange of a kept ref changes a kept
object's shape (`RefST.lean`). -/
theorem RefSwapEffect.globalFrame {G₀ : Nat → Prop} {s t : CallState} {k : RefOp} {x : Nat}
    (he : RefSwapEffect A G₀ k s x t) (hl : s.ReadsLaid A R resv)
    (hnp : ¬ GlobalProtected ext L s.view.heap x) :
    GlobalFrame ext L resv s.view s.bytes t.view t.bytes := by
  obtain ⟨X, hX⟩ := hl.laidOff
  have hres : ∀ b ∈ resv, b ∈ s.view.pending := fun b hb => (hl.reserved b hb).1
  obtain ⟨o, size, v, v', rd', -, ho, -, -, -, -, hw, -, rfl⟩ := he
  have hne : ∀ c, GlobalProtected ext L s.view.heap c → c ≠ x := fun c hc e => hnp (e ▸ hc)
  refine ⟨fun c hc => ?_, fun y hy => hw y (hy.obj_apart hX hres ho hnp), fun c n _ hn => hn,
    fun c o₂ hc ho₂ ht => ?_⟩
  · simp [SameShape, LeanHeap.set, hne c hc]
  · simp only [LeanHeap.set, hne c hc, ite_false] at ho₂
    exact ⟨o₂, ho₂, ht⟩

/-- **Every state of a sequential run of events with ref exchanges keeps
the caller's part as it was at the run's start** (`IRun.globalFrame`),
when no ref it exchanges is one the caller keeps at the start
(`GlobalProtected`; the kept objects keep their shapes, so the same ones
are kept at each state): each exchange by `RefSwapEffect.globalFrame`. -/
theorem IRun.globalFrameX {G₀ : Nat → Prop} {s t : CallState} {evs : List CallEvent}
    (hr : IRun E G₀ s evs t) (hG₀ : ∀ g, G₀ g → R g) :
    ∀ {Rs K : List InFlight}, CallEvent.SeqX s evs →
      (∀ x ∈ CallEvent.refs evs, ¬ GlobalProtected ext L s.view.heap x) →
      EventLedgerOK G₀ L D s evs →
      CallGlobal ext (L ++ Rs) D s K → UntrackedResets s.view.heap Rs → s.ReadsLaid A R resv →
      GlobalFrame ext L resv s.view s.bytes t.view t.bytes ∧
        ∀ u ∈ CallEvent.states s evs, GlobalFrame ext L resv s.view s.bytes u.view u.bytes := by
  induction hr with
  | nil s => exact fun _ _ _ _ _ _ => ⟨GlobalFrame.refl _ _ _ _ _, fun _ h => nomatch h⟩
  | own hs _ ih =>
    intro Rs K hseq hX hok h hRs hl
    obtain ⟨hok₁, hok₂⟩ := hok
    have hf₁ := (hs.globalFrame (hok₁.resets hRs) h hl).congr (count_stale_resets hRs)
    obtain ⟨K₁, -, h₁, hb⟩ := hs.callGlobal hG₀ (hok₁.resets hRs) h
    obtain ⟨hf, hall⟩ := ih hseq (fun x hx hp => hX x hx ((GlobalProtected.of_shape hf₁.shape).mp hp))
      hok₂ h₁ (hRs.mono hb.2) (hs.readsLaid hl h hb)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)
  | env _ _ => exact fun h _ _ _ _ _ => h.elim
  | mark _ _ _ _ _ _ ih =>
    intro Rs K hseq hX hok h hRs hl
    obtain ⟨hm, hseq'⟩ := hseq
    obtain ⟨hq, hok₂⟩ := hok
    have hf₁ : GlobalFrame ext L resv _ _ _ _ := hl.globalFrame_markMt hm
    obtain ⟨M, R₁, -, -, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    obtain ⟨hf, hall⟩ := ih hseq' (fun x hx hp => hX x hx ((GlobalProtected.of_shape hf₁.shape).mp hp))
      hok₂ h₁ ((hRs.mono (StepBack.markMt (G := G₀) hm).2).append hU₁) (hl.markMt hm)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)
  | refSwap hs _ ih =>
    intro Rs K hseq hX hok h hRs hl
    obtain ⟨hxD, hcl, hok₂⟩ := hok
    have hf₁ := hs.globalFrame hl (hX _ List.mem_cons_self)
    obtain ⟨h₁, hb⟩ := h.refSwap hs hxD (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact (hcl e he).1
      · rw [hRs.src he]; simp) hG₀
    obtain ⟨hf, hall⟩ := ih hseq
      (fun x hx hp => hX x (List.mem_cons_of_mem _ hx) ((GlobalProtected.of_shape hf₁.shape).mp hp))
      hok₂ h₁ (hRs.mono hb.2) (hl.refSwap hs hb)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)

end Run

/-! ## Application -/

section ApplyFrame

variable {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
  {D : List Nat} {resv : List (Nat × Nat)}

/-- A frame between views with the same heap and blocks as the targets. -/
theorem HeapFrame.congr_view {P : Nat → Prop} {V V₁ V₂ : AllocView} {rd rd' : ByteReader}
    (hh : V₂.heap = V₁.heap) (hb : V₂.blocks = V₁.blocks) (h : HeapFrame P resv V rd V₁ rd') :
    HeapFrame P resv V rd V₂ rd' :=
  ⟨fun c hc => by unfold SameShape; rw [hh]; exact h.shape c hc, h.bytes,
    fun c n hc hn => by rw [hb]; exact h.blocks c n hc hn,
    fun c o hc ho ht => h.tracked c o hc (by rw [← hh]; exact ho) ht⟩

/-- **A fresh object** (`AllocView.addObj`, written within its fresh
block) keeps the frame on live objects. -/
theorem HeapFrame.addObj {P : Nat → Prop} {V : AllocView} {rd rd₁ : ByteReader} {r : Nat}
    {o : Obj} (hres : ∀ b ∈ resv, b ∈ V.pending) (hne : ∀ c, P c → c ≠ r)
    (hfr : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent) :
    HeapFrame P resv V rd (V.addObj r o) rd₁ :=
  ⟨fun c hc => by simp [SameShape, AllocView.addObj, LeanHeap.set, hne c hc],
    fun x hx => hw x (hx.fresh_apart hres hfr.2.2.2), fun c n _ hn => List.mem_cons_of_mem _ hn,
    fun c o' hc ho' ht => ⟨o', by
      simpa only [AllocView.addObj, LeanHeap.set, hne c hc, ite_false] using ho', ht⟩⟩

/-- **Increments, then a drop that exhausts none of the objects of `P`**
(a shared closure's release) keep the frame on them. -/
theorem HeapFrame.incDec {P X : Nat → Prop} {ws : List Nat} {f : Nat} {V V₁ V₂ : AllocView}
    {rd rd₁ rd₂ : ByteReader} (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hlive : ∀ c, P c → (V.heap c).isSome) (hnE : ∀ c, P c → ¬ DropExhausts V.heap f c)
    (hi : IncEach ws V rd V₂ rd₂) (hd : DecRef f V₂ rd₂ (.ok (V₁, rd₁))) :
    HeapFrame P resv V rd V₁ rd₁ := by
  have h₁ : HeapFrame P resv V rd V₂ rd₂ := IncEach.heapFrame hV hres hrange hi
  have hV₂ := hV.incEach hi
  have hp₂ := hi.pending
  have hsh := IncEach.sameShape hi
  refine h₁.trans (DecRef.heapFrame hV₂ (fun b hb => by rw [hp₂]; exact hres b hb)
    (fun c hc => ?_) (fun c hc hE => ?_) hd)
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hlive c hc)
    obtain ⟨o', ho', -⟩ := (hsh c).extent' ho
    rw [ho']; rfl
  · obtain ⟨rfl, -, -⟩ := hi
    exact hnE c hc (DropExhausts.of_incEach (ws := ws) hrange hE)

/-- **A release** (`ReleaseClosure`) keeps the frame on live objects that
neither its free of an exclusive closure nor its drop of a shared one
touches. -/
theorem ReleaseClosure.heapFrame {P X : Nat → Prop} {f : Nat} {V V₁ : AllocView}
    {rd rd₁ : ByteReader} (hV : V.LaidOff A X rd) (hres : ∀ b ∈ resv, b ∈ V.pending)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hlive : ∀ c, P c → (V.heap c).isSome) (hnE : ∀ c, P c → ¬ DropExhausts V.heap f c)
    (hnf : ∀ o, V.heap f = some o → o.1.rc = 1 → ¬ P f)
    (hr : ReleaseClosure f V rd V₁ rd₁) : HeapFrame P resv V rd V₁ rd₁ := by
  obtain ⟨hdr, fn, ar, fixed, ho, hr⟩ := hr
  split at hr
  · next h1 => exact FreeObject.heapFrame hV hres (hnf _ ho h1) hr
  · obtain ⟨V₂, rd₂, hi, hd⟩ := hr
    exact HeapFrame.incDec hV hres hrange hlive hnE hi hd

/-- **What a call's state holds touches no protected object**, from the
premise: a protected object is live, a drop of a reference the state
holds exhausts none (`GlobalCount.protected_not_exhausts`), and the
referenced object, at count 1, is not protected
(`CallGlobal.not_protected`). -/
theorem CallGlobal.protectedOK {s : CallState} (h : CallGlobal ext L D s K)
    (hR : CallReads R B L D s) (hB : ∀ q, B q ≤ ext q) {a : Nat}
    (ha : 0 < s.held a) :
    (∀ c, GlobalProtected ext L s.view.heap c → (s.view.heap c).isSome) ∧
      (∀ c, GlobalProtected ext L s.view.heap c → ¬ DropExhausts s.view.heap a c) ∧
      (∀ o, s.view.heap a = some o → o.1.rc = 1 → ¬ GlobalProtected ext L s.view.heap a) := by
  have hs : ∀ y x, L.count (.stale y x) = (L ++ K).count (.stale y x) := fun y x =>
    (count_stale_append h.skips y x).symm
  refine ⟨fun c hc => GlobalProtected.live h.inv.1 (fun q => Nat.le_add_right _ _) (hc.congr hs),
    fun c hc => (h.inv.1.protected_not_exhausts (h.skips.dropLedgerOK (h.dropLedgerOK hB hR ha))
      (fun q => ?_) (hc.congr hs)).2,
    fun o ho h1 => h.not_protected ha ho h1 (h.exclusiveOK hB hR ha ho h1).1⟩
  show ext q + single a q ≤ ext q + s.held q
  by_cases e : q = a
  · subst e; simp only [single_self]; omega
  · rw [single_ne e]; omega

/-- **A drop of a reference a call's state holds keeps the frame**, the
drop's condition from the premise (`CallGlobal.dropLedgerOK`). -/
theorem CallGlobal.dropFrame {s : CallState} {X : Nat → Prop} {a : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : CallGlobal ext L D s K) (hR : CallReads R B L D s)
    (hB : ∀ q, B q ≤ ext q) (hX : s.view.LaidOff A X s.bytes)
    (hres : ∀ b ∈ resv, b ∈ s.view.pending) (ha : 0 < s.held a)
    (hd : DecRef a s.view s.bytes (.ok (V', rd'))) :
    GlobalFrame ext L resv s.view s.bytes V' rd' := by
  obtain ⟨hlive, hnE, -⟩ := h.protectedOK hR hB ha
  exact DecRef.heapFrame hX hres hlive hnE hd

/-- **`DecEach` of words a call's state holds keeps the frame**, each
drop's condition from the premise at the state it runs on
(`CallGlobal.drop`, `CallReads.next`). -/
theorem DecEach.globalFrame (hB : ∀ q, B q ≤ ext q) :
    ∀ {ws : List Nat} {s : CallState} {K : List InFlight} {X : Nat → Prop} {V' : AllocView}
      {rd' : ByteReader}, CallGlobal ext L D s K → CallReads R B L D s →
      s.view.LaidOff A X s.bytes → (∀ b ∈ resv, b ∈ s.view.pending) →
      (∀ c, argRefs ws c ≤ s.held c) → DecEach ws s.view s.bytes V' rd' →
      GlobalFrame ext L resv s.view s.bytes V' rd'
  | [], _, _, _, _, _, _, _, _, _, _, hd => by
    obtain ⟨rfl, rfl⟩ := hd; exact GlobalFrame.refl _ _ _ _ _
  | w :: ws, s, K, X, V', rd', hC, hR, hX, hres, hc, hd => by
    simp only [DecEach] at hd
    split at hd
    · next hw =>
      refine DecEach.globalFrame hB hC hR hX hres (fun c => ?_) hd
      have := hc c; rw [argRefs_cons] at this
      by_cases e : c = w
      · subst e; simp only [hw, not_true_eq_false, and_false, ite_false, Nat.add_zero] at this
        exact this
      · simp only [e, false_and, ite_false, Nat.add_zero] at this; exact this
    · next hw =>
      obtain ⟨V₁, rd₁, hdr, hrest⟩ := hd
      have ha : 0 < s.held w := by
        have := hc w; rw [argRefs_cons] at this; simp [hw] at this; omega
      obtain ⟨K₂, -, hC₁, hb⟩ := hC.drop (G := R) ha (hC.dropLedgerOK hB hR ha) hdr
      have hR₁ := CallReads.next hC hB hR hb (StepKeeps.of_decRef hdr ha)
      have hf := hC.dropFrame hR hB hX hres ha hdr
      have hp := hdr.pending
      refine hf.trans (DecEach.globalFrame hB hC₁ hR₁ (hX.drop hdr)
        (fun b hb => by show b ∈ V₁.pending; rw [hp]; exact hres b hb) (fun c => ?_) hrest)
      have := hc c; rw [argRefs_cons] at this
      show argRefs ws c ≤ s.held c - if c = w then 1 else 0
      by_cases e : c = w
      · subst e; simp only [hw, not_false_eq_true, and_self, ite_true] at this ⊢; omega
      · simp only [e, false_and, ite_false, Nat.add_zero, Nat.sub_zero] at this ⊢; exact this

/-- **A release from an application's state keeps the frame**
(`ReleaseClosure`, the saturated arm and `lean_apply_m`'s): the closure
is one the state holds (`CallGlobal.protectedOK`). -/
theorem ReleaseClosure.globalFrame {f : Nat} {args : List Nat} {V V₁ : AllocView}
    {rd rd₁ : ByteReader} (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hr : ReleaseClosure f V rd V₁ rd₁) : GlobalFrame ext L resv V rd V₁ rd₁ := by
  obtain ⟨X, hX⟩ := hW.laidOff
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  obtain ⟨hlive, hnE, hnf⟩ := hC.protectedOK hR hB hf
  exact ReleaseClosure.heapFrame hX (fun b hb => (hW.reserved b hb).1)
    (fun c o h => (hC.objs c o h).1) hlive hnE hnf hr

/-- **`fix_args` from an application's state keeps the frame**: the
fresh closure is apart from everything (`HeapFrame.addObj`), and its
release, at the view with it, exhausts no protected object, since what
it could exhaust it could at the view before (`dropExhausts_set_fresh`). -/
theorem FixArgs.globalFrame {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) : GlobalFrame ext L resv V rd V' rd' := by
  obtain ⟨X, hX⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  obtain ⟨hlive, hnE, hnf⟩ := hC.protectedOK hR hB hf
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  have hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent := fun c o h => (hW.ok h).2
  obtain ⟨hdr, fn, ar, fixed, ho, hfr, rd₁, hw, hobj, hrel⟩ := h
  have hrn : V.heap r = none := hfr.heap_none hext
  have hrf : f ≠ r := fun e => by rw [e, hrn] at ho; cases ho
  have hne : ∀ c, GlobalProtected ext L V.heap c → c ≠ r := fun c hc e => by
    have := hlive c hc; simp only [CallState.entry] at this; rw [e, hrn] at this; cases this
  let obj := fixArgsObj fn ar (fixed ++ args)
  have hrange₁ : ∀ c o, (V.addObj r obj).heap c = some o → RcRange o.1.rc :=
    LeanHeap.set_rcRange hrange (by simp only [obj, fixArgsObj]; exact ⟨by decide, by decide⟩)
  have hex : ∀ c oc, DropExhausts V.heap f c → V.heap c = some oc → r ∉ oc.2.refs :=
    fun c oc hE hoc hm => by
      have hc : (CallState.entry (f :: args) V rd).Reads R c :=
        Reachable.mono_roots (fun q e => .inl (by subst e; exact hf)) hE.reachable
      obtain ⟨-, ow, how, -⟩ := hC.refs_live_reads hG hR hc hoc r hm
      have how : V.heap r = some ow := how
      rw [hrn] at how; cases how
  refine HeapFrame.trans (HeapFrame.addObj hres hne hfr hw)
    (ReleaseClosure.heapFrame (hX.addObj hfr hw hobj).1 hres hrange₁ (fun c hc => ?_)
      (fun c hc hE => hnE c hc
        (dropExhausts_set_fresh (show obj.1.rc = 1 from rfl) hrf hex hE).2)
      (fun o ho' h1 => ?_) hrel)
  · simp only [AllocView.addObj, LeanHeap.set, hne c hc, ite_false]; exact hlive c hc
  · simp only [AllocView.addObj, LeanHeap.set, hrf, ite_false] at ho'
    exact hnf o ho' h1

/-- **A closure's code's return keeps the frame for the references
outside it**, from an application's state on `l ++ rest`: those outside
the application and its tokens of `rest`, which it keeps over the call
(`CallPost.globalFrame_reads`), so that what an over-application's
remaining arguments reach is kept for the next application. -/
theorem CodeCall.globalFrame_rest {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)) :
    GlobalFrame (fun q => ext q + argRefs rest q) L resv V₀ rd₀ V₂ rd₂ := by
  have hW' : (CallState.entry l V₀ rd₀).ReadsLaid A (fun q => R q ∨ 0 < argRefs rest q) resv :=
    hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb
  obtain ⟨io, -, hcp⟩ := CodeCall.post_events hW hsub hL hpost hG hB hC hR
  have hR' : CallReads (fun q => R q ∨ 0 < argRefs rest q) B L D (CallState.entry l V₀ rd₀) :=
    CallReads.of_roots (t := CallState.entry l V₀ rd₀) hR rfl fun q hq => by
      show 0 < argRefs (l ++ rest) q ∨ R q
      rw [argRefs_append]
      rcases hq with hq | hq | hq
      · exact .inl (by have : 0 < argRefs l q := hq; omega)
      · exact .inr hq
      · exact .inl (by omega)
  exact SCallPost.globalFrame_reads (R := fun q => R q ∨ 0 < argRefs rest q)
    (ext := fun q => ext q + argRefs rest q) (fun q hq => .inl (hsub q hq))
    (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hR' hC.frame_out hW' hcp

/-- **A closure's code's return keeps the frame**, from an application's
state on `l ++ rest` (`CodeCall.globalFrame_rest`, for fewer references
outside). -/
theorem CodeCall.globalFrame {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)) :
    GlobalFrame ext L resv V₀ rd₀ V₂ rd₂ :=
  (CodeCall.globalFrame_rest hW hsub hL hpost hG hB hC hR).mono
    (fun q h => by show 0 < ext q + argRefs rest q; omega) fun _ h => h

/-- **An over-application's first call keeps the frame**, in either arm
(`OverCall`, the code's run, `OverReturn`): `lean_apply_m`'s release
(`ReleaseClosure.globalFrame`); `apply_oversat`'s retirement of an
exclusive closure, which is not protected, and the free of its retired
block after the call, a pending block not reserved by the caller; or the
increments of a shared closure's fixed arguments and its drop after the
call, the drop's condition from the premise at the return. -/
theorem OverCall.globalFrame {rf : Bool} {f g n k : Nat} {args : List Nat}
    {V V₀ V₂ V₃ : AllocView} {rd rd₀ rd₂ rd₃ : ByteReader} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {spec : CodeSpec}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsub : ∀ q, spec.globals q → R q)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀)
    (hL : (∀ c, (CallState.entry (fixed ++ args.take k) V₀ rd₀).Reads spec.globals c →
        V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs (fixed ++ args.take k) c ≤ 1) →
      (CallState.entry (fixed ++ args.take k) V₀ rd₀).ReadsLaid A spec.globals [] →
      spec.Legal E (fixed ++ args.take k) V₀ rd₀)
    (hpost : spec.Post (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hret : OverReturn rf f hdr n rd₀ V₂ rd₂ V₃ rd₃) :
    GlobalFrame ext L resv V rd V₃ rd₃ := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨X, hX⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hc₀ := hcall
  have hr₀ := hret
  cases rf with
  | true =>
    simp only [OverCall, ite_true] at hcall
    simp only [OverReturn, ite_true] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hf₁ := ReleaseClosure.globalFrame hB hW hp hC hR hcall
    obtain ⟨K₁, hC₀, hR₀, hW₀⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR hcall
    rw [hsplit] at hC₀ hR₀ hW₀
    exact hf₁.trans (CodeCall.globalFrame hW₀ hsub hL hpost hG hB hC₀ hR₀)
  | false =>
    simp only [OverCall, OverReturn, Bool.false_eq_true, ite_false] at hcall hret
    by_cases h1 : hdr.rc = 1
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨rfl, rfl, hn, hnot, hC₀, hR₀, hW₀⟩ :=
        OverCall.entry_retire (k := k) hG hB hW hp ho hC hR h1 hc₀
      obtain ⟨-, -, hnf⟩ := hC.protectedOK hR hB hf
      have hfree : FreeObject f V rd₀ (.ok (V.freeObj f, rd₀)) := ⟨_, n, ho, hn, rfl, fun _ _ => rfl⟩
      have hf₁ : GlobalFrame ext L resv V rd₀ (V.retire f n) rd₀ :=
        HeapFrame.congr_view (V₁ := V.freeObj f) rfl rfl
          (FreeObject.heapFrame hX hres (hnf _ ho h1) hfree)
      have hf₂ := CodeCall.globalFrame hW₀ hsub hL hpost hG hB hC₀ hR₀
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hW₂, -⟩ := CodeCall.globalInv_events hW₀ hsub hL hpost hG hB hC₀ hR₀
      obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
      obtain ⟨hmem, -, rfl, hw⟩ := hret
      have hne : (f, n) ∉ resv := fun hm => hnot (hres _ hm)
      exact hf₁.trans (hf₂.trans (HeapFrame.writePending hX₂ (fun b hb => (hW₂.reserved b hb).1)
        hmem hne (Nat.le_refl _) (Nat.le_refl _) hw rfl rfl))
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨hi, L₃, hC₀, hR₀, hW₀⟩ := OverCall.entry_shared (k := k) hG hB hW hp ho hC hR h1 hc₀
      have hf₁ : GlobalFrame ext L resv V rd V₀ rd₀ := IncEach.heapFrame hX hres hrange hi
      have hf₂ := CodeCall.globalFrame hW₀ hsub hL hpost hG hB hC₀ hR₀
      obtain ⟨-, -, R₂, K₂, -, -, -, hC₂, hU₂, -, hR₂, hW₂, -⟩ :=
        CodeCall.globalInv_events hW₀ hsub hL hpost hG hB hC₀ hR₀
      obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
      have hf₂' : 0 < argRefs (g :: f :: args.drop k) f := argRefs_pos (by simp) hp
      exact hf₁.trans (hf₂.trans ((hC₂.dropFrame hR₂ hB hX₂ (fun b hb => (hW₂.reserved b hb).1)
        hf₂' hret).congr (count_stale_resets hU₂)))

/-- **Application keeps the caller's part** (`GlobalFrame`): every return
of an application, through each arm of `apply.cpp` and at every depth of
over-application, from a state over the invariant on the closure and
the arguments (`CallGlobal`) with the premise (`CallReads`) and the
layout of what it reads (`CallState.ReadsLaid`), every callee legal at
the layout of its entry, keeps the frame on what the references outside
the application (`ext`) reach through owning edges, over any ledger `L`. -/
theorem ApplyAux.globalFrame_ledger {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) :
    ∀ (fuel : Nat) {L : List InFlight} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → (CallState.entry (f :: args) V rd).ReadsLaid A R resv →
      CallGlobal ext L D (CallState.entry (f :: args) V rd) K →
      CallReads R B L D (CallState.entry (f :: args) V rd) →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      GlobalFrame ext L resv V rd V' rd'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, L, f, r, args, V, V', rd, rd', K, hargs, hW, hC, hR, h => by
    by_cases hp : IsScalar f
    · simp only [ApplyAux, hp, ite_true] at h
      obtain ⟨rfl, hd⟩ := h
      obtain ⟨X, hX⟩ := hW.laidOff
      exact DecEach.globalFrame hB hC hR hX (fun b hb => (hW.reserved b hb).1)
        (fun c => by show argRefs args c ≤ argRefs (_ :: args) c; rw [argRefs_cons_scalar hp]; exact Nat.le_refl _) hd
    · simp only [ApplyAux, hp, ite_false] at h
      obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
      have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
      have hfix : ∀ w ∈ fixed, w < addrSpace := fun w hw =>
        (hW.objAt (.root (.inl hf)) ho).2.1.2.2.2.2.2.1 w (by simpa [ObjBody.fields] using hw)
      have hfa : ∀ k, ∀ w ∈ fixed ++ args.take k, w < addrSpace := fun k w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hfix w hw
        · exact hargs w (List.mem_of_mem_take hw)
      split at h
      · exact FixArgs.globalFrame hG hB hW hp hC hR h
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        have hf₁ := ReleaseClosure.globalFrame hB hW hp hC hR hrel
        obtain ⟨K₁, hC₁, hR₁, hW₁⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR hrel
        exact hf₁.trans (CodeCall.globalFrame (l := fixed ++ args) (rest := [])
          (by rw [List.append_nil]; exact hW₁) (hSG fn spec hs)
          (fun hl hu hE => hS fn spec hs _ _ _ (fun w hw => by
            rcases List.mem_append.mp hw with hw | hw
            · exact hfix w hw
            · exact hargs w hw) hl hu hE hpre) hpost hG hB
          (by rw [List.append_nil]; exact hC₁) (by rw [List.append_nil]; exact hR₁))
      · obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        have hL := fun hl hu hE => hS fn spec hs _ _ _ (hfa _) hl hu hE hpre
        have hf₁ := OverCall.globalFrame hG hB hW hp ho hC hR (hSG fn spec hs) hcall hL hpost hret
        obtain ⟨-, R₁, K₁, hF₁, -, hC₃, hR₃, hW₃, -⟩ := OverCall.callGlobal_events hG hB hW hp ho hC hR
          (hSG fn spec hs) hcall hL hpost hret
        exact hf₁.trans ((ApplyAux.globalFrame_ledger hS hpk hSG hG hB fuel
          (fun w hw => hargs w (List.mem_of_mem_drop hw)) hW₃ hC₃ hR₃ happ).congr
          (count_stale_resets hF₁))

/-- **Application keeps the caller's part** (`GlobalFrame`), at the
ledger `L` of the section (`ApplyAux.globalFrame_ledger`, its recursion
over any ledger, the over-application's next call running over the
ledger with the first call's resets). -/
theorem ApplyAux.globalFrame {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) :
    ∀ (fuel : Nat) {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → (CallState.entry (f :: args) V rd).ReadsLaid A R resv →
      CallGlobal ext L D (CallState.entry (f :: args) V rd) K →
      CallReads R B L D (CallState.entry (f :: args) V rd) →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      GlobalFrame ext L resv V rd V' rd' :=
  fun fuel => ApplyAux.globalFrame_ledger hS hpk hSG hG hB fuel

/-- **`Apply` keeps the caller's part**, from the invariant with the
closure's and the arguments' references among the threads', as in
`Apply.globalInv_events`: the frame on what the references outside the
application reach through owning edges, on the ledger before the
earlier skips (which record no `stale` entry). -/
theorem Apply.globalFrame {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) : GlobalFrame ext L resv V rd V' rd' :=
  ApplyAux.globalFrame hS hpk hSG hG hB _ hargs hW (CallGlobal.entry_laid hW h hK hrange) hR hap.2

end ApplyFrame

/-! ## Forcing a thunk -/

/-- **The objects the caller keeps across forcing the thunk `t`**: what
the references outside reach through owning edges, neither from `t` nor
through it. The forcing writes `t`'s slots and hands its closure to the
application, which may free what only the closure reaches. -/
def GlobalProtectedOff (t : Nat) (ext : Nat → Nat) (L : List InFlight) (H : LeanHeap) :
    Nat → Prop :=
  OwnedReach H L (· ≠ t) (fun q => 0 < ext q ∧ q ≠ t)

theorem GlobalProtectedOffCut.globalProtectedOff {X : Nat → Prop} {ext : Nat → Nat}
    {L : List InFlight} {t : Nat} {H : LeanHeap} {c : Nat}
    (h : GlobalProtectedOffCut X t ext L H c) : GlobalProtectedOff t ext L H c :=
  OwnedReachOff.ownedReach h

theorem globalProtectedOffCut_bot {ext : Nat → Nat} {L : List InFlight} {t : Nat} {H : LeanHeap}
    {c : Nat} :
    GlobalProtectedOffCut (fun _ => False) t ext L H c ↔ GlobalProtectedOff t ext L H c :=
  ownedReachOff_bot

section ForceFrame

variable {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
  {D : List Nat} {resv : List (Nat × Nat)}

theorem GlobalProtectedOff.ne {t : Nat} {H : LeanHeap} {c : Nat}
    (h : GlobalProtectedOff t ext L H c) : c ≠ t := by
  cases h with
  | root h => exact h.2
  | edge _ _ _ h => exact h

/-- The objects kept across the forcing are protected. -/
theorem GlobalProtectedOff.protected {t : Nat} {H : LeanHeap} {c : Nat}
    (h : GlobalProtectedOff t ext L H c) : GlobalProtected ext L H c := by
  induction h with
  | root h => exact .root h.1
  | edge _ ho hlt _ ih => exact .edge ih ho hlt trivial

/-- **And in a heap that differs from `H` only at `t`**, at the cleared
thunk say. -/
theorem GlobalProtectedOff.protected_of {t : Nat} {H H' : LeanHeap}
    (hH : ∀ y, y ≠ t → H' y = H y) {c : Nat} (h : GlobalProtectedOff t ext L H c) :
    GlobalProtected ext L H' c := by
  induction h with
  | root h => exact .root h.1
  | @edge y x o hy ho hlt _ ih =>
    exact .edge ih (by rw [hH y (GlobalProtectedOff.ne hy)]; exact ho) hlt trivial

/-- **Setting a thunk's slots** (`AllocView.setThunk`), writing within it,
keeps the frame on objects other than the thunk. -/
theorem HeapFrame.setThunk {P X : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    {t q m size v c : Nat} {hdr : ObjHdr} {ot : Obj} (hV : V.LaidOff A X rd)
    (hres : ∀ b ∈ resv, b ∈ V.pending) (hnt : ¬ P t) (ht : V.heap t = some ot)
    (hq : t ≤ q) (hm : q + m ≤ t + ot.extent) (hw : WritesOnly rd rd' q m) :
    HeapFrame P resv V rd (V.setThunk t hdr size v c) rd' := by
  have hne : ∀ c, P c → c ≠ t := fun c hc e => hnt (e ▸ hc)
  exact ⟨fun c hc => by simp [SameShape, AllocView.setThunk, LeanHeap.set, hne c hc],
    fun x hx => hw x (by rcases hx.obj_apart hV hres ht hnt with h | h <;> omega),
    fun c n _ hn => hn,
    fun c o' hc ho' ht' => ⟨o', by
      simpa only [AllocView.setThunk, LeanHeap.set, hne c hc, ite_false] using ho', ht'⟩⟩

/-- **Forcing a thunk keeps the caller's part off the thunk**
(`ThunkForce`), from the state of `ThunkForce.callGlobal_events`: the frame on
what the references outside reach through owning edges, neither from `t`
nor through it (`GlobalProtectedOff`). Clearing the closure slot writes
only `t`; the application, on the cleared view, keeps the frame on what
the references outside reach there (`ApplyAux.globalFrame`), which
includes these objects (`GlobalProtectedOff.protected_of`); and the
value stored writes only `t`. -/
theorem ThunkForce.globalFrame {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  have htR : (CallState.entry [] V rd).Reads R t := .root (.inr hRt)
  have hcA : c < addrSpace :=
    (hW.objAt htR ht).2.1.2.2.2.2.2.1 c (by simp [ObjBody.fields])
  have hsz : size = 24 := (hW.objAt htR ht).2.1.2.2.2.2.2.2.2.2.1
  have hargs : ∀ w ∈ [box 0], w < addrSpace := fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega
  obtain ⟨X, hX⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hnt : ¬ GlobalProtectedOff t ext L V.heap t := fun h => h.ne rfl
  obtain ⟨hC₁, hR₁, hW₁⟩ := ThunkForce.cleared hG hW hRt hC hR ht hc0 (hoff _ _ _ ht) hw1 hz1
  have hf₁ : HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd
      (V.setThunk t hdr size 0 0) rd₁ :=
    HeapFrame.setThunk hX hres hnt ht (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw1
  have hf₂ := ApplyAux.globalFrame hS hpk hSG hG hB _ hargs hW₁ hC₁ hR₁ happ.2
  have hsub : ∀ q, GlobalProtectedOff t ext L V.heap q →
      GlobalProtected ext L (V.setThunk t hdr size 0 0).heap q :=
    fun q hq => hq.protected_of (fun y hy => by
      simp [AllocView.setThunk, LeanHeap.set, hy]) 
  have hf₂' := HeapFrame.mono (resv := resv) hsub (fun _ h => h) hf₂
  obtain ⟨-, -, -, -, -, -, -, hW₂, -⟩ := ApplyAux.callGlobal_events hS hpk hSG hG hB _ hargs hW₁ hC₁ hR₁ happ.2
  obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
  have hf₃ : HeapFrame (GlobalProtectedOff t ext L V.heap) resv V₂ rd₂
      (V₂.setThunk t hdr₂ size r 0) rd' :=
    HeapFrame.setThunk hX₂ (fun b hb => (hW₂.reserved b hb).1) hnt ht2 (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw2
  exact hf₁.trans (hf₂'.trans hf₃)

/-- **`lean_thunk_get` keeps the caller's part off the thunk**: a forced
thunk's value is read with no effect; an unforced one is forced
(`ThunkForce.globalFrame`). -/
theorem ThunkGetAny.globalFrame {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  by_cases hv : v = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    exact ThunkForce.globalFrame hS hpk hSG hG hB hW hRt hC hR hoff h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨-, -, -, -, -, rfl, rfl⟩ := h
    exact HeapFrame.refl _ _ _ _

/-- **`lean_thunk_get_own` keeps the caller's part off the thunk**:
`lean_thunk_get` (`ThunkGetAny.globalFrame`), then `lean_inc` of the
value, which writes only its count. -/
theorem ThunkGetOwn.globalFrame {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  have hf₁ := ThunkGetAny.globalFrame hS hpk hSG hG hB hW hRt hC hR hoff hget
  obtain ⟨R₂, K₂, -, -, hC₁, -, hW₁, -⟩ := ThunkGetAny.callGlobal_events hS hpk hSG hG hB hW hRt hC hR hoff hget
  refine hf₁.trans ?_
  by_cases hs : IsScalar r
  · simp only [Inc, hs, ite_true] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    exact HeapFrame.refl _ _ _ _
  · simp only [Inc, hs, ite_false] at hinc
    obtain ⟨X₁, hX₁⟩ := hW₁.laidOff
    refine RcUpdate.heapFrame hX₁ (fun b hb => (hW₁.reserved b hb).1) hinc fun o ho ht => ?_
    cases hl : (rcKind o.1.rc).logical with
    | some _ => rfl
    | none => rw [incRefN_untracked (hC₁.objs _ o ho).1 hl] at ht; cases ht

/-- **`lean_thunk_get` of a forced thunk changes nothing**: its value is
read, so the whole frame holds, on any objects. -/
theorem ThunkGetAny.of_forced {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {hdr : ObjHdr} {size v c : Nat}
    (ht : V.heap t = some (hdr, .sealed .thunk size [v, c])) (hv : v ≠ 0)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) : V' = V ∧ rd' = rd := by
  obtain ⟨hdr', size', v', c', hth, h⟩ := h
  rw [ht] at hth
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.sealed.injEq, List.cons.injEq] at hth
  obtain ⟨rfl, -, rfl, rfl, -⟩ := hth
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
  obtain ⟨-, -, -, -, -, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- **`lean_thunk_get_own` of a forced thunk keeps the frame on any
objects** (in particular the whole caller's part, `GlobalFrame`, what
the thunk's value reaches included): the read changes nothing and the
increment writes only the value's count. -/
theorem ThunkGetOwn.heapFrame_forced {S : CodeSpecs} {P : Nat → Prop} {t r : Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {hdr : ObjHdr} {size v c : Nat}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (ht : V.heap t = some (hdr, .sealed .thunk size [v, c])) (hv : v ≠ 0)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) : HeapFrame P resv V rd V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨rfl, rfl⟩ := ThunkGetAny.of_forced ht hv hget
  by_cases hs : IsScalar r
  · simp only [Inc, hs, ite_true] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    exact HeapFrame.refl _ _ _ _
  · simp only [Inc, hs, ite_false] at hinc
    obtain ⟨X, hX⟩ := hW.laidOff
    refine RcUpdate.heapFrame hX (fun b hb => (hW.reserved b hb).1) hinc fun o ho ht => ?_
    cases hl : (rcKind o.1.rc).logical with
    | some _ => rfl
    | none => rw [incRefN_untracked (hC.objs _ o ho).1 hl] at ht; cases ht

/-! ### From the global invariant at entry -/

/-- **Forcing a thunk keeps the caller's part off it, from the global
invariant** (`ThunkForce.globalInv_events`'s premises): as
`ThunkForce.globalFrame`, the entry state built from the invariant. -/
theorem ThunkForce.globalFrame_inv {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hf : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' :=
  ThunkForce.globalFrame hS hpk hSG hG hB hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hf

/-- **`lean_thunk_get_own` keeps the caller's part off the thunk, from
the global invariant** (`ThunkGetOwn.globalInv_events`'s premises); a forced
thunk's keeps the whole frame (`ThunkGetOwn.heapFrame_forced`). -/
theorem ThunkGetOwn.globalFrame_inv {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' ∧
      ∀ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
        GlobalFrame ext L resv V rd V' rd' := by
  have hC : CallGlobal ext L D (CallState.entry [] V rd) K :=
    CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange
  exact ⟨ThunkGetOwn.globalFrame hS hpk hSG hG hB hW hRt hC hR hoff hg,
    fun _ _ _ _ ht hv => ThunkGetOwn.heapFrame_forced hW hC ht hv hg⟩

/-! ### With ref exchanges: the cut forms -/

theorem GlobalProtectedOffCut.ne {X : Nat → Prop} {t : Nat} {H : LeanHeap} {c : Nat}
    (h : GlobalProtectedOffCut X t ext L H c) : c ≠ t := by
  cases h with
  | root h => exact h.2
  | edge _ _ _ _ h => exact h

/-- The cut reach off `t` of a later heap is that of the earlier one, when
the earlier one's objects of it off the cut keep their shapes. -/
theorem GlobalProtectedOffCut.of_shape {X : Nat → Prop} {t : Nat} {H H' : LeanHeap}
    (hsh : ∀ c, GlobalProtectedOffCut X t ext L H c → ¬ X c → SameShape H H' c) {c : Nat} :
    GlobalProtectedOffCut X t ext L H' c ↔ GlobalProtectedOffCut X t ext L H c :=
  OwnedReachOff.of_shape hsh

/-- **The objects kept across the forcing, reached without passing the
cut, are kept with the cut in a heap that differs from `H` only at `t`**,
at the cleared thunk say (`GlobalProtectedOff.protected_of` with the
cut). -/
theorem GlobalProtectedOffCut.protectedCut_of {X : Nat → Prop} {t : Nat} {H H' : LeanHeap}
    (hH : ∀ y, y ≠ t → H' y = H y) {c : Nat} (h : GlobalProtectedOffCut X t ext L H c) :
    GlobalProtectedCut X ext L H' c := by
  induction h with
  | root h => exact .root h.1
  | @edge y x o hy hn ho hlt _ ih =>
    exact .edge ih hn (by rw [hH y (GlobalProtectedOffCut.ne hy)]; exact ho) hlt trivial

/-- **Forcing a thunk keeps a cut frame off the thunk, given the
application's** (the clear-and-set transport, `ThunkForce.globalFrame`
with the cut, the code call abstracted): clearing the closure slot and
storing the value each write only `t`, which the objects kept across the
forcing (`GlobalProtectedOffCut`) avoid; so the cut frame on them from
`V` to the cleared view carries to `V'` whenever the application, from
that frame, keeps it to its result (`happ`) and lays its result view
out with the reserved blocks pending. -/
theorem ThunkForce.heapFrameCut_of {S : CodeSpecs} {X : Nat → Prop} {t r : Nat}
    {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (happ : ∀ hdr size c rd₁ V₂ rd₂, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      Apply1 S E c (box 0) (V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)) →
      HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd
        (V.setThunk t hdr size 0 0) rd₁ →
      HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd V₂ rd₂ ∧
        (∃ X₂, V₂.LaidOff A X₂ rd₂) ∧ ∀ b ∈ resv, b ∈ V₂.pending)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, c, ht, -, rd₁, hw1, -, V₂, rd₂, hdr₂, happ₁, ht2, rfl, hw2, -⟩ := h
  have htR : (CallState.entry [] V rd).Reads R t := .root (.inr hRt)
  have hsz : size = 24 := (hW.objAt htR ht).2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨X₀, hX₀⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hnt : ¬ GlobalProtectedOffCut X t ext L V.heap t := fun h => h.ne rfl
  have hf₁ : HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd
      (V.setThunk t hdr size 0 0) rd₁ :=
    (HeapFrame.setThunk hX₀ hres hnt ht (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw1).cut (fun _ h => h) fun c o ho => (hX₀.1.ok ho).2
  obtain ⟨hf₂, ⟨X₂, hX₂⟩, hres₂⟩ := happ hdr size c rd₁ V₂ rd₂ ht happ₁ hf₁
  have hf₃ : HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V₂ rd₂
      (V₂.setThunk t hdr₂ size r 0) rd' :=
    (HeapFrame.setThunk hX₂ hres₂ hnt ht2 (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw2).cut (fun _ h => h) fun c o ho => (hX₂.1.ok ho).2
  exact hf₂.trans hf₃

end ForceFrame

/-! ## Representations kept -/

/-- **A local representation whose footprint is in a frame's objects
survives the transition.** -/
theorem HeapFrame.keeps_repr {α : Type} [LeanRepr α] [LeanRepr.Local α] {P : Nat → Prop}
    {resv : List (Nat × Nat)} {V V' : AllocView} {rd rd' : ByteReader}
    {w : Nat} {x : α} (hf : HeapFrame P resv V rd V' rd') (hfp : ∀ a, Footprint V.heap w a → P a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  LeanRepr.Local.frame (fun a ha => hf.shape a (hfp a ha)) hx

/-- **The footprint of a word the caller keeps is protected** when no
entry of the ledger discounts an edge of an object in it: its physical
edges are then owning (`Reachable.ownedReach`). -/
theorem Footprint.globalProtected {ext : Nat → Nat} {L : List InFlight} {H : LeanHeap} {w : Nat}
    (hw : ¬ IsScalar w → 0 < ext w) (hst : ∀ y, Footprint H w y → ∀ e ∈ L, e.src ≠ some y)
    {a : Nat} (ha : Footprint H w a) : GlobalProtected ext L H a := by
  have := Reachable.ownedReach (L := L) (fun y o x hy _ hm => by
      have h0 : L.count (.stale y x) = 0 :=
        List.count_eq_zero_of_not_mem fun hx => hst y hy _ hx rfl
      rw [h0]; exact List.count_pos_iff.mpr hm) ha
  exact OwnedReach.congr_stale (fun _ _ => rfl) (fun r ⟨hr, hns⟩ => hr ▸ hw (hr ▸ hns)) this

/-- **A representation the caller holds through a reference it keeps
survives a call over the global invariant** (`CallPost.keeps_repr`'s
global form), when the call's steps meet their ledger conditions and
the value's footprint is protected (`Footprint.globalProtected` gives
it when no entry discounts an edge of the footprint). -/
theorem CallPost.keeps_repr_global {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {G₀ R : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {P : CallPolicy} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {obs : CallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : RunLedgerOK G₀ L D (CallState.entry args V rd) obs.states)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : CallPost E G₀ P args V rd obs (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtected ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (h.globalFrame hG₀ hok h₀ hl) hfp hx

/-- `CallPost.keeps_repr_global` for a sequential call's observation as
events, its marks among its operations. -/
theorem SCallPost.keeps_repr_global {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {G₀ R : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {P : CallPolicy} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPost E G₀ P args V rd io (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtected ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (h.globalFrame hG₀ hok h₀ hl) hfp hx

/-- **The footprint of a word the caller keeps is kept across forcing
`t`** when it avoids `t` and no entry of the ledger discounts an edge of
an object in it. -/
theorem Footprint.globalProtectedOff {ext : Nat → Nat} {L : List InFlight} {H : LeanHeap}
    {w t : Nat} (hw : ¬ IsScalar w → 0 < ext w) (ht : ∀ y, Footprint H w y → y ≠ t)
    (hst : ∀ y, Footprint H w y → ∀ e ∈ L, e.src ≠ some y)
    {a : Nat} (ha : Footprint H w a) : GlobalProtectedOff t ext L H a := by
  have ha' := ha
  induction ha with
  | root hr => obtain ⟨rfl, hns⟩ := hr; exact .root ⟨hw hns, ht _ ha'⟩
  | @edge y x o hy ho hm ih =>
    have h0 : L.count (.stale y x) = 0 :=
      List.count_eq_zero_of_not_mem fun hx => hst y hy _ hx rfl
    exact .edge (ih hy) ho (by rw [h0]; exact List.count_pos_iff.mpr hm) (ht x ha')

/-- **A representation the caller holds through a reference it keeps
survives an application over the global invariant** (`Apply.globalFrame`),
when the value's footprint is protected. -/
theorem Apply.keeps_repr_global {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {f r w : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hap : Apply S E f args V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtected ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (Apply.globalFrame hS hpk hSG hG hB hargs hW h hK hrange hR hap) hfp hx

/-- **A representation the caller holds through a reference it keeps
survives forcing a thunk `t`** (`ThunkForce.globalFrame`), when the
value's footprint is kept across the forcing (`GlobalProtectedOff`;
`Footprint.globalProtectedOff` gives it when the footprint avoids `t`
and no entry discounts an edge of it). -/
theorem ThunkForce.keeps_repr_global {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (ThunkForce.globalFrame hS hpk hSG hG hB hW hRt hC hR hoff h) hfp hx

/-- **And `lean_thunk_get_own`** (`ThunkGetOwn.globalFrame`). -/
theorem ThunkGetOwn.keeps_repr_global {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (ThunkGetOwn.globalFrame hS hpk hSG hG hB hW hRt hC hR hoff h) hfp hx

/-! ## Sequential calls with ref exchanges (REFST-APPLY) -/

section RunX

variable {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
  {D : List Nat} {resv : List (Nat × Nat)}

/-- **A return of a sequential call with ref exchanges keeps the
caller's part** (`SCallPost.globalFrame`), each event under its
condition, when no ref it exchanges is one the caller keeps at its entry
(`IRun.globalFrameX`). -/
theorem SCallPostX.globalFrame {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ GlobalProtected ext L V.heap x) :
    GlobalFrame ext L resv V rd V' rd' := by
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := h
  exact (hrun.globalFrameX hG₀ hseq hX hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).1

/-- **And from the ledger premise at entry** (`SCallPost.globalFrame_reads`),
when moreover each exchange keeps every kept target kept
(`RefSwapKeepsKept`, `IRun.callGlobal_readsX`): an exchange cutting a
kept target's only kept path lets a later drop delete it, an object
the caller keeps (`RefSTApply.lean`). -/
theorem SCallPostX.globalFrame_reads {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads R B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ GlobalProtected ext L V.heap x)
    (hsw : CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry args V rd) io.events) :
    GlobalFrame ext L resv V rd V' rd' := by
  have h' := h
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := h'
  exact h.globalFrame hG₀ (hrun.callGlobal_readsX hG₀ hG hB hseq hsw hR (R := []) (by simpa using h₀)
    (UntrackedResets.nil _)).1 h₀ hl hX

/-- Every observed state of a sequential call with ref exchanges keeps
the caller's part as it was at entry (`SCallPost.globalFrame_trace`),
when no ref it exchanges is one the caller keeps there. -/
theorem SCallPostX.globalFrame_trace {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {io : ICallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io out)
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ GlobalProtected ext L V.heap x) :
    ∀ u ∈ CallEvent.states (CallState.entry args V rd) io.events,
      GlobalFrame ext L resv V rd u.view u.bytes := by
  obtain ⟨h, hseq, -⟩ := h
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ =>
    exact (hrun.globalFrameX hG₀ hseq hX hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).2
  | .abort, ⟨_, hrun, _⟩ =>
    exact (hrun.globalFrameX hG₀ hseq hX hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).2

/-- **A sequential call with ref exchanges ending in a failed mark keeps
the caller's part at the failure** (`SCallPost.globalFrame_markFailed`),
when no ref it exchanges is one the caller keeps at its entry. -/
theorem SCallPostX.globalFrame_markFailed {G₀ : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io .abort)
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ GlobalProtected ext L V.heap x)
    {w : Nat} {prior : List Nat} {n : Nat}
    {Vf : AllocView} {rdf : ByteReader} (he : io.ending = some (.markFailed w prior n Vf rdf)) :
    GlobalFrame ext L resv V rd Vf rdf := by
  obtain ⟨⟨t, hrun, e, he', -⟩, hseq, hend⟩ := h
  rw [he] at he'; cases he'
  have hm := hend _ he
  rw [hrun.after] at hm
  have hf := (hrun.globalFrameX hG₀ hseq hX hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).1
  have hlt := hrun.readsLaidX hG₀ hseq hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl
  exact hf.trans (hlt.globalFrame_markFailed hm)

/-- The objects of a state whose bytes lay out what it reads span their
headers. -/
theorem CallState.ReadsLaid.extent_ge {s : CallState} (hl : s.ReadsLaid A R resv) :
    ∀ c o, s.view.heap c = some o → 8 ≤ o.extent := fun c o h => by
  obtain ⟨X, hX⟩ := hl.laidOff
  exact (hX.1.ok h).2

/-- **An exchange keeps a cut frame on any objects `P`, when the cut
holds the ref if `P` does** (`RefSwapEffect.globalFrame` with the cut):
objects of `P` off the cut are not the ref and are unchanged;
the ref keeps its ref shape, its block and its header, whose bytes after
its count it rewrites with their own values (its encoding before and
after, the ref being one the call reads); only its extent is written,
which the other objects and the reserved blocks avoid. -/
theorem RefSwapEffect.heapFrameCut {G₀ : Nat → Prop} {X P : Nat → Prop} {s t : CallState}
    {k : RefOp} {x : Nat} (he : RefSwapEffect A G₀ k s x t) (hl : s.ReadsLaid A R resv)
    (hG₀ : ∀ g, G₀ g → R g) (hXx : P x → X x) :
    HeapFrameCut X P resv s.view s.bytes t.view t.bytes := by
  obtain ⟨X', hV⟩ := hl.laidOff
  have hres : ∀ b ∈ resv, b ∈ s.view.pending := fun b hb => (hl.reserved b hb).1
  obtain ⟨⟨hdr, body⟩, size, v, v', rd', hx, ho, hb, -, -, -, hw, ho', rfl⟩ := he
  simp only at hb; subst hb
  have hxR : s.Reads R x := Reachable.mono_roots (fun q hq => hq.imp id (hG₀ q)) hx
  have hold := (hl.objAt hxR ho).2.2.1
  have hnew := ho'.2.2.1
  have hH' : ∀ c, s.view.heap.set x (hdr, .sealed .ref size [v']) c =
      if c = x then some (hdr, .sealed .ref size [v']) else s.view.heap c := fun _ => rfl
  have hxe := (hV.1.ok ho).2
  refine ⟨fun c hc hn => ?_, fun c _ hXc => ?_, fun y hy => ?_, fun _ _ _ h => h,
    fun c o'' _ ho'' ht => ?_⟩
  · have hca : c ≠ x := fun e => by subst e; exact hn (hXx hc)
    unfold SameShape; simp [hH', hca]
  · by_cases hca : c = x
    · subst hca
      exact .inr ⟨hdr, hdr, size, v, v', ho, by simp [hH'], rfl, rfl⟩
    · exact .inl (by unfold SameShape; simp [hH', hca])
  · show rd' y = s.bytes y
    rcases hy with ⟨b, hb, h1, h2⟩ | ⟨c, o, hcP, hoc, hy⟩
    · refine hw y ?_
      rcases (hV.2.2.1 b (hres b hb)).2.2.1 x _ ho with h | h <;> omega
    · by_cases hca : c = x
      · subst hca
        rw [ho] at hoc; cases hoc
        rcases hy with ⟨hn, -, -⟩ | ⟨-, h1, h2⟩
        · exact absurd (hXx hcP) hn
        have hl8 : y - c < (hdrBytes hdr).length := by
          rw [(hdrBytes_offsets hdr).1]; simp only [Layout.hdrSize]; omega
        have e1 := hold (y - c) hl8
        have e2 := hnew (y - c) hl8
        have hy' : c + (y - c) = y := by omega
        rw [hy'] at e1 e2
        exact e2.trans e1.symm
      · have hc8 := (hV.1.ok hoc).2
        refine hw y ?_
        rcases hV.1.2.2 x c _ o ho hoc (Ne.symm hca) with h | h <;>
          rcases hy with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega
  · by_cases hca : c = x
    · subst hca
      dsimp only at ho''; rw [hH'] at ho''; simp only [ite_true, Option.some.injEq] at ho''
      subst ho''
      exact ⟨_, ho, ht⟩
    · dsimp only at ho''; rw [hH'] at ho''; simp only [hca, ite_false] at ho''
      exact ⟨o'', ho'', ht⟩


/-- **An exchange of a ref of the cut keeps the caller's part reached
without passing the cut** (`RefSwapEffect.heapFrameCut` on
`GlobalProtectedCut`). -/
theorem RefSwapEffect.globalFrame_cut {G₀ : Nat → Prop} {X : Nat → Prop} {s t : CallState}
    {k : RefOp} {x : Nat} (he : RefSwapEffect A G₀ k s x t) (hl : s.ReadsLaid A R resv)
    (hG₀ : ∀ g, G₀ g → R g) (hXx : X x) :
    GlobalFrameCut X ext L resv s.view s.bytes t.view t.bytes :=
  he.heapFrameCut hl hG₀ fun _ => hXx

/-- **Every state of a sequential run of events with ref exchanges keeps
the caller's part reached without passing an exchanged ref**
(`IRun.globalFrameX` with no premise on the refs), for a cut `X` holding
every ref the run exchanges: each operation and mark keeps the whole
caller's part at its state, of which the cut part is a part
(`GlobalFrame.cut`); each exchange by `RefSwapEffect.globalFrame_cut`. -/
theorem IRun.globalFrame_cut {G₀ : Nat → Prop} {X : Nat → Prop} {s t : CallState}
    {evs : List CallEvent} (hr : IRun E G₀ s evs t) (hG₀ : ∀ g, G₀ g → R g) :
    ∀ {Rs K : List InFlight}, CallEvent.SeqX s evs → (∀ x ∈ CallEvent.refs evs, X x) →
      EventLedgerOK G₀ L D s evs →
      CallGlobal ext (L ++ Rs) D s K → UntrackedResets s.view.heap Rs → s.ReadsLaid A R resv →
      GlobalFrameCut X ext L resv s.view s.bytes t.view t.bytes ∧
        ∀ u ∈ CallEvent.states s evs, GlobalFrameCut X ext L resv s.view s.bytes u.view u.bytes := by
  induction hr with
  | nil s => exact fun _ _ _ _ _ _ => ⟨GlobalFrameCut.refl _ _ _ _ _ _, fun _ h => nomatch h⟩
  | own hs _ ih =>
    intro Rs K hseq hX hok h hRs hl
    obtain ⟨hok₁, hok₂⟩ := hok
    have hf₁ : GlobalFrameCut X ext L resv _ _ _ _ :=
      ((hs.globalFrame (hok₁.resets hRs) h hl).congr (count_stale_resets hRs)).cut hl.extent_ge
    obtain ⟨K₁, -, h₁, hb⟩ := hs.callGlobal hG₀ (hok₁.resets hRs) h
    obtain ⟨hf, hall⟩ := ih hseq hX hok₂ h₁ (hRs.mono hb.2) (hs.readsLaid hl h hb)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)
  | env _ _ => exact fun h _ _ _ _ _ => h.elim
  | mark _ _ _ _ _ _ ih =>
    intro Rs K hseq hX hok h hRs hl
    obtain ⟨hm, hseq'⟩ := hseq
    obtain ⟨hq, hok₂⟩ := hok
    have hf₁ : GlobalFrameCut X ext L resv _ _ _ _ :=
      (hl.globalFrame_markMt (ext := ext) (L := L) hm).cut hl.extent_ge
    obtain ⟨M, R₁, -, -, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    obtain ⟨hf, hall⟩ := ih hseq' hX hok₂ h₁ ((hRs.mono (StepBack.markMt (G := G₀) hm).2).append hU₁)
      (hl.markMt hm)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)
  | refSwap hs _ ih =>
    intro Rs K hseq hX hok h hRs hl
    obtain ⟨hxD, hcl, hok₂⟩ := hok
    have hf₁ : GlobalFrameCut X ext L resv _ _ _ _ :=
      hs.globalFrame_cut hl hG₀ (hX _ List.mem_cons_self)
    obtain ⟨h₁, hb⟩ := h.refSwap hs hxD (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact (hcl e he).1
      · rw [hRs.src he]; simp) hG₀
    obtain ⟨hf, hall⟩ := ih hseq (fun x hx => hX x (List.mem_cons_of_mem _ hx))
      hok₂ h₁ (hRs.mono hb.2) (hl.refSwap hs hb)
    refine ⟨hf₁.trans hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf₁
    · exact hf₁.trans (hall u hu)

/-- **The swap lemma: a receiver in the image of a slice carried from an
earlier view is in the cut**, when the cut holds the slice's refs at that
view: the slice's objects off the cut kept their shapes, so a receiver
of it off the cut, a ref now, was a ref then (`IsRefAt`). -/
theorem RefSwapEffect.cut_of_frame {G₀ X P₀ : Nat → Prop} {H₀ : LeanHeap} {s t : CallState}
    {k : RefOp} {x : Nat} (he : RefSwapEffect A G₀ k s x t)
    (hsh : ∀ c, P₀ c → ¬ X c → SameShape H₀ s.view.heap c)
    (hX : ∀ x, P₀ x → IsRefAt H₀ x → X x) (hp : P₀ x) : X x :=
  Classical.byContradiction fun hn => by
    obtain ⟨o, size, v, v', rd', -, ho, hb, -⟩ := he
    obtain ⟨hd, bd⟩ := o
    simp only at hb; subst hb
    obtain ⟨hd₀, ho₀, -, -⟩ := SameShape.some (hsh x hp hn).symm ho
    exact hn (hX x hp ⟨hd₀, size, v, ho₀⟩)

/-- **The slice kept from an earlier view stays kept**: the objects the
caller kept at `H₀` reached without passing the cut are kept, by
references outside of which there are at least as many, on a ledger with
the same `stale` entries, at any heap where those off the cut kept their
shapes. -/
theorem GlobalProtectedCut.protected_of_shape {X : Nat → Prop} {ext₀ : Nat → Nat}
    {L₀ : List InFlight} {H₀ H : LeanHeap} (hext : ∀ q, 0 < ext₀ q → 0 < ext q)
    (hs : ∀ y x, L₀.count (.stale y x) = L.count (.stale y x))
    (hsh : ∀ c, GlobalProtectedCut X ext₀ L₀ H₀ c → ¬ X c → SameShape H₀ H c) {c : Nat}
    (h : GlobalProtectedCut X ext₀ L₀ H₀ c) : GlobalProtected ext L H c :=
  GlobalProtectedCut.globalProtected (X := X)
    (OwnedReachOff.congr_stale hs hext ((OwnedReachOff.of_shape hsh).mpr h))

/-- **A run keeps a cut frame carried from an earlier view** (the
fixed-entry cut induction): a slice `P₀` of objects at `V₀`, with the cut
frame from `V₀` to the run's start, stays framed through the run when
the run's frame keeps the slice at every heap that keeps its shapes off
the cut (`hprot`), and the cut holds every ref of the slice at `V₀`
(`hX`). The cut need not hold the run's other exchanged refs, ones a
nested call allocated after `V₀`, say: a ref the run exchanges that is
in the slice was a ref at `V₀`, since the slice off the cut kept its
shapes. Each operation and mark keeps the run's frame, which holds the
slice; each exchange by `RefSwapEffect.heapFrameCut`. -/
theorem IRun.globalFrame_cutFrom {G₀ : Nat → Prop} {X P₀ : Nat → Prop} {resv₀ : List (Nat × Nat)}
    {V₀ : AllocView} {rd₀ : ByteReader} {s t : CallState} {evs : List CallEvent}
    (hr : IRun E G₀ s evs t) (hG₀ : ∀ g, G₀ g → R g) (hres : ∀ b ∈ resv₀, b ∈ resv)
    (hprot : ∀ H, (∀ c, P₀ c → ¬ X c → SameShape V₀.heap H c) → ∀ c, P₀ c → GlobalProtected ext L H c)
    (hX : ∀ x, P₀ x → IsRefAt V₀.heap x → X x) :
    ∀ {Rs K : List InFlight}, CallEvent.SeqX s evs → EventLedgerOK G₀ L D s evs →
      CallGlobal ext (L ++ Rs) D s K → UntrackedResets s.view.heap Rs → s.ReadsLaid A R resv →
      HeapFrameCut X P₀ resv₀ V₀ rd₀ s.view s.bytes →
      HeapFrameCut X P₀ resv₀ V₀ rd₀ t.view t.bytes ∧
        ∀ u ∈ CallEvent.states s evs, HeapFrameCut X P₀ resv₀ V₀ rd₀ u.view u.bytes := by
  induction hr with
  | nil s => exact fun _ _ _ _ _ h => ⟨h, fun _ h => nomatch h⟩
  | own hs _ ih =>
    intro Rs K hseq hok h hRs hl hpre
    obtain ⟨hok₁, hok₂⟩ := hok
    have hf₀ := (hs.globalFrame (hok₁.resets hRs) h hl).congr (count_stale_resets hRs)
    have hf₁ : HeapFrameCut X P₀ resv₀ _ _ _ _ :=
      (HeapFrame.cut (P := P₀) (fun c hc => hprot _ hpre.shape c hc) hl.extent_ge hf₀).mono
        (fun _ h => h) hres
    obtain ⟨K₁, -, h₁, hb⟩ := hs.callGlobal hG₀ (hok₁.resets hRs) h
    obtain ⟨hf, hall⟩ := ih hseq hok₂ h₁ (hRs.mono hb.2) (hs.readsLaid hl h hb) (hpre.trans hf₁)
    refine ⟨hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hpre.trans hf₁
    · exact hall u hu
  | env _ _ => exact fun h _ _ _ _ _ => h.elim
  | mark _ _ _ _ _ _ ih =>
    intro Rs K hseq hok h hRs hl hpre
    obtain ⟨hm, hseq'⟩ := hseq
    obtain ⟨hq, hok₂⟩ := hok
    have hf₀ : GlobalFrame ext L resv _ _ _ _ := hl.globalFrame_markMt hm
    have hf₁ : HeapFrameCut X P₀ resv₀ _ _ _ _ :=
      (HeapFrame.cut (P := P₀) (fun c hc => hprot _ hpre.shape c hc) hl.extent_ge hf₀).mono
        (fun _ h => h) hres
    obtain ⟨M, R₁, -, -, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    obtain ⟨hf, hall⟩ := ih hseq' hok₂ h₁ ((hRs.mono (StepBack.markMt (G := G₀) hm).2).append hU₁)
      (hl.markMt hm) (hpre.trans hf₁)
    refine ⟨hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hpre.trans hf₁
    · exact hall u hu
  | @refSwap s₁ t₁ u₁ k x evs₁ hs _ ih =>
    intro Rs K hseq hok h hRs hl hpre
    obtain ⟨hxD, hcl, hok₂⟩ := hok
    have hxX : P₀ x → X x := fun hp => hs.cut_of_frame hpre.shape hX hp
    have hf₁ : HeapFrameCut X P₀ resv₀ _ _ _ _ :=
      (hs.heapFrameCut (P := P₀) (X := X) hl hG₀ hxX).mono (fun _ h => h) hres
    obtain ⟨h₁, hb⟩ := h.refSwap hs hxD (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact (hcl e he).1
      · rw [hRs.src he]; simp) hG₀
    obtain ⟨hf, hall⟩ := ih hseq hok₂ h₁ (hRs.mono hb.2) (hl.refSwap hs hb) (hpre.trans hf₁)
    refine ⟨hf, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hpre.trans hf₁
    · exact hall u hu

/-- **A run keeps the cut frame of the caller's references from an
earlier state** (the fixed-entry cut induction, `IRun.seqSummary_cut`
carried from `s₀`): with the cut frame from `s₀` to the run's start, the
run keeps it when the cut holds every ref the caller's references reach
at `s₀` without passing it (`hX`). The cut need not hold the run's other
exchanged refs: a ref the run exchanges that those references reach was
a ref at `s₀`, the objects they reach off the cut having kept their
shapes. -/
theorem IRun.seqSummary_cutFrom {F : CallFrame} {G : Nat → Prop} {X : Nat → Prop}
    {s₀ s t : CallState} {evs : List CallEvent} (h : IRun E G s evs t)
    (hX : ∀ x, ProtectedCut X F s₀.view.heap x → IsRefAt s₀.view.heap x → X x) :
    CallInv A F G s → CallEvent.SeqX s evs → StepFrameCut X F s₀ s →
      CallInv A F G t ∧ StepFrameCut X F s₀ t ∧
        ∀ u ∈ CallEvent.states s evs, CallInv A F G u ∧ StepFrameCut X F s₀ u := by
  induction h with
  | nil => exact fun hI _ hpre => ⟨hI, hpre, fun _ h => nomatch h⟩
  | own hst _ ih =>
    intro hI hs hpre
    obtain ⟨hI₂, hf₁⟩ := hst.inv hI
    have hc₁ := hpre.trans (hf₁.cut (X := X) hI.extent_ge)
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs hc₁
    refine ⟨hI₃, hf₂, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hI₂, hc₁⟩
    · exact hall u hu
  | env _ _ => exact fun _ hs => hs.elim
  | mark _ _ _ _ _ _ ih =>
    intro hI hs hpre
    obtain ⟨hm, hs'⟩ := hs
    obtain ⟨hI₂, hf₁⟩ := hI.markMt hm
    have hc₁ := hpre.trans (hf₁.cut (X := X) hI.extent_ge)
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs' hc₁
    refine ⟨hI₃, hf₂, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hI₂, hc₁⟩
    · exact hall u hu
  | @refSwap s₁ t₁ u₁ k x evs₁ hsw _ ih =>
    intro hI hs hpre
    have hxX : ProtectedCut X F s₁.view.heap x → X x := fun hp =>
      hsw.cut_of_frame hpre.shape hX ((ProtectedCut.of_shape hpre.shape).mp hp)
    have hI₂ := hI.refSwap_inv hsw
    have hc₁ := hpre.trans (hI.refSwap_cut_of hsw hxX)
    obtain ⟨hI₃, hf₂, hall⟩ := ih hI₂ hs hc₁
    refine ⟨hI₃, hf₂, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hI₂, hc₁⟩
    · exact hall u hu

/-- **A return of a sequential call with ref exchanges keeps the caller's
part reached without passing an exchanged ref** (`SCallPostX.globalFrame`
with the cut, no premise on the refs), each event under its condition. -/
theorem SCallPostX.globalFrame_cut {G₀ : Nat → Prop} {X : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, X x) : GlobalFrameCut X ext L resv V rd V' rd' := by
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := h
  exact (hrun.globalFrame_cut hG₀ hseq hX hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).1

/-- **And from the ledger premise at entry**, when each exchange keeps
every kept target kept: without that, an exchange cutting a kept
target's only kept path lets a later drop delete it, though it is a root
of the cut (`RefSTApply.lean`). -/
theorem SCallPostX.globalFrame_reads_cut {G₀ : Nat → Prop} {X : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hG₀ : ∀ g, G₀ g → R g) (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads R B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, X x)
    (hsw : CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry args V rd) io.events) :
    GlobalFrameCut X ext L resv V rd V' rd' := by
  have h' := h
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := h'
  exact h.globalFrame_cut hG₀ (hrun.callGlobal_readsX hG₀ hG hB hseq hsw hR (R := []) (by simpa using h₀)
    (UntrackedResets.nil _)).1 h₀ hl hX

/-- Every observed state of a sequential call with ref exchanges keeps
the caller's part reached without passing an exchanged ref. -/
theorem SCallPostX.globalFrame_trace_cut {G₀ : Nat → Prop} {X : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V : AllocView} {rd : ByteReader} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io out) (hX : ∀ x ∈ CallEvent.refs io.events, X x) :
    ∀ u ∈ CallEvent.states (CallState.entry args V rd) io.events,
      GlobalFrameCut X ext L resv V rd u.view u.bytes := by
  obtain ⟨h, hseq, -⟩ := h
  match out, h with
  | .ok _, ⟨_, _, _, hrun, _⟩ =>
    exact (hrun.globalFrame_cut hG₀ hseq hX hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).2
  | .abort, ⟨_, hrun, _⟩ =>
    exact (hrun.globalFrame_cut hG₀ hseq hX hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl).2

/-- A sequential call with ref exchanges ending in a failed mark keeps
the caller's part reached without passing an exchanged ref at the
failure. -/
theorem SCallPostX.globalFrame_markFailed_cut {G₀ : Nat → Prop} {X : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V : AllocView} {rd : ByteReader} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io .abort) (hX : ∀ x ∈ CallEvent.refs io.events, X x)
    {w : Nat} {prior : List Nat} {n : Nat}
    {Vf : AllocView} {rdf : ByteReader} (he : io.ending = some (.markFailed w prior n Vf rdf)) :
    GlobalFrameCut X ext L resv V rd Vf rdf := by
  obtain ⟨⟨t, hrun, e, he', -⟩, hseq, hend⟩ := h
  rw [he] at he'; cases he'
  have hm := hend _ he
  rw [hrun.after] at hm
  have hf := (hrun.globalFrame_cut hG₀ hseq hX hok (Rs := []) (by simpa using h₀)
    (UntrackedResets.nil _) hl).1
  have hlt := hrun.readsLaidX hG₀ hseq hok (Rs := []) (by simpa using h₀) (UntrackedResets.nil _) hl
  exact hf.trans ((hlt.globalFrame_markFailed (ext := ext) (L := L) hm).cut hlt.extent_ge)

end RunX

/-- `SCallPost.keeps_repr_global` with ref exchanges, none of a ref the
caller keeps at the call's entry (`SCallPostX.globalFrame`). -/
theorem SCallPostX.keeps_repr_global {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {G₀ R : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {P : CallPolicy} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io (.ok (r, V', rd')))
    (hX : ∀ x ∈ CallEvent.refs io.events, ¬ GlobalProtected ext L V.heap x)
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtected ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (h.globalFrame hG₀ hok h₀ hl hX) hfp hx

/-- A representation whose footprint lies in the cut part of a cut frame,
off the cut, survives it. -/
theorem HeapFrameCut.keeps_repr {α : Type} [LeanRepr α] [LeanRepr.Local α] {X P : Nat → Prop}
    {resv : List (Nat × Nat)} {V V' : AllocView} {rd rd' : ByteReader}
    {w : Nat} {x : α} (hf : HeapFrameCut X P resv V rd V' rd')
    (hfp : ∀ a, Footprint V.heap w a → P a ∧ ¬ X a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  LeanRepr.Local.frame (fun a ha => hf.shape a (hfp a ha).1 (hfp a ha).2) hx

/-- **A representation the caller holds survives a sequential call with
ref exchanges over the global invariant** (`SCallPostX.keeps_repr_global`
with no premise on the frame), when its footprint lies in the caller's
part reached without passing an exchanged ref, off the exchanged refs.
Meeting no exchanged ref is not enough: the footprint follows the heap's
edges, the kept part only owning ones; through a `stale` edge, a
footprint meeting no exchanged ref may hold what the call frees
(`StaleFoot.keeps_repr_needs_owning`,
`tests/LeanObjectModelTests/RefSTApply.lean`). -/
theorem SCallPostX.keeps_repr_global_cut {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {G₀ R : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {P : CallPolicy} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r w : Nat} {x : α} {io : ICallObs} (hG₀ : ∀ g, G₀ g → R g)
    (hok : EventLedgerOK G₀ L D (CallState.entry args V rd) io.events)
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : SCallPostX E G₀ P args V rd io (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a →
      GlobalProtectedCut (· ∈ CallEvent.refs io.events) ext L V.heap a ∧ a ∉ CallEvent.refs io.events)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrameCut.keeps_repr (h.globalFrame_cut hG₀ hok h₀ hl fun _ h => h) hfp hx

end LeanObjectModel
