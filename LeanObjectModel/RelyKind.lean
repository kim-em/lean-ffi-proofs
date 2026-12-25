/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelyBacked

/-!
# The other threads' steps keeping each object's kind (ASSUMED-KIND)

`EnvStepP.assumed` (RelySteps.lean) admits, for an object another thread
holds exclusively, any rewrite that keeps its count: nothing there binds
the body's kind, its layout or its header. An exclusive 24-byte
constructor can become a task of the same count
(tests/LeanObjectModelTests/RelyKind.lean, `ToTask.toTask_not_pk`), or a
completed task's result can be replaced (`TaskValue`). The runtime makes no
such rewrite of a live object, but for a `lean_box(0)` result filled
(`TaskLife`, `ThunkLife.fill`). This file states the variant of the other
threads' step that keeps each surviving object's kind, layout parameters
and lifecycle (`OtherStepPK`, trusted), with what it keeps
(`Obj.KindKept`, trusted). The merged definitions are unchanged.

Untrusted, proved here:
- an `OtherStepPK` step is an `OtherStepPB` one (`OtherStepPK.toPB`): an
  object keeping its kind keeps its extent and backing class, so the
  `assumed` case of `EnvStepP.backingKept_or_assumed` keeps backing;
- every `EnvStepP` step but an `assumed` one keeps kinds, but for an
  update's rewrite of an object that is not well formed
  (`EnvStepP.kindKept_or_assumed_or_malformed`); so every such step from a
  state whose update targets are well formed keeps kinds
  (`EnvStepP.kindKept_or_assumed`, its premise `GState.UpdateTargetsWF`).

**The runtime's in-place writes** (lean4 at v4.38.0-rc1, `lean.h`,
`object.cpp`, `io.cpp`, by field; `Obj.KindKept`'s evidence):
- `m_tag`: set at allocation (`lean_set_st_header`, lean.h:836;
  `lean_set_non_heap_header`, 851; `lean_set_task_header`,
  object.cpp:1231), and in place only by `lean_ctor_set_tag`
  (lean.h:907-910, `new_tag <= LeanMaxCtorTag`), which the compiler emits
  for a constructor's reuse and `setTag` (LCNF/EmitC.lean:621, 855;
  IR/EmitLLVM.lean:325, 1096) on a cell whose layout reuse matched (the
  same size, usize and ssize, LCNF/ResetReuse.lean:70-76);
- `m_other`: set at allocation (lean.h:837, 852; object.cpp:1232), and in
  place only by `lean_mark_linear_core` (lean.h:826-829, setting
  `LEAN_LINEAR_MARK_MASK`) of an array, a scalar array or a string
  (lean.h:1084-1087, 1287-1290, 1608-1611);
- `m_cs_sz`: set at allocation (lean.h:553, 840, 853; object.cpp:372,
  1233; mimalloc.cpp:39-51). `set_next` (object.cpp:317-327) packs a
  deletion worklist's next pointer over `m_rc` and `m_cs_sz` of a node,
  which is a deletion's write of bytes, not of a live object's header;
- `m_capacity`: set at allocation (lean.h:1051, 1262, 1583) or into a
  fresh copy (compact.cpp:275, 287, 325; sharecommon.cpp:210). Growth
  allocates a new object (`string_ensure_capacity`, object.cpp:1663-1676,
  deallocating the old; `lean_sarray_ensure_capacity`, 2273-2281; the
  array copies), and no live object is reallocated. An array's, a scalar
  array's and a string's size and a string's length change in place within
  the capacity (lean.h:1067, 1214, 1280, 1662-1663; object.cpp:1810-1811,
  2312, 2348, 2392, 2469), which `Obj.KindKept` leaves free;
- a closure's `m_fun`, `m_arity` and `m_num_fixed`: set at allocation
  (lean.h:1004-1006); `apply.cpp`'s exclusive paths copy the fixed
  arguments into a new closure or a stack buffer and free the old one.
  Loading a compacted region patches `m_fun` in place (compact.cpp:581-595)
  before the region is returned (module.cpp:627-639): a region appears
  after its relocation, as an assumed step's new objects. The fixed
  arguments are written after allocation (`lean_closure_set`, lean.h:1013),
  which `Obj.KindKept` leaves free, their count kept;
- a task's `m_value`: set at allocation (object.cpp:1240, 1250, 1390) and
  by `resolve_core` (960-961), from null to the result, once; and by
  `lean_runtime_deep_copy` (io.cpp:1717-1729), which allocates a completed
  task, and an evaluated thunk (1798-1805), at the placeholder
  `lean_box(0)` and then stores the copied result over it. The copy's
  intermediate states are excluded from the first version
  (ASSUMED-DEEPCOPY in STATUS.md): until it returns (1850) the copy is
  reachable by no other thread, but its objects are allocated and
  typed, and the copier stores their slots over `lean_box(0)`
  placeholders (1729, 1735, 1848; a task's, a constructor's, an array's,
  a closure's and a thunk's set at 1721, 1748-1754, 1765, 1790, 1804)
  and increments shared copies (1734). Modelled: an increment
  (`EnvStepP.prim`); a store into a constructor or array copy at a
  count of 1 (`EnvStepP.slot`, the placeholder a scalar, so no ledger
  entry); a store into an object the copier holds directly at a count
  of 1 with nothing else referring to it (`assumed`, which
  `ThunkLife.fill` and `TaskLife` admit). Not modelled: a store into a
  closure, thunk or task copy the copier reaches only through the copy
  (the slot and update steps exclude closures and tasks, a thunk's
  value step asks a null old value, and `assumed` asks
  `GlobalExclusive`), or into the root once it is incremented, at a
  count of 2. The promise arm (1815-1839) is outside the model,
  whose heap holds no promise. The copy's objects are counted, so a
  finished copy enters as allocations (`AllocStep`'s `adopt`, at a count
  of 1) and increments, not as an assumed step's new objects, which are
  persistent, as a region's are;
- a thunk's `m_value` and `m_closure`: set at allocation (lean.h:1725-1739),
  the closure taken (object.cpp:551) and the value set (573), the
  lifecycle of `SlotWrite`;
- a compacted region's thunk, ref and task results are written into fresh
  copies (compact.cpp:332-355) and relocated in place on loading
  (`region_reader::fix_thunk`, `fix_ref`, `fix_task`, compact.cpp:541-554),
  before the region is returned, as its closures' `m_fun` is;
- a ref's `m_value`: any value, including null (io.cpp:1507-1516,
  1531-1610);
- an external object's `m_data` (`lean_set_external_data`,
  lean.h:1838-1845) is not modelled: its modelled body has no slots.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **A thunk's slots along its lifecycle** (trusted, docs/TRUST.md;
ASSUMED-KIND): `[m_value, m_closure]` kept; or an unforced thunk's closure
taken (`[0, cl]` to `[0, 0]`); or the claimed thunk's value set (`[0, 0]`
to `[r, 0]`); or both, a whole force (`[0, cl]` to `[r, 0]`): the
reflexive-transitive closure of `SlotWrite`'s `thunkClaim` and
`thunkValue`; or an evaluated thunk's placeholder `lean_box(0)` (the word
1) replaced by its value (`[1, 0]` to `[r, 0]`), as `lean_runtime_deep_copy`
fills the `lean_thunk_pure(lean_box(0))` it allocated (io.cpp:1798-1805,
the value stored through its worklist: a scalar at 1729, a heap object's
copy at 1848, a shared one's at 1735). The clause reads the
word, not its provenance: an evaluated thunk whose genuine value is
`lean_box(0)` (`()`, `false`, `0`, `[]`, `none`: the commonest value) can
have it replaced once. -/
inductive ThunkLife : List Nat → List Nat → Prop
  | refl (r : List Nat) : ThunkLife r r
  | claim {cl : Nat} : cl ≠ 0 → ThunkLife [0, cl] [0, 0]
  | value {r : Nat} : r ≠ 0 → ThunkLife [0, 0] [r, 0]
  | force {cl r : Nat} : cl ≠ 0 → r ≠ 0 → ThunkLife [0, cl] [r, 0]
  | fill {r : Nat} : r ≠ 0 → ThunkLife [1, 0] [r, 0]

/-- **A task's slot along its lifecycle** (trusted, docs/TRUST.md;
ASSUMED-KIND): `m_value` kept; or a null one set to a result
(`resolve_core`, object.cpp:960-961); or the placeholder `lean_box(0)` (the
word 1) replaced, as `lean_runtime_deep_copy` fills the
`lean_task_pure(lean_box(0))` it allocated (io.cpp:1717-1722, the slot
stored through its worklist: a scalar at 1729, a heap object's copy at
1848, a shared one's at 1735). The clause reads the word, not
its provenance: a completed task whose genuine result is `lean_box(0)`
(`()`, `false`, `0`, `[]`, `none`: the commonest result) can have it
replaced once. The null case fires in no assumed step from a state of the
global invariant with no object at address 0 (as the layout has it,
`ObjAddrOK`): a null slot is then an edge to address 0, which the
invariant matches with a `.stale t 0` entry (`Unreferenced`); the arm
keeps the ledger, so after the slot is set that entry exceeds `t`'s
edges to 0, which `GlobalCount`'s last clause forbids. Not proved here;
it is `resolve_core`'s write, no step of this model. -/
def TaskLife (r r' : List Nat) : Prop :=
  r' = r ∨ ((r = [0] ∨ r = [1]) ∧ ∃ v, v ≠ 0 ∧ r' = [v])

/-- **A body keeping its kind and layout** (trusted, docs/TRUST.md;
ASSUMED-KIND): the same constructor of `ObjBody`, and
- a constructor's object-field count and scalar size;
- an array's, a scalar array's or a string's capacity (their contents,
  sizes and a string's length free);
- a closure's function, arity and fixed-argument count (the arguments
  free);
- an opaque object's kind and size; a ref's slot count (its value free);
  a thunk's slots along `ThunkLife`; a task's along `TaskLife`; an external
  object's (slotless) body. -/
def ObjBody.KindKept : ObjBody → ObjBody → Prop
  | .ctor objs sc, .ctor objs' sc' => objs'.length = objs.length ∧ sc'.length = sc.length
  | .array cap _, .array cap' _ => cap' = cap
  | .sarray cap _, .sarray cap' _ => cap' = cap
  | .string cap _ _, .string cap' _ _ => cap' = cap
  | .closure f n fx, .closure f' n' fx' => f' = f ∧ n' = n ∧ fx'.length = fx.length
  | .sealed .ref n r, .sealed .ref n' r' => n' = n ∧ r'.length = r.length
  | .sealed .thunk n r, .sealed .thunk n' r' => n' = n ∧ ThunkLife r r'
  | .sealed .task n r, .sealed .task n' r' => n' = n ∧ TaskLife r r'
  | .sealed .external n r, .sealed .external n' r' => n' = n ∧ r' = r
  | _, _ => False

/-- A constructor body. -/
def ObjBody.isCtorBody : ObjBody → Bool
  | .ctor .. => true
  | _ => false

/-- An array, scalar array or string body: one whose `m_other` holds the
linearity mark. -/
def ObjBody.markable : ObjBody → Bool
  | .array .. | .sarray .. | .string .. => true
  | _ => false

/-- **An object keeping its kind, layout and lifecycle** (trusted,
docs/TRUST.md; ASSUMED-KIND): its body keeps its kind and layout
(`ObjBody.KindKept`), and its header: `m_cs_sz` kept; `m_tag` kept, or a
constructor's retagged within the constructor tags (`lean_ctor_set_tag`);
`m_other` kept, or an array's, scalar array's or string's linearity mark
set (`MarkKept`, `lean_mark_linear_core`). The count is free. -/
def Obj.KindKept (o o' : Obj) : Prop :=
  o.2.KindKept o'.2 ∧ o'.1.csSz = o.1.csSz ∧
    (o'.1.tag = o.1.tag ∨ (o.2.isCtorBody = true ∧ o'.1.tag ≤ Layout.maxCtorTag)) ∧
    (o'.1.other = o.1.other ∨ (o.2.markable = true ∧ MarkKept o.1.other o'.1.other))

/-- **Every object live before and after a step keeps its kind**
(trusted, docs/TRUST.md; ASSUMED-KIND): `Obj.KindKept` of each object at
its address in both states. The runtime keeps it (this file's
docstring); of the other threads' steps (`EnvStepP`) only an `assumed`
one, or an update's rewrite of an object that is not well formed, can
break it (`EnvStepP.kindKept_or_assumed_or_malformed`). It says nothing
of an object freed or new. It compares heap entries, not bytes: an
object no remaining reference sees may have its bytes, header included,
changed by an assumed step that keeps its entry (the arm's layout premise
is for what other references see), so the concrete header follows from a
kept kind only where both states encode the object. -/
def GState.KindKept (g g' : GState) : Prop :=
  ∀ x o o', g.V.heap x = some o → g'.V.heap x = some o' → o.KindKept o'

/-- **The other threads' step keeping kinds** (trusted, docs/TRUST.md;
ASSUMED-KIND): an `OtherStepP` step after which every object live before
and after it keeps its kind, layout and lifecycle (`GState.KindKept`). It
is an `OtherStepPB` step (`OtherStepPK.toPB`). -/
structure OtherStepPK (A : AddrProfile) (Ψ : RetPolicy) (Q P : Nat → Prop) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop extends OtherStepP A Ψ Q P hf c p s s' where
  /-- Every survivor keeps its kind. -/
  kinds : GState.KindKept s.g s'.g

/-- `OtherStepPK` at `P = ⊥`: no slot of an object of `Q` is a permitted
write. That the other threads leave `Q` as `Rely` allows is not this
relation's: an assumed step does not consult `Q`, and the guarantee
follows from the discipline (`OtherStepP.frame`, under `DisciplineP`). -/
abbrev OtherStepK (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf c p : Nat → Nat)
    (s s' : RunState) : Prop :=
  OtherStepPK A Ψ Q (fun _ => False) hf c p s s'

/-! ## What a kept kind keeps -/

theorem ObjBody.KindKept.refl (b : ObjBody) : b.KindKept b := by
  cases b with
  | sealed k _ _ => cases k <;> exact ⟨rfl, by first | exact .refl _ | exact .inl rfl | rfl⟩
  | _ => simp only [ObjBody.KindKept, and_self]

/-- An object keeps its kind across a count change. -/
theorem Obj.KindKept.withRc (o : Obj) (r : Int) : o.KindKept ({ o.1 with rc := r }, o.2) :=
  ⟨ObjBody.KindKept.refl _, rfl, .inl rfl, .inl rfl⟩

theorem Obj.KindKept.refl (o : Obj) : o.KindKept o := Obj.KindKept.withRc o o.1.rc

/-- A scalar array's element size survives its linearity mark. -/
theorem elemSize_of_kept {h h' : ObjHdr} (e : h'.other = h.other ∨ MarkKept h.other h'.other) :
    h'.elemSize = h.elemSize := by
  unfold ObjHdr.elemSize
  rcases e with e | e | ⟨hl, e⟩
  · rw [e]
  · rw [e]
  · rw [e]; simp only [Layout.linearMarkMask] at hl ⊢; omega

/-- **A kept kind keeps the extent and the backing class.** -/
theorem Obj.KindKept.extent {o o' : Obj} (h : o.KindKept o') :
    o'.extent = o.extent ∧ o'.2.someBlock = o.2.someBlock := by
  obtain ⟨hd, b⟩ := o
  obtain ⟨hd', b'⟩ := o'
  obtain ⟨hb, -, -, ho⟩ := h
  cases b <;> cases b' <;> simp only [ObjBody.KindKept] at hb
  case ctor.ctor => obtain ⟨e1, e2⟩ := hb; simp [Obj.extent, e1, e2, ObjBody.someBlock]
  case array.array => subst hb; simp [Obj.extent, ObjBody.someBlock]
  case sarray.sarray =>
    subst hb
    have := elemSize_of_kept (h := hd) (h' := hd') (ho.imp id fun h => h.2)
    simp [Obj.extent, ObjBody.someBlock, this]
  case string.string => subst hb; simp [Obj.extent, ObjBody.someBlock]
  case closure.closure => obtain ⟨-, -, e⟩ := hb; simp [Obj.extent, e, ObjBody.someBlock]
  case sealed.sealed k _ _ k' _ _ =>
    cases k <;> cases k' <;> simp only at hb <;>
      (obtain ⟨e, -⟩ := hb; simp [Obj.extent, e, ObjBody.someBlock])

/-- **A kind-keeping step keeps backing**: the step is an `OtherStepPB` one.
By `EnvStepP.backingKept_or_assumed` it keeps backing, or it keeps the
allocator records; then each survivor's kept kind keeps its extent and
backing class (`Obj.KindKept.extent`). -/
theorem OtherStepPK.toPB {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepPK A Ψ Q P hf c p s s') : OtherStepPB A Ψ Q P hf c p s s' := by
  refine ⟨h.toOtherStepP, ?_⟩
  rcases h.step.backingKept_or_assumed with hb | ⟨hb, -⟩
  · exact hb
  · exact .of_blocks_extent hb fun x o o' ho ho' => (h.kinds x o o' ho ho').extent

/-- An `OtherStepPK` step is an `OtherStepP` one. -/
theorem OtherStepPK.otherStepP {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepPK A Ψ Q P hf c p s s') : OtherStepP A Ψ Q P hf c p s s' :=
  h.toOtherStepP

/-- **An `OtherStepPK` step carries the allocator-backing seed.** -/
theorem OtherStepPK.heapBacked {Q P : Nat → Prop} {hf c p : Nat → Nat} {σ σ' : RunState}
    (h : OtherStepPK A Ψ Q P hf c p σ σ') (hB : HeapBacked σ) : HeapBacked σ' :=
  h.toPB.heapBacked hB

/-! ## Every step but `assumed` keeps kinds

The heap moves of the merged relations, each a count change, a free, a
fresh object or a slot write keeping the kind (`LeanHeap.KindKeep`, a
proof device, not trusted). -/

/-- **Kinds kept across two heaps**: every object at its address in both
keeps its kind (`GState.KindKept` at the heaps). -/
def LeanHeap.KindKeep (H H' : LeanHeap) : Prop :=
  ∀ x o o', H x = some o → H' x = some o' → o.KindKept o'

/-- **Every object after was before, its count alone changed.** -/
def LeanHeap.RcOnly (H H' : LeanHeap) : Prop :=
  ∀ x o', H' x = some o' → ∃ o, H x = some o ∧ o' = ({ o.1 with rc := o'.1.rc }, o.2)

theorem LeanHeap.RcOnly.refl (H : LeanHeap) : H.RcOnly H := fun _ o' h => ⟨o', h, rfl⟩

theorem LeanHeap.RcOnly.trans {H₁ H₂ H₃ : LeanHeap} (h₁ : H₁.RcOnly H₂) (h₂ : H₂.RcOnly H₃) :
    H₁.RcOnly H₃ := fun x o₃ h => by
  obtain ⟨o₂, h₂', e₂⟩ := h₂ x o₃ h
  obtain ⟨o₁, h₁', e₁⟩ := h₁ x o₂ h₂'
  refine ⟨o₁, h₁', ?_⟩
  rw [e₂, e₁]

theorem LeanHeap.RcOnly.keep {H H' : LeanHeap} (h : H.RcOnly H') : H.KindKeep H' :=
  fun x o o' ho ho' => by
    obtain ⟨o₁, h₁, e⟩ := h x o' ho'
    rw [ho] at h₁; cases h₁
    rw [e]; exact Obj.KindKept.withRc _ _

theorem LeanHeap.KindKeep.refl (H : LeanHeap) : H.KindKeep H := (LeanHeap.RcOnly.refl H).keep

theorem LeanHeap.KindKeep.trans_rcOnly {H₁ H₂ H₃ : LeanHeap} (h₁ : H₁.KindKeep H₂)
    (h₂ : H₂.RcOnly H₃) : H₁.KindKeep H₃ := fun x o o₃ ho ho₃ => by
  obtain ⟨o₂, h₂', e⟩ := h₂ x o₃ ho₃
  obtain ⟨hb, hc, ht, hot⟩ := h₁ x o o₂ ho h₂'
  rw [e]; exact ⟨hb, hc, ht, hot⟩

theorem LeanHeap.RcOnly.setRc (H : LeanHeap) (a : Nat) (v : Int) : H.RcOnly (H.setRc a v) :=
  fun x o' h => by
    simp only [LeanHeap.setRc] at h
    split at h
    · next e =>
      subst e
      cases hx : H x with
      | none => simp [hx] at h
      | some o =>
        simp only [hx, Option.map_some, Option.some.injEq] at h
        subst h; exact ⟨o, rfl, rfl⟩
    · exact ⟨o', h, rfl⟩

theorem LeanHeap.RcOnly.erase (H : LeanHeap) (a : Nat) : H.RcOnly (H.erase a) := fun x o' h => by
  simp only [LeanHeap.erase] at h
  split at h
  · cases h
  · exact ⟨o', h, rfl⟩

theorem LeanHeap.RcOnly.markRc (H : LeanHeap) (M : List Nat) (f : Int → Int) :
    H.RcOnly (H.markRc M f) := fun x o' h => by
  obtain ⟨o, ho, hb, ht, hot, hc, -⟩ := LeanHeap.markRc_some h
  refine ⟨o, ho, ?_⟩
  obtain ⟨⟨rc', cs', ot', tg'⟩, b'⟩ := o'
  obtain ⟨⟨rc, cs, ot, tg⟩, b⟩ := o
  simp only at hb ht hot hc; subst hb ht hot hc; rfl

theorem RCMove.kindKeep {H H' : LeanHeap} {f : Nat → Prop} (h : RCMove H H' f) :
    LeanHeap.KindKeep H H' := fun x o o' ho ho' => by
  rw [(h.2.2 x o o' ho ho').1]; exact Obj.KindKept.withRc _ _

theorem RcUpdate.rcOnly {f : Int → Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : RcUpdate f a V rd V' rd') : V.heap.RcOnly V'.heap := by
  obtain ⟨o, -, rfl, -, -⟩ := h
  exact LeanHeap.RcOnly.setRc _ a _

theorem FreeObject.rcOnly {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : FreeObject a V rd (.ok (V', rd'))) : V.heap.RcOnly V'.heap := by
  obtain ⟨o, n, -, -, rfl, -⟩ := h; exact LeanHeap.RcOnly.erase _ a

theorem MarkWrites.rcOnly {M : List Nat} {f : Int → Int} {V V' : AllocView} {rd rd' : ByteReader}
    (h : MarkWrites M f V rd V' rd') : V.heap.RcOnly V'.heap := by
  obtain ⟨rfl, -⟩ := h; exact LeanHeap.RcOnly.markRc _ M f

theorem IncAdjusts.rcOnly {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}
    {ρ : Type} [DecidableEq ρ] {rec : Nat → Nat → ρ} {P₀ : List ρ} {V V' : AllocView}
    {rd rd' : ByteReader} {L L' : List InFlight} {P P' : List ρ}
    (h : IncAdjusts A H₀ L₀ pr D rec P₀ V rd L P V' rd' L' P') : V.heap.RcOnly V'.heap := by
  induction h with
  | refl => exact LeanHeap.RcOnly.refl _
  | tail _ h₁ ih =>
    obtain ⟨c, o, d, -, -, -, e, -⟩ := h₁.view
    rw [e]; exact ih.trans (LeanHeap.RcOnly.setRc _ c _)

/-- One object replaced by one keeping its kind keeps kinds. -/
theorem LeanHeap.KindKeep.set {H : LeanHeap} {y : Nat} {o o' : Obj} (hy : H y = some o)
    (hk : o.KindKept o') : H.KindKeep (H.set y o') := fun x o₁ o₂ ho ho' => by
  simp only [LeanHeap.set] at ho'
  split at ho'
  · next e => subst e; cases ho'; rw [hy] at ho; cases ho; exact hk
  · rw [ho] at ho'; cases ho'; exact Obj.KindKept.refl _

/-- An object placed at an absent address keeps kinds. -/
theorem LeanHeap.KindKeep.set_fresh {H : LeanHeap} {y : Nat} {o' : Obj} (hy : H y = none) :
    H.KindKeep (H.set y o') := fun x o₁ o₂ ho ho' => by
  simp only [LeanHeap.set] at ho'
  split at ho'
  · next e => subst e; rw [hy] at ho; cases ho
  · rw [ho] at ho'; cases ho'; exact Obj.KindKept.refl _

theorem GState.KindKept.of_keep {g g' : GState} (h : g.V.heap.KindKeep g'.V.heap) : g.KindKept g' := h

theorem GState.KindKept.of_V_eq {g g' : GState} (h : g'.V = g.V) : g.KindKept g' := by
  intro x o o' ho ho'; rw [h, ho] at ho'; cases ho'; exact Obj.KindKept.refl _

theorem GState.KindKept.of_set {g g' : GState} {y : Nat} {o o' : Obj}
    (hV : g'.V = { g.V with heap := g.V.heap.set y o' }) (hy : g.V.heap y = some o)
    (hk : o.KindKept o') : g.KindKept g' := by
  intro x o₁ o₂ ho ho'; rw [hV] at ho'; exact LeanHeap.KindKeep.set hy hk x o₁ o₂ ho ho'

theorem SlotWrite.kindKept {b b' : ObjBody} (h : SlotWrite b b') (hd : ObjHdr) :
    Obj.KindKept (hd, b) (hd, b') := by
  refine ⟨?_, rfl, .inl rfl, .inl rfl⟩
  cases h with
  | ref => exact ⟨rfl, rfl⟩
  | thunkClaim h => exact ⟨rfl, .claim h⟩
  | thunkValue h => exact ⟨rfl, .value h⟩

theorem SlotStore.kindKept {b b' : ObjBody} {u v : Nat} (h : SlotStore b u v b') (hd : ObjHdr) :
    Obj.KindKept (hd, b) (hd, b') := by
  refine ⟨?_, rfl, .inl rfl, .inl rfl⟩
  cases h with
  | ctor => exact ⟨List.length_set .., rfl⟩
  | array => rfl
  | ref => exact ⟨rfl, rfl⟩
  | thunkClaim h => exact ⟨rfl, .claim h⟩
  | thunkValue h => exact ⟨rfl, .value h⟩

theorem SlotAct.kindKept {y : Nat} {o o' : Obj} {L L' : List InFlight} {c p : Nat → Nat}
    (h : SlotAct y o L o' L' c p) : o.KindKept o' := by
  cases h with
  | giveUp => exact Obj.KindKept.refl _
  | store hs => exact hs.kindKept o.1
  | copy _ hs => exact hs.kindKept o.1
  | layout e ht hl =>
    obtain ⟨hd, b⟩ := o
    simp only at e; subst e
    exact ⟨⟨rfl, hl⟩, rfl, .inr ⟨rfl, ht⟩, .inl rfl⟩

/-- **An update keeps kinds, its rewrite from a well-formed object**: a
push, a store, a constructor's layout change, a scalar array's or a
string's in-place write keep the kind; a rewrite (`InPlace`, the extent
kept, well formed after) keeps it when the object was well formed before,
which fixes a non-constructor's tag and a constructor's field count. -/
theorem UpdateAct.kindKept {o o' : Obj} {c p : Nat → Nat} (h : UpdateAct o o' c p) (hwf : o.WF) :
    o.KindKept o' := by
  cases h with
  | push e _ =>
    obtain ⟨hd, b⟩ := o; simp only at e; subst e; exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
  | store hs => exact hs.kindKept o.1
  | layout e ht hl =>
    obtain ⟨hd, b⟩ := o; simp only at e; subst e
    exact ⟨⟨rfl, hl⟩, rfl, .inr ⟨rfl, ht⟩, .inl rfl⟩
  | sarray e _ _ =>
    obtain ⟨hd, b⟩ := o; simp only at e; subst e; exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
  | string e _ _ _ =>
    obtain ⟨hd, b⟩ := o; simp only at e; subst e; exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
  | rewrite hin hrc hext hwf' hutf =>
    obtain ⟨⟨rc, cs, ot, tg⟩, b⟩ := o
    obtain ⟨⟨rc', cs', ot', tg'⟩, b'⟩ := o'
    obtain ⟨hcs, hm⟩ := hin
    simp only at hcs
    cases b <;> cases b' <;> simp only at hm
    case ctor.ctor objs sc objs' sc' =>
      obtain ⟨ho, hl⟩ := hm
      simp only [Obj.WF] at hwf hwf'
      obtain ⟨-, -, -, -, -, -, -, hn, -⟩ := hwf
      obtain ⟨-, -, -, -, -, -, ht', hn', -⟩ := hwf'
      exact ⟨⟨by omega, hl⟩, hcs, .inr ⟨rfl, ht'⟩, .inl ho⟩
    case array.array cap xs cap' xs' =>
      simp only [Obj.WF] at hwf hwf'
      obtain ⟨-, -, -, -, -, -, ht, -⟩ := hwf
      obtain ⟨-, -, -, -, -, -, ht', -⟩ := hwf'
      simp only [Obj.extent] at hext
      exact ⟨by simp only [ObjBody.KindKept]; omega, hcs, .inl (ht'.trans ht.symm),
        .inr ⟨rfl, hm⟩⟩
    case sarray.sarray cap d cap' d' =>
      simp only [Obj.WF] at hwf hwf'
      obtain ⟨-, -, -, -, -, -, ht, hpos, -⟩ := hwf
      obtain ⟨-, -, -, -, -, -, ht', -⟩ := hwf'
      have he := elemSize_of_kept (h := ⟨rc, cs, ot, tg⟩) (h' := ⟨rc', cs', ot', tg'⟩) (.inr hm)
      simp only [Obj.extent] at hext
      rw [he] at hext
      have hc : cap' = cap := Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel hext)
      exact ⟨hc, hcs, .inl (ht'.trans ht.symm), .inr ⟨rfl, hm⟩⟩
    case string.string cap n d cap' n' d' =>
      simp only [Obj.WF] at hwf hwf'
      obtain ⟨-, -, -, -, -, -, ht, -⟩ := hwf
      obtain ⟨-, -, -, -, -, -, ht', -⟩ := hwf'
      simp only [Obj.extent] at hext
      exact ⟨by simp only [ObjBody.KindKept]; omega, hcs, .inl (ht'.trans ht.symm),
        .inr ⟨rfl, hm⟩⟩

theorem GState.KindKept.of_heap_eq {g g' : GState} (h : g'.V.heap = g.V.heap) : g.KindKept g' := by
  intro x o o' ho ho'; rw [h, ho] at ho'; cases ho'; exact Obj.KindKept.refl _

section Steps

variable {Q P : Nat → Prop} {hf c p : Nat → Nat}

theorem DelStep.kindKept {s s' : GState} (h : DelStep A c s s') : s.KindKept s' := by
  cases h
  all_goals first
    | exact GState.KindKept.of_V_eq (by assumption)
    | exact (RcUpdate.rcOnly (by assumption)).keep
    | exact (FreeObject.rcOnly (by assumption)).keep

theorem AllocStep.kindKept {s s' : GState} (h : AllocStep A c p s s') : s.KindKept s' := by
  cases h with
  | alloc _ _ _ hV => exact .of_heap_eq (by rw [hV])
  | reserve _ _ hV => exact .of_heap_eq (by rw [hV])
  | init _ _ _ _ hV => exact .of_V_eq hV
  | free _ _ hV => exact .of_heap_eq (by rw [hV])
  | retire _ _ _ _ _ _ hV =>
    intro x o o' ho ho'; rw [hV] at ho'
    exact (LeanHeap.RcOnly.erase _ _).keep x o o' ho ho'
  | adopt _ _ hp _ _ _ hV =>
    intro x o o' ho ho'; rw [hV] at ho'
    exact LeanHeap.KindKeep.set_fresh hp x o o' ho ho'

theorem MarkCleanup.kindKept {s s' : GState} (h : MarkCleanup A c s s') : s.KindKept s' := by
  cases h with
  | spendLive _ _ _ hp => obtain ⟨f, hm⟩ := hp.1.rcMove; exact hm.kindKeep
  | spendDel _ _ _ hdl => exact hdl.kindKept
  | release _ _ _ _ e => subst e; exact .of_V_eq rfl
  | erase _ _ _ _ _ e => subst e; exact .of_V_eq rfl
  | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; exact .of_V_eq rfl
  | spendAbort _ _ _ _ e => subst e; exact .of_V_eq rfl
  | spendCommit _ _ _ _ _ _ _ _ _ _ _ hup => exact (RcUpdate.rcOnly hup).keep

theorem PendStep.kindKept {s s' : GState} (h : PendStep A c p s s') : s.KindKept s' := by
  cases h with
  | resolve _ _ _ _ _ _ _ _ _ _ hi _ hadj =>
    unfold IncRefN at hi; exact ((RcUpdate.rcOnly hi).trans hadj.rcOnly).keep
  | @getInc _ _ _ w _ _ hsc hns =>
    by_cases e : IsScalar w
    · exact .of_V_eq (hsc e).1
    · obtain ⟨_, _, _, _, _, _, hi, _⟩ := hns e
      unfold IncRefN at hi; exact (RcUpdate.rcOnly hi).keep
  | _ =>
    first
      | exact .of_V_eq (by assumption)
      | exact (RcUpdate.rcOnly (by assumption)).keep
      | (refine .of_set (by assumption) (by assumption) ?_
         first
           | exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
           | exact ⟨⟨rfl, rfl⟩, rfl, .inl rfl, .inl rfl⟩)

end Steps

/-- **The update targets of a state are well formed**: every object off
the deletion list under an update's count guard (`Obj.UpdateGuard`) is
well formed (`Obj.WF`). The premise of `EnvStepP.kindKept_or_assumed`
(not trusted): an update's rewrite asks the object well formed after it,
not before, so of a malformed one it can change a non-constructor's tag
(tests/LeanObjectModelTests/RelyKind.lean, `Malformed`); STATUS.md,
ASSUMED-KIND, names the exit. -/
def GState.UpdateTargetsWF (g : GState) : Prop :=
  ∀ y o, g.V.heap y = some o → y ∉ g.D → o.UpdateGuard → o.WF

/-- **Every step of the other threads but `assumed` keeps kinds, but for
an update's rewrite of a malformed object** (ASSUMED-KIND;
`GState.KindKept`'s docstring): an `EnvStepP` step keeps kinds; or it
changes only objects that were absent or that a thread held exclusively,
keeping the allocator records (the `assumed` rewrite); or it is an
update of an object off the deletion list, under the update's count
guard, that is not well formed. Each relation's proof is above. -/
theorem EnvStepP.kindKept_or_assumed_or_malformed {Q P : Nat → Prop} {hf c p : Nat → Nat}
    {g g' : GState} (h : EnvStepP A Ψ Q P hf c p g g') :
    g.KindKept g' ∨
      (g'.V.blocks = g.V.blocks ∧ ∃ own : Nat → Nat, (∀ q, own q ≤ g.held q) ∧
        ∀ x, g'.V.heap x ≠ g.V.heap x → g.V.heap x = none ∨ GlobalExclusive g.V.heap g.held own g.L x) ∨
      ∃ y o, g.V.heap y = some o ∧ y ∉ g.D ∧ o.UpdateGuard ∧ ¬ o.WF := by
  cases h with
  | prim hp => obtain ⟨f, hm⟩ := hp.1.rcMove; exact .inl hm.kindKeep
  | stale hp => obtain ⟨f, hm⟩ := EnvStale.rcMove hp; exact .inl hm.kindKeep
  | mark hm =>
    refine .inl fun x o o' ho ho' => ?_
    rcases hm.heap with e | e <;> rw [e] at ho' <;>
      exact (LeanHeap.RcOnly.markRc _ _ _).keep x o o' ho ho'
  | @assumed _ _ own _ _ hown hx _ _ _ _ _ _ _ _ hb => exact .inr (.inl ⟨hb, own, hown, hx⟩)
  | @write _ _ _ _ x o b hx hw _ _ _ hV => exact .inl (.of_set hV hx (hw.kindKept o.1))
  | del hdl => exact .inl hdl.kindKept
  | alloc ha => exact .inl ha.kindKept
  | @slot _ _ _ _ y o o' hy ha _ _ _ _ hV => exact .inl (.of_set hV hy ha.kindKept)
  | walk hw =>
    obtain ⟨N, hW⟩ := hw.writes
    exact .inl hW.2.2.1.rcOnly.keep
  | @update _ _ _ _ y o o' hu _ =>
    by_cases hwf : o.WF
    · exact .inl (.of_set hu.view hu.obj (hu.act.kindKept hwf))
    · exact .inr (.inr ⟨y, o, hu.obj, hu.notD, hu.guard, hwf⟩)
  | cleanup hc => exact .inl hc.kindKept
  | pending hp _ => exact .inl hp.kindKept

/-- **From a state whose update targets are well formed, every step of
the other threads but `assumed` keeps kinds.** -/
theorem EnvStepP.kindKept_or_assumed {Q P : Nat → Prop} {hf c p : Nat → Nat} {g g' : GState}
    (h : EnvStepP A Ψ Q P hf c p g g') (hwf : g.UpdateTargetsWF) :
    g.KindKept g' ∨
      g'.V.blocks = g.V.blocks ∧ ∃ own : Nat → Nat, (∀ q, own q ≤ g.held q) ∧
        ∀ x, g'.V.heap x ≠ g.V.heap x → g.V.heap x = none ∨ GlobalExclusive g.V.heap g.held own g.L x := by
  rcases h.kindKept_or_assumed_or_malformed with h | h | ⟨y, o, hy, hD, hg, hn⟩
  · exact .inl h
  · exact .inr h
  · exact absurd (hwf y o hy hD hg) hn

end LeanObjectModel
