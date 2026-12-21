/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalInv
public import LeanObjectModel.PointsTo

/-!
# The marking helpers (milestone 5)

`lean_mark_mt` and `lean_mark_persistent` (lean.h:831-832, exported from
`src/runtime/object.cpp` at v4.38.0-rc1, lines 589-720) walk the graph
reachable from their argument and rewrite counts: `lean_mark_mt` turns
each unshared count it reaches (single-threaded, or overflowed
single-threaded) into a multi-threaded one, `lean_mark_persistent` sets
each nonzero count it reaches to 0. They write nothing else the caller
can read (PLAN.md, *Runtime contracts*, the row of `lean_mark_mt` and
`lean_mark_persistent`).

- `MarkReach P H r`: the objects the traversal from `r` marks, when it
  marks the counts `P` accepts and walks on from each marked object to
  every reference (`isUnshared` for `lean_mark_mt`, `hasRc` for
  `lean_mark_persistent`). A count it does not mark stops the walk
  there: a multi-threaded or persistent object, for `lean_mark_mt`; a
  persistent one, for `lean_mark_persistent`. An object it has marked
  no longer passes `P`, so each is marked once.
- `MarkSet P H r M`: `M` lists exactly those objects.
- `MarkWrites M f`: the count of each object of `M` becomes `f` of it,
  and only those four bytes of each change.
- `MarkMt` and `MarkPersistent`: the contracts, with the count
  `lean_mark_mt` writes (`markMtRc`, Lean's own `markMtRc`) and 0.
- `MarkPre`, `MarkMtPre`, `MarkPersistentPre`: their domains. The
  worklist is a `buffer<object*>` with 16 inline slots (`buffer.h`);
  beyond them it grows with C++ `new[]`, an allocation the contract does
  not model, so the domain bounds the pushes (`MarkFits`). External
  objects (whose `m_foreach` allocates a closure) are excluded; `Encodes`
  admits only completed tasks, on which `lean_task_get` returns the
  value without waiting. `lean_mark_mt` keeps a single-threaded count's
  value rather than recomputing it, so its domain asks that count to
  be exact (the references in the heap and those held outside it), and to
  negate above the sticky band: the pinned runtime freezes a count of
  `-LEAN_RC_STICKY_DROP` or more, and an overflowed single-threaded
  count, at `LEAN_RC_STICKY`, which `markMtRc` describes but the facts
  here exclude. The domains are supplemental to `AllocView.WF`, which
  every use of a contract assumes, as for the other runtime contracts
  (`Runtime.lean`): under it every reference of an object is to an
  object (`Encodes` is closed), so a null or dangling slot, which the C
  walk would push and read the header of, is excluded; every fact here
  takes it.

The facts: both keep the view consistent (`MarkMt.wf`,
`MarkPersistent.wf`) and every representation, so a value read before
is read after (`MarkMt.valueAt`, `MarkPersistent.valueAt`: only `m_rc`
bytes change, and no footprint holds one); `lean_mark_mt` keeps
`RCSoundMT` and makes every count it marks a multi-threaded count of
exactly its references (`MarkMt.rcSoundMT`, `MarkMt.exact`), and keeps the
global invariant (`GlobalInv.markMt`); `lean_mark_persistent` keeps it
too (`GlobalInv.markPersistent`), and a persistent object is never freed:
no count primitive moves a count of 0 (`incRefN_zero`, `decRef_zero`,
`decRefCold_zero`), a drop of it writes nothing (`DropBy.persistent`), no
deletion frees it (`Deletion.not_persistent`), and nobody has the right
to free it (`FreeRight.not_persistent`), though its block stays in
`AllocView.blocks`.

Under interference, `GlobalInv.markMt` and `GlobalInv.markPersistent`
take the call as one step of the global invariant. That is the
*quiescence premise*, which no hypothesis here states (the interleaving
has no step inside a call): no other thread steps on an object the walk
reads or writes, from the call's start to its end (the graph is the
caller's alone, as for an object about to be shared, or the program is
quiescent there, as at initialization), and no other thread resumes RC
operations on those objects without a happens-before edge from the
call's end (synchronized publication: `m_rc` is written with plain
stores, and another thread's drop that read an older count could
otherwise commit an add of 1 against the 0 `lean_mark_persistent`
wrote). Other threads' steps during the
call then touch nothing the walk reads or writes, so they commute with
it, and the execution is equivalent to one in which they run before or
after the call, which is then one step from a state to a state related
by `MarkWrites` (that reduction is the premise, not proved here: a
`MarkWrites` relation between the call's actual entry and exit states,
with other objects changed in between, does not hold). A use of the
theorems has to discharge it from the program. Their hypotheses add what can be read off the state at
the call: `MarkQuiet`, that the root (when an object) and every object
the walk reads (each marked object, and every object a marked one
refers to) is allocated and outside the deletion worklist, and
`AllocView.WF`, that the bytes encode the heap. The global invariant lets
a `stale` slot outlive its target, or point at an object being deleted,
whose header holds the worklist's link, and lets an array mid-
initialization list fewer slots than its `m_size`; the C loop would read
those headers and slots, which `MarkReach` does not describe, so the
hypotheses exclude them (`AllocView.WF` is stronger than the walk needs:
it asks the whole view to encode, not only what the walk reads). With
them, after either marking every reference from a marked object is to a
live object outside the worklist that the marking left shared
(`lean_mark_mt`: no unshared count is reachable in one step) or
persistent (`lean_mark_persistent`).

`lean_mark_persistent` needs one thing more: a decrement whose check
passed before the 0 is written commits after it (an atomic add from 0
writes 1, a single-threaded count a later drop frees), and an increment
that passed its check subtracts from 0 (a live multi-threaded count). So
its step also asks that no `incPending` or `decPending` entry be about a
marked object, and then every entry left about one is a lasting
correction on a count nothing moves again; the quiescence premise keeps
another thread from starting one during the walk.

Promises (`LeanPromise`, whose arm pushes `m_result`) have no `ObjBody`,
so no heap here holds one, and the contracts do not describe walking
one; the fixtures cover the kinds the model has.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The traversal -/

/-- `is_unshared` (object.cpp:544-547; Lean's `isUnshared`): a count
only one thread owns, single-threaded or overflowed from one. -/
def isUnshared (rc : Int) : Bool := decide (0 < rc) || decide (rc ≤ Layout.rcStuckSt)

/-- `lean_has_rc` (lean.h:659-661): a count that is not persistent. -/
def hasRc (rc : Int) : Bool := rc != 0

/-- The count `lean_mark_mt` writes over an unshared one
(object.cpp:693-697; Lean's `markMtRc`, on unshared counts): the
negated count, or `LEAN_RC_STICKY` for an overflowed single-threaded
count and for a count whose negation would reach `LEAN_RC_STICKY_DROP`
or below. -/
def markMtRc (rc : Int) : Int :=
  if rc < 0 ∨ -rc ≤ Layout.rcStickyDrop then Layout.rcSticky else -rc

/-- The objects a marking traversal from `r` marks (object.cpp:602-668
and 681-720): `r`, if its count passes `P`, and every object reached by a
reference from a marked object whose count passes `P`. -/
inductive MarkReach (P : Int → Bool) (H : LeanHeap) (r : Nat) : Nat → Prop
  | root {o : Obj} : H r = some o → P o.1.rc = true → MarkReach P H r r
  | child {a b : Nat} {o ob : Obj} : MarkReach P H r a → H a = some o → b ∈ o.2.refs →
      H b = some ob → P ob.1.rc = true → MarkReach P H r b

/-- `M` lists, once each, exactly the objects the traversal from `r`
marks. -/
structure MarkSet (P : Int → Bool) (H : LeanHeap) (r : Nat) (M : List Nat) : Prop where
  nodup : M.Nodup
  sound : ∀ c ∈ M, MarkReach P H r c
  root : ∀ o, H r = some o → P o.1.rc = true → r ∈ M
  closed : ∀ c ∈ M, ∀ o, H c = some o → ∀ b ∈ o.2.refs, ∀ ob, H b = some ob →
    P ob.1.rc = true → b ∈ M

/-- The words the traversal pushes for a marked object: each of a
constructor's object fields, an array's elements and a closure's fixed
arguments (tagged scalars included, popped and skipped), a thunk's or a
ref's non-null slots, a task's value. -/
def ObjBody.markPushes : ObjBody → Nat
  | .sealed .thunk _ fs | .sealed .ref _ fs => (fs.filter (· != 0)).length
  | b => b.fields.length

/-- The inline slots of the traversal's worklist, `buffer<object*>`'s
`INITIAL_SIZE` (`src/runtime/buffer.h`). -/
def markWorklistInline : Nat := 16

/-- The traversal never outgrows its inline worklist: all its pushes,
the root's and every marked object's, fit at once. -/
def MarkFits (H : LeanHeap) (M : List Nat) : Prop :=
  1 + (M.map fun c => ((H c).map fun o => o.2.markPushes).getD 0).sum ≤ markWorklistInline

instance (H : LeanHeap) (M : List Nat) : Decidable (MarkFits H M) := by
  unfold MarkFits; exact inferInstance

/-! ## An executable marked list (for the contract fixtures; not trusted) -/

/-- The objects reached from `M` by rounds that add every unlisted object
a listed one refers to whose count `P` accepts, for at most `fuel`
rounds. -/
def markClosure (P : Int → Bool) (H : LeanHeap) : Nat → List Nat → List Nat
  | 0, M => M
  | fuel + 1, M =>
    let new := ((M.flatMap fun c => ((H c).map (·.2.refs)).getD []).filter fun b =>
      (H b).any (P ·.1.rc) && !M.contains b).eraseDups
    if new.isEmpty then M else markClosure P H fuel (M ++ new)

/-- The walk's start: the root, if its count passes `P`. -/
def markStart (P : Int → Bool) (H : LeanHeap) (r : Nat) : List Nat :=
  if (H r).any (P ·.1.rc) then [r] else []

/-- The checks that make a list a `MarkSet` (`markSet_of_check`): no
duplicates, and closed under the references whose targets pass `P`. -/
def markSetCheck (P : Int → Bool) (H : LeanHeap) (M : List Nat) : Bool :=
  decide M.Nodup && M.all fun c => ((H c).map fun o => o.2.refs.all fun b =>
    !(H b).any (P ·.1.rc) || M.contains b).getD true

theorem markClosure_sub {P : Int → Bool} {H : LeanHeap} :
    ∀ (fuel : Nat) (M : List Nat), ∀ c ∈ M, c ∈ markClosure P H fuel M
  | 0, _, _, hc => hc
  | fuel + 1, M, c, hc => by
    simp only [markClosure]
    split
    · exact hc
    · exact markClosure_sub fuel _ c (List.mem_append_left _ hc)

theorem markClosure_reach {P : Int → Bool} {H : LeanHeap} {r : Nat} :
    ∀ (fuel : Nat) (M : List Nat), (∀ c ∈ M, MarkReach P H r c) →
      ∀ c ∈ markClosure P H fuel M, MarkReach P H r c
  | 0, _, h => h
  | fuel + 1, M, h => by
    simp only [markClosure]
    split
    · exact h
    · refine markClosure_reach fuel _ fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · exact h c hc
      · obtain ⟨hc, hp⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hc)
        obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
        cases hHa : H a with
        | none => simp [hHa] at hca
        | some o =>
          simp only [hHa, Option.map_some, Option.getD_some] at hca
          cases hHc : H c with
          | none => simp [hHc] at hp
          | some oc =>
            simp only [hHc, Option.any_some, Bool.and_eq_true] at hp
            exact .child (h a ha) hHa hca hHc hp.1

/-- A closure that passes the checks lists exactly the objects the walk
marks. -/
theorem markSet_of_check {P : Int → Bool} {H : LeanHeap} {r fuel : Nat}
    (h : markSetCheck P H (markClosure P H fuel (markStart P H r)) = true) :
    MarkSet P H r (markClosure P H fuel (markStart P H r)) := by
  simp only [markSetCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hnd, hcl⟩ := h
  refine ⟨hnd, markClosure_reach fuel _ fun c hc => ?_, fun o ho hp => ?_, ?_⟩
  · unfold markStart at hc
    split at hc
    · next hr =>
      simp only [List.mem_singleton] at hc; subst hc
      cases hH : H c with
      | none => simp [hH] at hr
      | some o => simp only [hH, Option.any_some] at hr; exact .root hH hr
    · simp at hc
  · exact markClosure_sub fuel _ r (by simp [markStart, ho, hp])
  · intro c hc o ho b hb ob hob hp
    have := hcl c hc
    simp only [ho, Option.map_some, Option.getD_some, List.all_eq_true] at this
    have := this b hb
    simp only [hob, Option.any_some, hp, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
    exact this

/-! ## The contracts -/

/-- The heap with the count of each object at an address of `M` replaced
by `f` of it. -/
def LeanHeap.markRc (H : LeanHeap) (M : List Nat) (f : Int → Int) : LeanHeap := fun c =>
  if c ∈ M then (H c).map fun o => ({ o.1 with rc := f o.1.rc }, o.2) else H c

/-- The counts of the objects of `M` become `f` of them: their `m_rc`
fields, and nothing else the caller reads, change. -/
def MarkWrites (M : List Nat) (f : Int → Int) (V : AllocView) (rd : ByteReader) (V' : AllocView)
    (rd' : ByteReader) : Prop :=
  V' = { V with heap := V.heap.markRc M f } ∧
  (∀ x, (∀ c ∈ M, x < c ∨ c + 4 ≤ x) → rd' x = rd x) ∧
  ∀ c ∈ M, ∀ o, V.heap c = some o → BytesAt rd' c (rcBytes (f o.1.rc))

/-- `lean_mark_mt(o)` (object.cpp:681-720, a multi-threaded build): the
unshared objects reached from `o` through unshared ones get `markMtRc`
of their counts. On a tagged scalar, or an object already shared, it
does nothing (no object is marked). -/
def MarkMt (w : Nat) (V : AllocView) (rd : ByteReader) : Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => ∃ M, MarkSet isUnshared V.heap w M ∧ MarkWrites M markMtRc V rd V' rd'

/-- `lean_mark_persistent(o)` (object.cpp:602-668): the objects with a
nonzero count reached from `o` through such objects get count 0. The
allocation records (`AllocView.blocks`) are kept. -/
def MarkPersistent (w : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (V', rd') => ∃ M, MarkSet hasRc V.heap w M ∧ MarkWrites M (fun _ => 0) V rd V' rd'

/-- The domain shared by both helpers, supplemental to `AllocView.WF`
(the module docstring): the argument is a tagged scalar or an object of
the heap; the traversal's pushes fit its inline worklist; and it marks
no external object. -/
def MarkPre (P : Int → Bool) (w : Nat) (V : AllocView) : Prop :=
  (IsScalar w ∨ V.heap.Live w) ∧ ∀ M, MarkSet P V.heap w M →
    MarkFits V.heap M ∧ ∀ c ∈ M, ∀ o, V.heap c = some o → ∀ sz fs, o.2 ≠ .sealed .external sz fs

/-- `lean_mark_mt`'s domain (PLAN.md, its row): `MarkPre`, and every
count it marks is single-threaded, negates above the sticky band, and is
exact: the references to it in the heap and the `ext` held outside it. -/
def MarkMtPre (ext : Nat → Nat) (w : Nat) (V : AllocView) : Prop :=
  MarkPre isUnshared w V ∧ ∃ S, Support V.heap S ∧ ∀ M, MarkSet isUnshared V.heap w M →
    ∀ c ∈ M, ∀ o, V.heap c = some o →
      0 < o.1.rc ∧ Layout.rcStickyDrop < -o.1.rc ∧ o.1.rc = edgesFrom V.heap S c + ext c

/-- `lean_mark_persistent`'s domain under the sequential premise:
`MarkPre`. (Under interference, `GlobalInv.markPersistent` adds
`MarkQuiet` and that no adjustment is in flight on a marked object.) -/
def MarkPersistentPre (w : Nat) (V : AllocView) : Prop := MarkPre hasRc w V

/-- What a marking under interference needs of the state at the call
(the module docstring; the quiescence premise, that no other thread
steps on these objects during the walk, is what treating it as one step
assumes): the root, when an object, and every object the walk reads,
each marked object and every object a marked one refers to, is allocated
and outside the deletion worklist `D`. -/
def MarkQuiet (H : LeanHeap) (D : List Nat) (w : Nat) (M : List Nat) : Prop :=
  (¬ IsScalar w → H.Live w ∧ w ∉ D) ∧
    ∀ c ∈ M, c ∉ D ∧ ∀ o, H c = some o → ∀ b ∈ o.2.refs, H.Live b ∧ b ∉ D

/-! ## The traversal's facts -/

theorem MarkReach.live {P : Int → Bool} {H : LeanHeap} {r c : Nat} (h : MarkReach P H r c) :
    ∃ o, H c = some o ∧ P o.1.rc = true := by
  cases h with
  | root ho hp => exact ⟨_, ho, hp⟩
  | child _ _ _ hb hp => exact ⟨_, hb, hp⟩

theorem MarkSet.live {P : Int → Bool} {H : LeanHeap} {r : Nat} {M : List Nat}
    (h : MarkSet P H r M) {c : Nat} (hc : c ∈ M) : ∃ o, H c = some o ∧ P o.1.rc = true :=
  (h.sound c hc).live

/-- Every object the traversal reaches is listed. -/
theorem MarkSet.complete {P : Int → Bool} {H : LeanHeap} {r : Nat} {M : List Nat}
    (h : MarkSet P H r M) {c : Nat} (hc : MarkReach P H r c) : c ∈ M := by
  induction hc with
  | root ho hp => exact h.root _ ho hp
  | child _ ha hb hb' hp ih => exact h.closed _ ih _ ha _ hb _ hb' hp

/-- Two lists of the marked objects have the same members. -/
theorem MarkSet.mem_iff {P : Int → Bool} {H : LeanHeap} {r : Nat} {M M' : List Nat}
    (h : MarkSet P H r M) (h' : MarkSet P H r M') (c : Nat) : c ∈ M ↔ c ∈ M' :=
  ⟨fun hc => h'.complete (h.sound c hc), fun hc => h.complete (h'.sound c hc)⟩

/-- Two lists of the marked objects are permutations of each other. -/
theorem MarkSet.perm {P : Int → Bool} {H : LeanHeap} {r : Nat} {M M' : List Nat}
    (h : MarkSet P H r M) (h' : MarkSet P H r M') : M.Perm M' :=
  (List.perm_ext_iff_of_nodup h.nodup h'.nodup).mpr (h.mem_iff h')

/-- Whether the pushes fit does not depend on the order of the list. -/
theorem MarkFits.of_perm {H : LeanHeap} {M M' : List Nat} (hp : M.Perm M') (h : MarkFits H M) :
    MarkFits H M' := by
  unfold MarkFits at *; rwa [← (hp.map _).sum_nat]

/-! ## The heap after marking -/

section MarkRc

variable {H : LeanHeap} {M : List Nat} {f : Int → Int}

theorem LeanHeap.markRc_some {c : Nat} {o' : Obj} (h : H.markRc M f c = some o') :
    ∃ o, H c = some o ∧ o'.2 = o.2 ∧ o'.1.tag = o.1.tag ∧ o'.1.other = o.1.other ∧
      o'.1.csSz = o.1.csSz ∧ o'.1.rc = (if c ∈ M then f o.1.rc else o.1.rc) := by
  unfold LeanHeap.markRc at h
  split at h
  · next hc =>
    cases hH : H c with
    | none => rw [hH] at h; cases h
    | some o => rw [hH] at h; cases h; exact ⟨o, rfl, rfl, rfl, rfl, rfl, by simp [hc]⟩
  · next hc => exact ⟨o', h, rfl, rfl, rfl, rfl, by simp [hc]⟩

/-- An object's extent depends on its body and `m_other` only. -/
theorem Obj.extent_of_shape {o o' : Obj} (hb : o'.2 = o.2) (ho : o'.1.other = o.1.other) :
    o'.extent = o.extent := by
  obtain ⟨h', b'⟩ := o'; obtain ⟨h, b⟩ := o
  simp only at hb ho; subst hb
  cases b' <;> simp [Obj.extent, ObjHdr.elemSize, ho]

theorem LeanHeap.markRc_extent {c : Nat} {o' : Obj} (h : H.markRc M f c = some o') :
    ∃ o, H c = some o ∧ o'.extent = o.extent := by
  obtain ⟨o, h0, hb, -, ho, -⟩ := LeanHeap.markRc_some h
  exact ⟨o, h0, Obj.extent_of_shape hb ho⟩

theorem LeanHeap.markRc_of_mem {c : Nat} (hc : c ∈ M) {o : Obj} (ho : H c = some o) :
    H.markRc M f c = some ({ o.1 with rc := f o.1.rc }, o.2) := by
  simp [LeanHeap.markRc, hc, ho]

theorem LeanHeap.markRc_of_not_mem {c : Nat} (hc : c ∉ M) : H.markRc M f c = H c := by
  simp [LeanHeap.markRc, hc]

theorem LeanHeap.markRc_none {c : Nat} : H.markRc M f c = none ↔ H c = none := by
  unfold LeanHeap.markRc; split <;> cases H c <;> simp

theorem LeanHeap.markRc_live {c : Nat} : (H.markRc M f).Live c ↔ H.Live c := by
  simp only [LeanHeap.Live, Option.isSome_iff_ne_none, ne_eq, LeanHeap.markRc_none]

theorem LeanHeap.markRc_refs (c : Nat) :
    ((H.markRc M f c).map fun o => o.2.refs) = ((H c).map fun o => o.2.refs) := by
  unfold LeanHeap.markRc; split <;> cases H c <;> rfl

theorem refsCount_markRc (src c : Nat) :
    (((H.markRc M f) src).map fun o => o.2.refs.count c).getD 0 =
      ((H src).map fun o => o.2.refs.count c).getD 0 := by
  have := LeanHeap.markRc_refs (H := H) (M := M) (f := f) src
  cases h1 : H.markRc M f src <;> cases h2 : H src <;> simp_all

theorem Support.markRc {S : List Nat} (h : Support H S) : Support (H.markRc M f) S :=
  ⟨h.1, fun c hc => h.2 c (LeanHeap.markRc_live.mp hc)⟩

theorem edgesFrom_markRc (S : List Nat) (c : Nat) :
    edgesFrom (H.markRc M f) S c = edgesFrom H S c :=
  edgesFrom_congr (fun b _ => LeanHeap.markRc_refs b) c

/-- Marking keeps every object's shape. -/
theorem LeanHeap.markRc_sameShape (c : Nat) : SameShape H (H.markRc M f) c := by
  unfold SameShape LeanHeap.markRc; split <;> cases H c <;> rfl

/-- Marking keeps every representation. -/
theorem LeanRepr.Local.markRc {α : Type} [LeanRepr α] [LeanRepr.Local α] {x : α} {w : Nat}
    (hx : LeanRepr.boxed H x w) : LeanRepr.boxed (H.markRc M f) x w :=
  LeanRepr.Local.frame (fun c _ => LeanHeap.markRc_sameShape c) hx

theorem Unreferenced.markRc {held : Nat → Nat} {L : List InFlight} {a : Nat}
    (hU : Unreferenced H held L a) : Unreferenced (H.markRc M f) held L a := by
  refine ⟨hU.1, hU.2.1, fun c oc' hc' => ?_⟩
  obtain ⟨oc, hc, hb, -⟩ := LeanHeap.markRc_some hc'
  rw [hb]; exact hU.2.2 c oc hc

end MarkRc

/-! ## The view stays consistent -/

/-- Rewriting the counts of objects of the heap keeps the view
consistent, when each new count is a 32-bit one. -/
theorem AllocView.WF.markWrites {M : List Nat} {f : Int → Int} {V V' : AllocView}
    {rd rd' : ByteReader} (hV : V.WF A rd) (hM : ∀ c ∈ M, V.heap.Live c)
    (hf : ∀ c ∈ M, ∀ o, V.heap c = some o → RcRange (f o.1.rc))
    (h : MarkWrites M f V rd V' rd') : V'.WF A rd' := by
  obtain ⟨rfl, hw, hrc⟩ := h
  obtain ⟨hE, hnd, hb, hbnd, hblive, hW⟩ := hV
  -- a byte of an object's extent from its fifth on is apart from every
  -- marked count
  have hother : ∀ a o x, V.heap a = some o → a + 4 ≤ x → x < a + o.extent →
      ∀ c ∈ M, x < c ∨ c + 4 ≤ x := by
    intro a o x ha h1 h2 c hc
    by_cases hca : c = a
    · subst hca; omega
    · obtain ⟨oc, hoc⟩ : ∃ oc, V.heap c = some oc := by
        have := hM c hc; simp only [LeanHeap.Live, Option.isSome_iff_exists] at this; exact this
      have := Obj.extent_ge (hE.objAt hoc).2.1
      rcases hE.2.2 a c o oc ha hoc (Ne.symm hca) with h3 | h3 <;> omega
  -- and an unmarked object is apart from them all
  have hunm : ∀ a o x, V.heap a = some o → a ∉ M → a ≤ x → x < a + o.extent →
      ∀ c ∈ M, x < c ∨ c + 4 ≤ x := by
    intro a o x ha haM h1 h2 c hc
    have hca : c ≠ a := fun e => haM (e ▸ hc)
    obtain ⟨oc, hoc⟩ : ∃ oc, V.heap c = some oc := by
      have := hM c hc; simp only [LeanHeap.Live, Option.isSome_iff_exists] at this; exact this
    have := Obj.extent_ge (hE.objAt hoc).2.1
    rcases hE.2.2 a c o oc ha hoc (Ne.symm hca) with h3 | h3 <;> omega
  refine ⟨⟨fun c o' h => ?_, fun c o' h x hx => ?_, fun c d oc od hc hd' hne => ?_⟩, hnd,
    fun p hp => ?_, hbnd, fun b hbm => (hblive b hbm).of_sub (fun o h => ?_) (fun c o' h => ?_)
      (fun _ h => h), hW.of_eq_above fun x hx => hw x fun c hc => .inr (by
        obtain ⟨oc, hoc⟩ : ∃ oc, V.heap c = some oc := by
          have := hM c hc; simp only [LeanHeap.Live, Option.isSome_iff_exists] at this; exact this
        have := (hE.objAt hoc).1.2.2
        have := Obj.extent_ge (hE.objAt hoc).2.1
        omega)⟩
  · simp only at h
    by_cases hcM : c ∈ M
    · obtain ⟨⟨hd, b⟩, h0, -⟩ := LeanHeap.markRc_some h
      rw [LeanHeap.markRc_of_mem hcM h0] at h; cases h
      exact (hE.objAt h0).withRc (hf c hcM _ h0) (hrc c hcM _ h0)
        fun x h1 h2 => hw x (hother c _ x h0 h1 h2)
    · rw [LeanHeap.markRc_of_not_mem hcM] at h
      exact (hE.objAt h).frame fun x h1 h2 => hw x (hunm c o' x h hcM h1 h2)
  · obtain ⟨o, h0, hb0, -⟩ := LeanHeap.markRc_some h
    rw [hb0] at hx
    exact LeanHeap.markRc_live.mpr (hE.2.1 c o h0 x hx)
  · obtain ⟨oc₀, hc₀, ec⟩ := LeanHeap.markRc_extent hc
    obtain ⟨od₀, hd₀, ed⟩ := LeanHeap.markRc_extent hd'
    rw [ec, ed]; exact hE.2.2 c d oc₀ od₀ hc₀ hd₀ hne
  · obtain ⟨h0, hok, hpH, hpP⟩ := hb p hp
    refine ⟨h0, hok, fun c oc hc => ?_, hpP⟩
    obtain ⟨oc₀, hc₀, ec⟩ := LeanHeap.markRc_extent hc
    rw [ec]; exact hpH c oc₀ hc₀
  · by_cases hcM : b.1 ∈ M
    · exact ⟨({ o.1 with rc := f o.1.rc }, o.2), LeanHeap.markRc_of_mem hcM h,
        Obj.extent_setRc _ _ _⟩
    · exact ⟨o, by simp only; rw [LeanHeap.markRc_of_not_mem hcM]; exact h, rfl⟩
  · exact LeanHeap.markRc_extent h

/-! ## The contracts' facts -/

section Contracts

variable {V V' : AllocView} {rd rd' : ByteReader} {w : Nat}

theorem markMtRc_range {rc : Int} (h : RcRange rc) : RcRange (markMtRc rc) := by
  unfold markMtRc
  split <;> simp only [RcRange, Layout.intMin, Layout.intMax, Layout.rcSticky,
    Layout.rcStickyDrop] at * <;> omega

/-- A count in `lean_mark_mt`'s domain (single-threaded, negating above
the sticky band) becomes the multi-threaded count of as many
references. -/
theorem markMtRc_logical {rc : Int} (h0 : 0 < rc) (h1 : Layout.rcStickyDrop < -rc) :
    markMtRc rc = -rc ∧ (rcKind (markMtRc rc)).logical = (rcKind rc).logical ∧
      (rcKind rc).logical = some rc.toNat ∧ rawCount (markMtRc rc) = rawCount rc := by
  have hm : markMtRc rc = -rc := by
    unfold markMtRc; split
    · omega
    · rfl
  have hst : (rcKind rc).logical = some rc.toNat := rcKind_logical_iff.mpr (.inl ⟨h0, by omega⟩)
  have hmt : (rcKind (-rc)).logical = some rc.toNat :=
    rcKind_logical_iff.mpr (.inr ⟨by omega, h1, by omega⟩)
  refine ⟨hm, by rw [hm, hmt, hst], hst, ?_⟩
  rw [hm, rawCount_pos h0, rawCount_neg (by omega) (by
    simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at *; omega)]
  congr 1; omega

/-- `lean_mark_mt` keeps the view consistent. -/
theorem MarkMt.wf (hV : V.WF A rd) (h : MarkMt w V rd (.ok (V', rd'))) : V'.WF A rd' := by
  obtain ⟨M, hM, hw⟩ := h
  exact hV.markWrites (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun c _ o ho => markMtRc_range (Obj.rcRange (hV.1.objAt ho).2.1)) hw

/-- `lean_mark_persistent` keeps the view consistent. -/
theorem MarkPersistent.wf (hV : V.WF A rd) (h : MarkPersistent w V rd (.ok (V', rd'))) :
    V'.WF A rd' := by
  obtain ⟨M, hM, hw⟩ := h
  exact hV.markWrites (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun _ _ _ _ => by simp [RcRange, Layout.intMin, Layout.intMax]) hw

/-- A value read from the heap before a marking is read, from the same
address, after it: the heap after is a heap for the new bytes with the
same representations. -/
theorem MarkWrites.valueAt {M : List Nat} {f : Int → Int} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] (hV : V.WF A rd) (hM : ∀ c ∈ M, V.heap.Live c)
    (hf : ∀ c ∈ M, ∀ o, V.heap c = some o → RcRange (f o.1.rc))
    (h : MarkWrites M f V rd V' rd') {x : α} {p : Nat} (hx : LeanRepr.boxed V.heap x p) :
    ValueAt A rd' p x ∧ LeanRepr.boxed V'.heap x p := by
  have hV' := hV.markWrites hM hf h
  have hb : LeanRepr.boxed V'.heap x p := by rw [h.1]; exact LeanRepr.Local.markRc hx
  exact ⟨⟨V'.heap, hV'.1.toView, hb⟩, hb⟩

/-- `lean_mark_mt` keeps every value. -/
theorem MarkMt.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF A rd)
    (h : MarkMt w V rd (.ok (V', rd'))) {x : α} {p : Nat} (hx : LeanRepr.boxed V.heap x p) :
    ValueAt A rd' p x ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨M, hM, hw⟩ := h
  exact hw.valueAt hV (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun c _ o ho => markMtRc_range (Obj.rcRange (hV.1.objAt ho).2.1)) hx

/-- `lean_mark_persistent` keeps every value. -/
theorem MarkPersistent.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF A rd)
    (h : MarkPersistent w V rd (.ok (V', rd'))) {x : α} {p : Nat} (hx : LeanRepr.boxed V.heap x p) :
    ValueAt A rd' p x ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨M, hM, hw⟩ := h
  exact hw.valueAt hV (fun c hc => by obtain ⟨o, ho, -⟩ := hM.live hc; simp [LeanHeap.Live, ho])
    (fun _ _ _ _ => by simp [RcRange, Layout.intMin, Layout.intMax]) hx

/-- `lean_mark_mt` keeps `RCSoundMT` when every count it marks negates
above the sticky band: each becomes a multi-threaded count of as many
references, and the references in the heap do not change. -/
theorem MarkMt.rcSoundMT {ext : Nat → Nat} (hS : RCSoundMT V.heap ext)
    (hdom : ∀ M, MarkSet isUnshared V.heap w M → ∀ c ∈ M, ∀ o, V.heap c = some o →
      0 < o.1.rc ∧ Layout.rcStickyDrop < -o.1.rc)
    (h : MarkMt w V rd (.ok (V', rd'))) : RCSoundMT V'.heap ext := by
  obtain ⟨M, hM, rfl, -⟩ := h
  obtain ⟨S, hSup, hc⟩ := hS
  refine ⟨S, hSup.markRc, fun a o' n ha hn => ?_⟩
  obtain ⟨o, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ha
  rw [edgesFrom_markRc]
  refine hc a o n h0 ?_
  rw [hrc] at hn
  split at hn
  · next haM =>
    obtain ⟨h1, h2⟩ := hdom M hM a haM o h0
    rw [(markMtRc_logical h1 h2).2.1] at hn; exact hn
  · exact hn

/-- In its domain, `lean_mark_mt` makes every count it marks the
multi-threaded count of exactly the references to the object, in the
heap and held outside it: the marked region is `RCSoundMT` with no
slack. -/
theorem MarkMt.exact {ext : Nat → Nat} (hpre : MarkMtPre ext w V)
    (h : MarkMt w V rd (.ok (V', rd'))) :
    ∃ M S, MarkSet isUnshared V.heap w M ∧ Support V'.heap S ∧ ∀ c ∈ M, ∃ o' n,
      V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = some n ∧ o'.1.rc < 0 ∧
      (n : Int) = edgesFrom V'.heap S c + ext c := by
  obtain ⟨M, hM, rfl, -⟩ := h
  obtain ⟨-, S, hSup, hc⟩ := hpre
  refine ⟨M, S, hM, hSup.markRc, fun c hcM => ?_⟩
  obtain ⟨o, ho, -⟩ := hM.live hcM
  obtain ⟨h1, h2, he⟩ := hc M hM c hcM o ho
  obtain ⟨hm, hl, hst, -⟩ := markMtRc_logical h1 h2
  refine ⟨_, o.1.rc.toNat, LeanHeap.markRc_of_mem hcM ho, by simp only; rw [hl, hst], ?_, ?_⟩
  · simp only; rw [hm]; omega
  · rw [edgesFrom_markRc]; omega

/-- After a marking, a reference from a marked object to a live object
is to one whose count satisfies `Q`, when `Q` holds of every count the
marking writes and of every count it does not mark: an unmarked target
fails `P`, by closure. -/
theorem MarkSet.refs_markRc {P : Int → Bool} {H : LeanHeap} {r : Nat} {M : List Nat}
    {f : Int → Int} (hM : MarkSet P H r M) {Q : Int → Prop}
    (hf : ∀ c ∈ M, ∀ o, H c = some o → Q (f o.1.rc)) (hP : ∀ rc, P rc = false → Q rc)
    {c : Nat} (hc : c ∈ M) {o' : Obj} (ho' : H.markRc M f c = some o') {b : Nat}
    (hb : b ∈ o'.2.refs) (hl : H.Live b) : ∃ ob, H.markRc M f b = some ob ∧ Q ob.1.rc := by
  obtain ⟨o, ho, hbo, -⟩ := LeanHeap.markRc_some ho'
  rw [hbo] at hb
  obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp hl
  by_cases hbM : b ∈ M
  · exact ⟨_, LeanHeap.markRc_of_mem hbM hob, hf b hbM ob hob⟩
  · refine ⟨ob, by rw [LeanHeap.markRc_of_not_mem hbM, hob], hP _ ?_⟩
    cases hp : P ob.1.rc
    · rfl
    · exact absurd (hM.closed c hc o ho b hb ob hob hp) hbM

/-- A marking keeps the global invariant when no count it writes to an
object outside `D` reads as a raw count other than its old one: every
count equation is kept, and nothing about references changes. -/
theorem GlobalCount.markRc {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalCount H held L D) {M : List Nat} {f : Int → Int}
    (hf : ∀ c ∈ M, c ∉ D → ∀ o n, H c = some o → rawCount (f o.1.rc) = some n →
      rawCount o.1.rc = some n) :
    GlobalCount (H.markRc M f) held L D := by
  obtain ⟨S, hS, hc, hnd, hDl, hU, hst⟩ := h
  refine ⟨S, hS.markRc, fun a o' n ha haD hn => ?_, hnd,
    fun a haD => LeanHeap.markRc_live.mpr (hDl a haD), fun a ha => ?_, fun src a => ?_⟩
  · obtain ⟨o, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ha
    rw [edgesFrom_markRc]
    rw [hrc] at hn
    split at hn
    · next haM => exact hc a o n h0 haD (hf a haM haD o n h0 hn)
    · exact hc a o n h0 haD hn
  · exact (hU a (ha.imp id LeanHeap.markRc_none.mp)).markRc
  · rw [refsCount_markRc]; exact hst src a

/-- `lean_mark_mt`, as one step (the quiescence premise, the module
docstring), keeps the global invariant, with nothing held or in flight
changed, and the view consistent, from a consistent view in which
`MarkQuiet` holds and every count it marks negates above the sticky
band: the raw count reads the new multi-threaded count as the old
single-threaded one. After it, every reference from a marked object is
to a live object outside the deletion worklist whose count is not
unshared: the marked region reaches no single-threaded object in one
step. -/
theorem GlobalInv.markMt {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalInv V held L D) (hV : V.WF A rd)
    (hq : ∀ M, MarkSet isUnshared V.heap w M → MarkQuiet V.heap D w M)
    (hdom : ∀ M, MarkSet isUnshared V.heap w M → ∀ c ∈ M, ∀ o, V.heap c = some o →
      0 < o.1.rc ∧ Layout.rcStickyDrop < -o.1.rc)
    (hm : MarkMt w V rd (.ok (V', rd'))) :
    GlobalInv V' held L D ∧ V'.WF A rd' ∧ ∃ M, MarkSet isUnshared V.heap w M ∧ ∀ c ∈ M, ∀ o',
      V'.heap c = some o' → ∀ b ∈ o'.2.refs, b ∉ D ∧
        ∃ ob, V'.heap b = some ob ∧ isUnshared ob.1.rc = false := by
  have hwf := MarkMt.wf hV hm
  obtain ⟨M, hM, rfl, -⟩ := hm
  refine ⟨⟨h.1.markRc fun c hc _ o n ho hn => ?_, h.2⟩, hwf, M, hM, fun c hc o' ho' b hb => ?_⟩
  · obtain ⟨h1, h2⟩ := hdom M hM c hc o ho
    rw [(markMtRc_logical h1 h2).2.2.2] at hn; exact hn
  · obtain ⟨o, ho, hbo, -⟩ := LeanHeap.markRc_some ho'
    obtain ⟨hl, hbD⟩ := ((hq M hM).2 c hc).2 o ho b (hbo ▸ hb)
    refine ⟨hbD, hM.refs_markRc (Q := fun rc => isUnshared rc = false) (fun c hc o ho => ?_)
      (fun _ h => h) hc ho' hb hl⟩
    obtain ⟨h1, h2⟩ := hdom M hM c hc o ho
    rw [(markMtRc_logical h1 h2).1]
    have hns : ¬ -o.1.rc ≤ Layout.rcStuckSt := by
      simp only [Layout.rcStickyDrop, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax] at h2 ⊢
      omega
    simp [isUnshared, hns]
    omega

/-- `lean_mark_persistent`, as one step (the quiescence premise),
keeps the global invariant and the view consistent, from a consistent
view in which `MarkQuiet` holds and no `incPending` or `decPending` entry
is about a marked object, since no step of the invariant is the commit
of one onto a count of 0 (the module docstring). A persistent count is
not read. After it, every reference from a marked object is to a live
persistent object outside the deletion worklist. -/
theorem GlobalInv.markPersistent {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalInv V held L D) (hV : V.WF A rd)
    (hq : ∀ M, MarkSet hasRc V.heap w M → MarkQuiet V.heap D w M ∧
      ∀ c ∈ M, .incPending c ∉ L ∧ .decPending c ∉ L)
    (hm : MarkPersistent w V rd (.ok (V', rd'))) :
    GlobalInv V' held L D ∧ V'.WF A rd' ∧ ∃ M, MarkSet hasRc V.heap w M ∧ ∀ c ∈ M, ∀ o',
      V'.heap c = some o' → ∀ b ∈ o'.2.refs, b ∉ D ∧ ∃ ob, V'.heap b = some ob ∧ ob.1.rc = 0 := by
  have hwf := MarkPersistent.wf hV hm
  obtain ⟨M, hM, rfl, -⟩ := hm
  refine ⟨⟨h.1.markRc (M := M) (f := fun _ => 0) fun _ _ _ _ _ _ hn => by simp [rawCount] at hn,
    h.2⟩, hwf, M, hM, fun c hc o' ho' b hb => ?_⟩
  simp only at ho'
  obtain ⟨o, ho, hbo, -⟩ := LeanHeap.markRc_some ho'
  obtain ⟨hl, hbD⟩ := ((hq M hM).1.2 c hc).2 o ho b (hbo ▸ hb)
  exact ⟨hbD, hM.refs_markRc (Q := fun rc => rc = 0) (fun _ _ _ _ => rfl)
    (fun rc h => by simpa [hasRc] using h) hc ho' hb hl⟩

/-- `MarkWrites` is satisfiable: writing the marked counts one after
another, at addresses whose counts are apart, gives the bytes it
describes. -/
theorem markWrites_exists (V : AllocView) (rd : ByteReader) (f : Int → Int) {M : List Nat}
    (hap : M.Pairwise fun c d => c + 4 ≤ d ∨ d + 4 ≤ c) :
    ∃ rd', MarkWrites M f V rd { V with heap := V.heap.markRc M f } rd' := by
  let bs (c : Nat) : List UInt8 := rcBytes (f (((V.heap c).map (·.1.rc)).getD 0))
  have hlen (c : Nat) : (bs c).length = 4 := by simp [bs, rcBytes]
  suffices key : ∃ rd', (∀ x, (∀ c ∈ M, x < c ∨ c + 4 ≤ x) → rd' x = rd x) ∧
      ∀ c ∈ M, BytesAt rd' c (bs c) by
    obtain ⟨rd', h1, h2⟩ := key
    refine ⟨rd', rfl, h1, fun c hc o ho => ?_⟩
    have := h2 c hc; simp only [bs, ho, Option.map_some, Option.getD_some] at this; exact this
  induction M with
  | nil => exact ⟨rd, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons c M ih =>
    obtain ⟨hc, hM⟩ := List.pairwise_cons.mp hap
    obtain ⟨rd₁, h1, h2⟩ := ih hM
    have hw := writeBytes_writesOnly rd₁ c (bs c)
    rw [hlen] at hw
    refine ⟨writeBytes rd₁ c (bs c), fun x hx => ?_, fun d hd => ?_⟩
    · rw [hw x (hx c List.mem_cons_self)]
      exact h1 x fun d hd => hx d (List.mem_cons_of_mem _ hd)
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact writeBytes_bytesAt _ _ _
      · intro i hi
        rw [hlen] at hi
        rw [hw _ (by rcases hc d hd with h | h <;> omega)]
        exact h2 d hd i (by rw [hlen]; exact hi)

/-! ### Persistent objects are never freed -/

theorem incRefN_zero (n : Nat) : incRefN 0 n = 0 := by
  have hu : ¬ isUnstuckMt 0 = true := by decide
  simp only [incRefN, incRefHugeN, Int.lt_irrefl, ite_false, incRefHugeMt_of_not hu, hu,
    Bool.false_eq_true]
  split <;> rfl

theorem decRef_zero : decRef 0 = some 0 := by decide

theorem decRefCold_zero : decRefCold 0 = some 0 := by decide

theorem decN_zero (k : Nat) : decN 0 k = some 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [decN, ih, decRef_zero]

/-- A drop of a persistent object writes nothing (`lean_dec_ref`, and
`lean_dec_ref_cold`, whose `lean_is_never_freed` holds at 0). -/
theorem DropBy.persistent {f : Int → Option Int} (hf : f 0 = some 0) {a : Nat} {o : Obj}
    (ho : V.heap a = some o) (h0 : o.1.rc = 0) (h : DropBy f a V rd (.ok (V', rd'))) :
    V' = V ∧ rd' = rd := by
  obtain ⟨o', ho', hm⟩ := h
  rw [ho] at ho'; cases ho'
  rw [h0, hf] at hm
  simpa using hm

theorem DecRef.persistent {a : Nat} {o : Obj} (ho : V.heap a = some o) (h0 : o.1.rc = 0)
    (h : DecRef a V rd (.ok (V', rd'))) : V' = V ∧ rd' = rd :=
  DropBy.persistent decRef_zero ho h0 h

theorem DecRefCold.persistent {a : Nat} {o : Obj} (ho : V.heap a = some o) (h0 : o.1.rc = 0)
    (h : DecRefCold a V rd (.ok (V', rd'))) : V' = V ∧ rd' = rd :=
  DropBy.persistent decRefCold_zero ho h0 h

/-- No deletion frees a persistent object, wherever it is in the graph:
no number of drops exhausts a count of 0. -/
theorem Deletion.not_persistent {H H' : LeanHeap} {a : Nat} {F : List Nat}
    (hD : Deletion H a F H') {c : Nat} (hc : c ∈ F) {o : Obj} (ho : H c = some o) :
    o.1.rc ≠ 0 := by
  intro h0
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨o', ho', hn⟩ := hD.order i hi
  rw [ho] at ho'; cases ho'
  rw [h0, decN_zero] at hn; cases hn

/-- Nobody has the right to free a persistent object. -/
theorem FreeRight.not_persistent {ext own : Nat → Nat} {p : Nat} (h : FreeRight V ext own p)
    {o : Obj} (ho : V.heap p = some o) : o.1.rc ≠ 0 := by
  obtain ⟨-, -, o', ho', h1, -⟩ := h
  rw [ho] at ho'; cases ho'; omega

/-- After `lean_mark_persistent`, every marked object is persistent, and
keeps its allocation record. -/
theorem MarkPersistent.persistent (h : MarkPersistent w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet hasRc V.heap w M ∧ V'.blocks = V.blocks ∧ V'.pending = V.pending ∧
      ∀ c ∈ M, ∃ o', V'.heap c = some o' ∧ o'.1.rc = 0 := by
  obtain ⟨M, hM, rfl, -⟩ := h
  refine ⟨M, hM, rfl, rfl, fun c hc => ?_⟩
  obtain ⟨o, ho, -⟩ := hM.live hc
  exact ⟨({ o.1 with rc := 0 }, o.2), LeanHeap.markRc_of_mem (f := fun _ => 0) hc ho, rfl⟩

/-- After `lean_mark_persistent`, nobody has the right to free a marked
object, and neither a drop of it nor a deletion elsewhere frees it. -/
theorem MarkPersistent.never_freed (h : MarkPersistent w V rd (.ok (V', rd'))) :
    ∃ M, MarkSet hasRc V.heap w M ∧ ∀ c ∈ M,
      (∀ ext own, ¬ FreeRight V' ext own c) ∧
      (∀ V'' rd'', DecRef c V' rd' (.ok (V'', rd'')) → V'' = V' ∧ rd'' = rd') ∧
      (∀ a F H'', Deletion V'.heap a F H'' → c ∉ F) := by
  obtain ⟨M, hM, -, -, hp⟩ := MarkPersistent.persistent h
  refine ⟨M, hM, fun c hc => ?_⟩
  obtain ⟨o', ho', h0⟩ := hp c hc
  exact ⟨fun _ _ hf => hf.not_persistent ho' h0, fun _ _ hd => DecRef.persistent ho' h0 hd,
    fun _ _ _ hD hcF => hD.not_persistent hcF ho' h0⟩

end Contracts

end LeanObjectModel
