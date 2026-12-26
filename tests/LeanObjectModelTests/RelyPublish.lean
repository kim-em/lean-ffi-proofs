/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps

/-!
# Safe publication from a run's own bytes

`RelySteps.lean`'s run (another thread's drop of a constructor `P`,
which frees it and decrements the shared box `B`, then the call's
increment of `B`), from bytes laid out at entry:
- `GRun.valueAt_run` reads `7` through the run's own bytes at the end,
  with no publication premise; the run's bytes are safely published on
  the box's footprint, as protected and as reached
  (`GRun.safelyPublished_run`, `GRun.safelyPublished_reach`);
- the visibility premise `ReaderAgrees`: a reader holding only the box's
  tag byte and payload (`RelySteps.view`), which differs from the run's
  bytes at the box's `m_rc`, outside the stable footprint, satisfies it,
  and reads `7` by `GRun.valueAt_agrees`; one that also differs at a
  payload byte fails it;
- the visibility premise is along the cut-down heap's stable footprint:
  an array holding the tagged scalar `lean_box(0)` (the word `1`), in a
  heap that also has an object at address `1` (no layout allows it; the
  atomic model's heaps do not exclude it), is read by
  `Interleaved.valueAt_rc_agrees` through a reader that differs from the
  encoding at that object's tag byte, which the whole heap's stable
  footprint, but not the cut-down heap's, holds;
- the layout is asked off the deletion list only: another thread's drop
  paused with a child queued on the deletion worklist, its header
  zeroed by `set_next` (`m_rc` and `m_cs_sz` 0), beside an unrelated
  box the call holds. No reader lays out the whole view (the child's
  `m_cs_sz` is not its size), but the state is laid out off the
  deletion list (`GState.Laid`), and `GRun.valueAt_run` reads the box on
  a run of no step;
- the layout is asked only of what the call may see: another thread
  midway through `lean_string_push` on its exclusive string `"x"`, the
  new character written over the old NUL, `m_size` not yet updated,
  beside a box the call holds. No such bytes are laid out off the
  deletion list alone (the string's NUL is gone), but the state is laid
  out off the deletion list and what the call may not see
  (`RunState.Laid`), and `GRun.valueAt_run` reads the box on a run of no
  step;
- a borrowed field: `RelySteps.lean`'s `Retain` fixture, the box the
  field of a constructor the caller holds, `hf` 0 at the box, read by
  `GRun.valueAt_run` through its visibility; and the same with the box
  single-threaded (count 1), no root of `Visible`, so that the read
  goes through the constructor's owning edge;
- a marking's domain checks the bytes of what it tests: an empty
  constructor whose ghost count is persistent but whose bytes encode 1,
  a no-op for both ghost walks, laid out off the unmarked objects but
  rejected by `EnvMark`'s domain for its root; and a constructor at
  count 1 whose child's ghost count is persistent but whose bytes encode
  1, both ghost walks marking the root alone: every other premise of
  both `EnvMark` constructors holds, and so does the layout of the
  marked objects alone, but `EnvMark` rejects the step for the skipped
  child.
-/

namespace LeanObjectModelTests.RelyPublish

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.RelySteps

private abbrev A : AddrProfile := .aarch64_va48

/-- **A protected value read through the run's own bytes**, with no
publication premise: the bytes at entry encode the heap (`wf₀`), so
they are laid out, and the run keeps that. -/
example : ∃ rd, ValueAt A (s₂ rd).g.rd 0x40 (7 : UInt64) ∧
    SafelyPublished A (s₂ rd).g.V.heap 0x40 (s₂ rd).g.rd := by
  obtain ⟨rd, hV⟩ := wf₀
  exact ⟨rd, ((run hV).valueAt_run_held (discipline₀ rd) (.of_laid hV.laid) (fun _ => by decide)
      (fun _ h => h) boxed₀).1,
    (run hV).safelyPublished_run (discipline₀ rd) (.of_laid hV.laid) (fun _ => .of_held (by decide))⟩

/-- The box is reached by the call at the end (it holds a reference),
so the run's bytes are published on its footprint as a reached object
too, with nothing asked of `Q`. -/
example : ∃ rd, SafelyPublished A (s₂ rd).g.V.heap 0x40 (s₂ rd).g.rd := by
  obtain ⟨rd, hV⟩ := wf₀
  exact ⟨rd, (run hV).safelyPublished_reach (discipline₀ rd) (.of_laid hV.laid)
    (.root (.inl (by simp [s₂, mine, caller, heldOf])))⟩

/-- The box's stable footprint in the final heap: the box alone. -/
theorem reaches_box {a : Nat} (h : H₂.Reaches (· = 0x40) a) : a = 0x40 := by
  induction h with
  | root h => exact h
  | step _ ho hb ih =>
    subst ih; cases ho
    simp [RelySteps.box, ObjBody.stableFields] at hb

/-- The bytes `EncodesView` reads of the box: its tag byte and its eight
payload bytes. -/
theorem stableFootBytes_box {x : Nat} (h : StableFootBytes H₂ 0x40 x) :
    0x47 ≤ x ∧ x < 0x50 := by
  obtain ⟨a, o, hr, ho, ⟨off, bs⟩, hs, h1, h2⟩ := h
  obtain rfl := reaches_box hr
  cases ho
  simp [RelySteps.box, Obj.footprint] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Layout.offTag, Layout.ctorObjsOff, wordBytes] at h1 h2 ⊢ <;> omega

/-- The run's bytes at the end hold the box's tag byte and payload. -/
theorem run_bytes {rd : ByteReader} (hV : V₀.WF A rd) :
    (s₂ rd).g.rd 0x47 = some 0 ∧
      ∀ i, i < 8 → (s₂ rd).g.rd (0x48 + i) = (leBytes 8 7)[i]? := by
  have hf := (((run hV).laid (discipline₀ rd) (.of_laid hV.laid)).1.objAt (a := 0x40)
    (o := RelySteps.box (-3)) rfl
    (fun h => h.elim (by simp [s₂]) fun hv =>
      hv (.root (.inl (by simp [s₂, mine, caller, heldOf]))))).footAt
  have h1 := hf (Layout.offTag, [UInt8.ofNat (RelySteps.box (-3)).1.tag]) (by simp [RelySteps.box, Obj.footprint])
  have h2 := hf (Layout.ctorObjsOff, wordBytes [] ++ leBytes 8 7) (by simp [RelySteps.box, Obj.footprint])
  refine ⟨by simpa [RelySteps.box, Layout.offTag] using h1 0 (by simp), fun i hi => ?_⟩
  have := h2 i (by simpa [wordBytes] using hi)
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simpa [Layout.ctorObjsOff, wordBytes, Nat.add_assoc] using this

/-- **A reader differing from the run's bytes only outside the stable
footprint satisfies the visibility premise**: `view` holds no `m_rc`
byte, where the run's bytes hold the box's count; it agrees on the tag
byte and the payload, and `GRun.valueAt_agrees` reads `7` through it. -/
example : ∃ rd, view 0x40 ≠ (s₂ rd).g.rd 0x40 ∧ ReaderAgrees (s₂ rd).g.V.heap 0x40 view (s₂ rd).g.rd ∧
    ValueAt A view 0x40 (7 : UInt64) := by
  obtain ⟨rd, hV⟩ := wf₀
  obtain ⟨ht, hp⟩ := run_bytes hV
  have hag : ReaderAgrees (s₂ rd).g.V.heap 0x40 view (s₂ rd).g.rd := fun x hx => by
    obtain ⟨h1, h2⟩ := stableFootBytes_box hx
    by_cases e : x = 0x47
    · subst e; rw [ht]; rfl
    · have hi : x - 0x48 < 8 := by omega
      have := hp (x - 0x48) hi
      rw [show 0x48 + (x - 0x48) = x by omega] at this
      rw [this]
      simp only [view, e, ite_false, show 0x48 ≤ x ∧ x < 0x50 from ⟨by omega, h2⟩, and_self, ite_true]
  refine ⟨rd, fun h => ?_, hag,
    ((run hV).valueAt_agrees (discipline₀ rd) (.of_laid hV.laid) (fun _ => .of_held (by decide))
      (fun _ h => h) boxed₀
      (((run hV).readerAgrees_footOf_iff (discipline₀ rd) (.of_laid hV.laid)).mpr hag)).1⟩
  have hrc := setRcBytes_at (setRcBytes rd (-2)) (-3) 0 (by simp [rcBytes])
  simp only [Nat.add_zero] at hrc
  have : (s₂ rd).g.rd 0x40 = some _ := hrc
  rw [this] at h
  simp [view] at h

/-- `view` with its first payload byte changed. -/
def view' : ByteReader := fun x => if x = 0x48 then some 0xff else view x

/-- **A reader differing from the run's bytes at a footprint byte fails
the visibility premise**: the first payload byte, `7` in the run's
bytes. -/
example : ∃ rd, ¬ ReaderAgrees (s₂ rd).g.V.heap 0x40 view' (s₂ rd).g.rd := by
  obtain ⟨rd, hV⟩ := wf₀
  refine ⟨rd, fun hag => ?_⟩
  have hx : StableFootBytes (s₂ rd).g.V.heap 0x40 0x48 :=
    ⟨0x40, RelySteps.box (-3), .root rfl, rfl, (Layout.ctorObjsOff, wordBytes [] ++ leBytes 8 7),
      by simp [RelySteps.box, Obj.footprint], by simp [Layout.ctorObjsOff],
      by simp [Layout.ctorObjsOff, wordBytes]⟩
  have e := hag 0x48 hx
  rw [(run_bytes hV).2 0 (by decide)] at e
  simp [view', leBytes] at e

namespace Spurious

/-- A multi-threaded one-element array of `false`, `lean_box(0)`, the
word `1`. -/
def arr : Obj := (⟨-1, 0, 0, Layout.tagArray⟩, .array 1 [1])

/-- A constructor at address `1`, a tagged scalar's: no layout allows
it, but a `LeanHeap` may hold it. -/
def junk : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

abbrev H : LeanHeap := .ofList [(0x40, arr), (1, junk)]

abbrev Hc : LeanHeap := .ofList [(0x40, arr)]

/-- The array refers to nothing: its element is a scalar. -/
theorem footprint {a : Nat} (h : Footprint H 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    simp [LeanHeap.ofList, arr] at ho
    subst ho
    simp [ObjBody.refs, ObjBody.fields, IsScalar] at hb

/-- The cut-down heap is the array alone. -/
theorem footOf_H : H.footOf 0x40 = Hc := by
  funext a
  unfold LeanHeap.footOf
  by_cases h : a = 0x40
  · subst h
    have hf : Footprint H 0x40 0x40 := Reachable.root ⟨rfl, by decide⟩
    simp only [hf, ite_true]; rfl
  · have hc : Hc a = none := by
      have hb : (a == 0x40) = false := beq_false_of_ne h
      simp [LeanHeap.ofList, List.lookup, hb]
    rw [hc]
    split
    · exact absurd (footprint ‹_›) h
    · rfl

/-- The cut-down heap's stable footprint bytes are the array's: none
below `0x40`. -/
theorem stableFootBytes_cut {x : Nat} (h : StableFootBytes (H.footOf 0x40) 0x40 x) : 0x40 ≤ x := by
  rw [footOf_H] at h
  obtain ⟨a, o, -, ho, ⟨off, bs⟩, -, h1, -⟩ := h
  by_cases e : a = 0x40
  · omega
  · have hb : (a == 0x40) = false := beq_false_of_ne e
    simp [LeanHeap.ofList, List.lookup, hb] at ho

/-- The whole heap's stable footprint holds the spurious object's tag
byte, at `1 + 7`: the array's element `1` is a stable edge to it. -/
theorem stableFootBytes_junk : StableFootBytes H 0x40 8 :=
  ⟨1, junk, .step (.root rfl) (o := arr) rfl (by simp [arr, ObjBody.stableFields]), rfl,
    (Layout.offTag, [0]), by simp [junk, Obj.footprint], by simp [Layout.offTag],
    by simp [Layout.offTag]⟩

theorem boxed : LeanRepr.boxed H #[false] 0x40 :=
  ⟨by decide, arr.1, 1, [1], rfl, rfl, rfl, fun i hw _ => by
    simp at hw; subst hw; rfl⟩

/-- **The visibility premise ignores bytes outside the cut-down heap**:
a reader that differs from an encoding of the cut-down heap at the
spurious object's tag byte agrees with it along the cut-down heap's
stable footprint, not along the whole heap's, and the call reads
`#[false]` through it. -/
example : ∃ rd rd', ReaderAgrees (H.footOf 0x40) 0x40 rd rd' ∧ ¬ ReaderAgrees H 0x40 rd rd' ∧
    ValueAt A rd 0x40 #[false] := by
  obtain ⟨rd', hE, -⟩ := HeapListOK.encodes_within (A := A) (l := [(0x40, arr)]) (by decide)
    (by decide)
  let rd : ByteReader := fun x => if x = 8 then (if rd' 8 = some 0 then some 1 else some 0) else rd' x
  have hag : ReaderAgrees (H.footOf 0x40) 0x40 rd rd' := fun x hx => by
    have := stableFootBytes_cut hx
    simp only [rd, show x ≠ 8 by omega, ite_false]
  refine ⟨rd, rd', hag, fun h => ?_, ?_⟩
  · have e := h 8 stableFootBytes_junk
    simp only [rd, ite_true] at e
    split at e <;> simp_all
  · have hE : Encodes A (H.footOf 0x40) rd' := by rw [footOf_H]; exact hE
    exact (Interleaved.valueAt_rc_agrees (own := fun H₁ H₂ => H₂ = H₁) (hc := fun _ => 0)
      (fun H₁ H₂ (e : H₂ = H₁) => by subst e; exact RelyStrict.refl _ _) (.done _) boxed hE hag).1

end Spurious

namespace Queued

/-- A child of a freed parent, queued on the deletion worklist and not
yet popped: `set_next(child, nullptr)` has zeroed its `m_rc` and
`m_cs_sz`. -/
def child : Obj := (⟨0, 0, 0, 0⟩, .ctor [] [])

/-- The box, held by the call and its caller, and the queued child. -/
def l : List (Nat × Obj) := [(0x40, RelySteps.box (-2)), (0x80, child)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x80, 8)]⟩

def mine : Nat → Nat := heldOf [(0x40, 1)]

def caller : Nat → Nat := heldOf [(0x40, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

/-- The state: the child on the deletion list. -/
def s (rd : ByteReader) : RunState :=
  ⟨⟨V, rd, heldOf [(0x40, 2)], [], [0x80], [⟨none, [0x80], none⟩], [], [], [], []⟩, mine,
      fun _ => False, fun _ => False, none⟩

theorem discipline (rd : ByteReader) : Discipline Q caller (s rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv V (heldOf [(0x40, 2)]) [] [0x80] from
    ⟨globalCount_of_check (l := l) (hl := [(0x40, 2)]) (D := [0x80]) (by decide),
      fun a h => by
        obtain rfl : a = 0x80 := List.mem_singleton.mp h
        exact ⟨8, by simp [V]⟩⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine q + caller q ≤ heldOf [(0x40, 2)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [mine, caller, heldOf, List.lookup, beq_false_of_ne h]
  committed := RunState.committed_of_nil rfl fun q => by
    show mine q + caller q ≤ heldOf [(0x40, 2)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [mine, caller, heldOf, List.lookup, beq_false_of_ne h]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting a ha := by subst ha; show 0x40 ∉ [0x80]; decide
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions :=
    { perm := by simp [s, DelRun.nodes]
      active := by simp [s]
      queued := by simp [s]
      packed := by simp [s, Packable]
      kind := fun a ha o ho => by
        simp only [s, List.mem_singleton] at ha; subst ha; cases ho
        exact fun _ _ => ⟨nofun, nofun⟩ }
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- No reader lays out the whole view: the child's header is no
encoding (`Obj.WF` asks its `m_cs_sz` to be its size, 8). -/
theorem not_laid (rd : ByteReader) : ¬ V.Laid A rd := fun h =>
  absurd (h.1.objAt (a := 0x80) (o := child) rfl).2.1 (by decide)

/-- **Laid out off the deletion list**: a reader encoding the box. -/
theorem laid : ∃ rd, (s rd).g.Laid A := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := [(0x40, RelySteps.box (-2))])
    (by decide) (by decide)
  have hb := h.objAt (a := 0x40) (o := RelySteps.box (-2)) rfl
  have mem : ∀ {a o}, LeanHeap.ofList l a = some o →
      (a = 0x40 ∧ o = RelySteps.box (-2)) ∨ (a = 0x80 ∧ o = child) := fun ha => by
    have := mem_of_lookup ha
    simpa [l] using this
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  have dis : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
    decide
  refine ⟨rd, ⟨fun a o ha hX => ?_, fun a o ha => ?_, fun a b oa ob ha hb' hne => ?_⟩,
    List.nodup_nil, by simp [s, V], by simp [s, V], fun b hbm => ?_, hW⟩
  · rcases mem ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb
    · exact absurd (by simp [s]) hX
  · rcases mem ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hb.1, by decide⟩
    · decide
  · exact dis (a, oa) (mem_of_lookup ha) (b, ob) (mem_of_lookup hb') hne
  · obtain ⟨k1, k2, k3⟩ := key b hbm
    unfold AllocView.BlockOK
    refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
    · cases hH : LeanHeap.ofList l b.1 with
      | none => rw [hH] at k1; cases k1
      | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
    · simp [s, V] at hq

theorem footprint {a : Nat} (h : Footprint V.heap 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    simp [V, LeanHeap.ofList, l, RelySteps.box] at ho
    subst ho
    simp [ObjBody.refs, ObjBody.fields] at hb

theorem boxed : LeanRepr.boxed V.heap (7 : UInt64) 0x40 :=
  ⟨by decide, (RelySteps.box (-2)).1, rfl, rfl, rfl⟩

/-- **`GRun.valueAt_run` with a queued node beside the box**, on a run
of no step: the call reads `7` through the state's own bytes. -/
example : ∃ rd, ValueAt A (s rd).g.rd 0x40 (7 : UInt64) := by
  obtain ⟨rd, hV⟩ := laid
  exact ⟨rd, ((GRun.done (own := OwnStep A [] Q caller) (env := OtherStep A [] Q caller) (s rd)).valueAt_run_held
    (discipline rd) hV.runLaid (fun _ => by decide) (fun _ h => footprint h) boxed).1⟩

end Queued

namespace StringPush

/-- Another thread's exclusive string `"x"`, capacity 8: `m_size` 2 (the
character and its NUL), the NUL at `0x80 + 32 + 1 = 0xa1`. -/
def str : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 8 1 [0x78])

/-- The box, held by the call and its caller, and the other thread's
string. -/
def l : List (Nat × Obj) := [(0x40, RelySteps.box (-2)), (0x80, str)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 16), (0x80, 40)]⟩

def mine : Nat → Nat := heldOf [(0x40, 1)]

def caller : Nat → Nat := heldOf [(0x40, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

/-- The bytes midway through the other thread's `lean_string_push(s,
'y')` (lean.h:1642-1663): the new character written over the old NUL
at `0xa1`, `m_size` still 2. -/
def rd : ByteReader := fun x => if x = 0xa1 then some 0x79 else readerOf l x

/-- The state: the other thread holds its string's one reference. -/
def s (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf [(0x40, 2), (0x80, 1)], [], [], [], [], [], [], []⟩, mine,
    fun _ => False, fun _ => False, none⟩

theorem discipline (rd : ByteReader) : Discipline Q caller (s rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv V (heldOf [(0x40, 2), (0x80, 1)]) [] [] from
    ⟨globalCount_of_check (l := l) (hl := [(0x40, 2), (0x80, 1)]) (D := []) (by decide),
      fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mine q + caller q ≤ heldOf [(0x40, 2), (0x80, 1)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [mine, caller, heldOf, List.lookup, beq_false_of_ne h]
  committed := RunState.committed_of_nil rfl fun q => by
    show mine q + caller q ≤ heldOf [(0x40, 2), (0x80, 1)] q
    by_cases h : q = 0x40
    · subst h; decide
    · simp [mine, caller, heldOf, List.lookup, beq_false_of_ne h]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting a ha := by subst ha; show 0x40 ∉ ([] : List Nat); decide
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- Every object of the state is the box or the string. -/
theorem mem {a : Nat} {o : Obj} (ha : LeanHeap.ofList l a = some o) :
    (a = 0x40 ∧ o = RelySteps.box (-2)) ∨ (a = 0x80 ∧ o = str) := by
  have := mem_of_lookup ha
  simpa [l] using this

/-- The call may not see the string: neither it nor its caller holds a
reference to it, it is single-threaded, and nothing refers to it. -/
theorem not_visible (rd : ByteReader) : ¬ Visible caller (s rd) 0x80 :=
  Visible.not_of (P := (· = 0x80))
    (fun z hz => by
      subst hz
      refine ⟨by simp [s, mine, caller, heldOf], fun o ho _ => ?_⟩
      cases ho; decide)
    (fun z w ow hz hw hlt => by
      subst hz
      rcases mem hw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        simp [RelySteps.box, str, ObjBody.refs, ObjBody.fields] at hlt)
    rfl

/-- **Laid out off the deletion list and what the call may not see**:
the box is encoded in the mid-update bytes, the string is not. -/
theorem laid : (s rd).Laid A caller := by
  have hb : ObjAt A rd 0x40 (RelySteps.box (-2)) := by decide
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  have dis : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
    decide
  have hW : rd.Within A :=
    (HeapListOK.readerOf_within (A := A) (l := l) (by decide)).of_agree (p := 0xa1) (n := 1)
      (fun x hx => by simp only [rd]; rw [ite_eq_right (by omega)]) (by decide)
  refine ⟨⟨fun a o ha hX => ?_, fun a o ha => ?_, fun a b oa ob ha hb' hne => ?_⟩,
    List.nodup_nil, by simp [s, V], by simp [s, V], fun b hbm => ?_, hW⟩
  · rcases mem ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb
    · exact absurd (.inr (not_visible rd)) hX
  · rcases mem ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hb.1, by decide⟩
    · decide
  · exact dis (a, oa) (mem_of_lookup ha) (b, ob) (mem_of_lookup hb') hne
  · obtain ⟨k1, k2, k3⟩ := key b hbm
    unfold AllocView.BlockOK
    refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
    · cases hH : LeanHeap.ofList l b.1 with
      | none => rw [hH] at k1; cases k1
      | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
    · simp [s, V] at hq

/-- **Not laid out off the deletion list alone**: any bytes with the new
character at the old NUL's place encode no string `"x"` there, and the
deletion list is empty. -/
theorem not_laid (rd' : ByteReader) (h : rd' 0xa1 = some 0x79) : ¬ (s rd').g.Laid A := fun hl => by
  obtain ⟨-, -, -, -, -, -, hnul⟩ := hl.1.objAt (a := 0x80) (o := str) rfl (by simp [s])
  have := hnul 1 (by decide)
  rw [show 0x80 + Layout.stringDataOff + 1 = 0xa1 by decide] at this
  have e : rd' 0xa1 = some 0 := this
  rw [h] at e
  simp at e

theorem footprint {a : Nat} (h : Footprint V.heap 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    simp [V, LeanHeap.ofList, l, RelySteps.box] at ho
    subst ho
    simp [ObjBody.refs, ObjBody.fields] at hb

theorem boxed : LeanRepr.boxed V.heap (7 : UInt64) 0x40 :=
  ⟨by decide, (RelySteps.box (-2)).1, rfl, rfl, rfl⟩

/-- **`GRun.valueAt_run` beside another thread's string push in
progress**, on a run of no step: the call reads `7` through the state's
own bytes. -/
example : ValueAt A (s rd).g.rd 0x40 (7 : UInt64) :=
  ((GRun.done (own := OwnStep A [] Q caller) (env := OtherStep A [] Q caller) (s rd)).valueAt_run_held
    (discipline rd) laid (fun _ => by decide) (fun _ h => footprint h) boxed).1

end StringPush

namespace Borrow

/-! `RelySteps.lean`'s `Retain` fixture with a reader encoding its heap:
the caller holds the constructor at `0x400`, whose field owns the only
reference to the protected box at `0x40`. A call borrowing that field
(`lean_ctor_get`, no retain) reads the box though the caller holds no
reference to it: the box is visible through the constructor's owning
edge. -/

def l : List (Nat × Obj) := [(0x400, RelySteps.P), (0x40, RelySteps.box (-1))]

abbrev hf : Nat → Nat := heldOf [(0x400, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

def V : AllocView := ⟨.ofList l, [], [(0x400, 16), (0x40, 16)]⟩

def s (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf [(0x400, 1)], [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

theorem discipline (rd : ByteReader) : Discipline Q hf (s rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := RelySteps.Retain.discipline.inv
  markHeld_le := RunState.markHeld_le_of_nil rfl RelySteps.Retain.discipline.held_ge
  committed := RelySteps.Retain.discipline.committed
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present := RelySteps.Retain.discipline.present
  notDeleting := RelySteps.Retain.discipline.notDeleting
  retained := RelySteps.Retain.discipline.retained
  owned := RelySteps.Retain.discipline.owned
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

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

theorem footprint {a : Nat} (h : Footprint V.heap 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    simp [V, LeanHeap.ofList, l, RelySteps.box, List.lookup] at ho
    subst ho
    simp [ObjBody.refs, ObjBody.fields] at hb

theorem boxed : LeanRepr.boxed V.heap (7 : UInt64) 0x40 :=
  ⟨by decide, (RelySteps.box (-1)).1, rfl, rfl, rfl⟩

/-- **A borrowed field read through the run's bytes**: the caller holds
no reference to the box (`hf 0x40 = 0`), yet it is visible, through the
held constructor's owning edge, and `GRun.valueAt_run` reads `7` on a
run of no step. -/
example : hf 0x40 = 0 ∧ ∃ rd, ValueAt A (s rd).g.rd 0x40 (7 : UInt64) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, ((GRun.done (own := OwnStep A [] Q hf) (env := OtherStep A [] Q hf) (s rd)).valueAt_run
    (discipline rd) (.of_laid hV.laid)
    (fun _ => .edge (.root (.inl (by rw [show (s rd).mine 0x400 = 0 from rfl]; decide)))
      (rfl : (s rd).g.V.heap 0x400 = some RelySteps.P)
      (by rw [show (s rd).g.L = [] from rfl]; decide) trivial)
    (fun _ h => footprint h) boxed).1⟩

end Borrow

namespace BorrowSt

/-! `Borrow` with the box single-threaded (count `1`, its one reference
the constructor's field): unshared, so not a root of `Visible`, and the
caller holds no reference to it. Its only route to visibility is the
held constructor's owning edge, and `GRun.valueAt_run` reads it through
that edge. -/

def l : List (Nat × Obj) := [(0x400, RelySteps.P), (0x40, RelySteps.box 1)]

abbrev hf : Nat → Nat := heldOf [(0x400, 1)]

abbrev Q : Nat → Prop := (· = 0x40)

def V : AllocView := ⟨.ofList l, [], [(0x400, 16), (0x40, 16)]⟩

def s (rd : ByteReader) : RunState := ⟨⟨V, rd, heldOf [(0x400, 1)], [], [], [], [], [], [], []⟩, fun _ => 0,
    fun _ => False, fun _ => False, none⟩

theorem heap_rc {a : Nat} {o : Obj} (ha : V.heap a = some o) : o.1.rc = 1 := by
  have := mem_of_lookup (l := l) ha
  simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

/-- No other thread reaches anything: the caller's is the only reference
held, and nothing is persistent. -/
theorem not_accessible (rd : ByteReader) (x : Nat) : ¬ Accessible hf (s rd) x := by
  intro h
  induction h with
  | root hr =>
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
    · exact absurd hr (by show ¬ 0 + hf _ < hf _; omega)
    · rw [heap_rc ho] at h0; cases h0
  | edge _ _ _ _ ih => exact ih

/-- Nothing is being deleted. -/
theorem not_delAccess (rd : ByteReader) (x : Nat) : ¬ DelAccess (s rd) x := by
  intro h
  induction h with
  | root hr => cases hr
  | edge _ _ _ _ ih => exact ih

theorem inv : GlobalInv V (heldOf [(0x400, 1)]) [] [] :=
  ⟨globalCount_of_check (l := l) (hl := [(0x400, 1)]) (by decide), fun _ h => by cases h⟩

theorem discipline (rd : ByteReader) : Discipline Q hf (s rd) where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := inv
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + heldOf [(0x400, 1)] q ≤ heldOf [(0x400, 1)] q
    omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + heldOf [(0x400, 1)] q ≤ heldOf [(0x400, 1)] q
    omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList _
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o _ ho h := by rw [heap_rc ho] at h; exact absurd h (by decide)
  owned a _ _ _ _ := ⟨not_accessible rd a, not_delAccess rd a⟩
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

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

theorem footprint {a : Nat} (h : Footprint V.heap 0x40 a) : a = 0x40 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hb ih =>
    subst ih
    simp [V, LeanHeap.ofList, l, RelySteps.box, List.lookup] at ho
    subst ho
    simp [ObjBody.refs, ObjBody.fields] at hb

theorem boxed : LeanRepr.boxed V.heap (7 : UInt64) 0x40 :=
  ⟨by decide, (RelySteps.box 1).1, rfl, rfl, rfl⟩

/-- The box is no root of `Visible`: the call and its caller hold no
reference to it, and its count is unshared. -/
example (rd : ByteReader) :
    ¬ (0 < (s rd).mine 0x40 + hf 0x40 ∨
      (∃ o, (s rd).g.V.heap 0x40 = some o ∧ isUnshared o.1.rc = false) ∧ 0x40 ∉ (s rd).g.D) := by
  rintro (h | ⟨⟨o, ho, hu⟩, -⟩)
  · exact absurd h (by show ¬ 0 < 0 + heldOf [(0x400, 1)] 0x40; decide)
  · rw [heap_rc ho] at hu; cases hu

/-- **A borrowed single-threaded field read through the owning edge**:
`GRun.valueAt_run` reads `7` on a run of no step, the box visible only
through the held constructor's edge. -/
example : hf 0x40 = 0 ∧ ∃ rd, ValueAt A (s rd).g.rd 0x40 (7 : UInt64) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨rd, hV⟩ := wf
  exact ⟨rd, ((GRun.done (own := OwnStep A [] Q hf) (env := OtherStep A [] Q hf) (s rd)).valueAt_run
    (discipline rd) (.of_laid hV.laid)
    (fun _ => .edge (.root (.inl (by rw [show (s rd).mine 0x400 = 0 from rfl]; decide)))
      (rfl : (s rd).g.V.heap 0x400 = some RelySteps.P)
      (by rw [show (s rd).g.L = [] from rfl]; decide) trivial)
    (fun _ h => footprint h) boxed).1⟩

end BorrowSt

namespace MarkRoot

/-! A marking's domain checks the bytes of the objects it tests, not
only of those it marks: an empty constructor at `0x40` whose ghost count
is persistent (`0`) but whose count bytes encode `1`. Both helpers'
walks over the ghost heap mark nothing, so a domain asking only the
marked objects' bytes would admit them as no-ops; the C helpers read
the count `1` and write it. `EnvMark`'s domain rejects the state for
the root `0x40`. -/

def ghost : Obj := (⟨0, 8, 0, 0⟩, .ctor [] [])

def inBytes : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def V : AllocView := ⟨.ofList [(0x40, ghost)], [], [(0x40, 8)]⟩

def rd : ByteReader := readerOf [(0x40, inBytes)]

/-- The bytes encode the count `1`. -/
example : ObjAt A rd 0x40 inBytes := by decide

theorem markSet (P : Int → Bool) (hP : P 0 = false) : MarkSet P V.heap 0x40 [] where
  nodup := List.nodup_nil
  sound _ h := by cases h
  root o ho h := by cases ho; exact absurd h (by rw [show ghost.1.rc = 0 from rfl, hP]; decide)
  closed _ h := by cases h

theorem writes (f : Int → Int) : MarkWrites [] f V rd V rd :=
  ⟨by
    show V = { V with heap := V.heap.markRc [] f }
    congr 1, fun _ _ => rfl, fun _ h => by cases h⟩

/-- The ghost walks mark nothing. -/
example : MarkMt 0x40 V rd (.ok (V, rd)) ∧ MarkPersistent 0x40 V rd (.ok (V, rd)) :=
  ⟨.of_ok ⟨[], markSet _ rfl, writes _⟩, .of_ok ⟨[], markSet _ rfl, writes _⟩⟩

/-- The marked objects' layout (none) holds. -/
theorem laid_marked : V.LaidOff A (· ∉ ([] : List Nat)) rd := by
  refine ⟨⟨fun a o ha hX => (hX (by simp)).elim, fun a o ha => ?_, fun a b oa ob ha hb hne => ?_⟩,
    List.nodup_nil, by simp [V], by simp [V], fun b hbm => ?_,
    HeapListOK.readerOf_within (by decide)⟩
  · have := mem_of_lookup ha
    simp at this; obtain ⟨rfl, rfl⟩ := this; decide
  · have := mem_of_lookup ha; have := mem_of_lookup hb
    simp_all
  · simp [V] at hbm; subst hbm
    unfold AllocView.BlockOK
    refine ⟨⟨ghost, rfl, by decide⟩, fun c oc hc hne => ?_, fun q hq => by simp [V] at hq, by decide⟩
    have := mem_of_lookup hc
    simp at this; exact absurd this.1 hne

/-- **Rejected**: the root's bytes are not its ghost object's. -/
example : ¬ V.LaidOff A (¬ MarkTested V.heap 0x40 [] ·) rd := fun h =>
  absurd (h.1.objAt (a := 0x40) (o := ghost) rfl fun h => h (.inl rfl)) (by decide)

end MarkRoot

namespace MarkChild

/-! A marking's domain checks the bytes of the children it tests and
skips, through `EnvMark` itself: a constructor at `0x400`, count `1`,
whose field is a child at `0x40` whose ghost count is persistent (`0`)
but whose bytes encode `1`. Both ghost walks mark the root alone
(`M = [0x400]`) and skip the child; the C helpers read the child's count
`1` and mark it too. Every premise of both `EnvMark` constructors but
the layout holds, and a layout premise asking only the marked objects'
bytes holds too, so a domain checking only `M` would admit the step;
`EnvMark` rejects it, for the skipped child (`MarkTested`'s child arm). -/

def root : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def ghost : Obj := (⟨0, 8, 0, 0⟩, .ctor [] [])

def inBytes : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x400, root), (0x40, ghost)]

def V : AllocView := ⟨.ofList l, [], [(0x400, 16), (0x40, 8)]⟩

def rd : ByteReader := readerOf [(0x400, root), (0x40, inBytes)]

def M : List Nat := [0x400]

def g : GState := ⟨V, rd, heldOf [(0x400, 1)], [], [], [], [], [], [], []⟩

/-- The bytes encode the root, and the child with the count `1`. -/
example : ObjAt A rd 0x400 root ∧ ObjAt A rd 0x40 inBytes := by decide

theorem refs_root {b : Nat} (hb : b ∈ root.2.refs) : b = 0x40 := by
  simp only [root, ObjBody.refs, ObjBody.fields] at hb
  exact List.mem_singleton.mp (List.mem_filter.mp hb).1

theorem heap_cases {a : Nat} {o : Obj} (ha : V.heap a = some o) :
    (a = 0x400 ∧ o = root) ∨ (a = 0x40 ∧ o = ghost) := by
  have := mem_of_lookup (l := l) ha
  simp only [l, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  exact this

/-- Both walks mark the root alone: the child's persistent ghost count is
neither unshared nor counted. -/
theorem markSet (P : Int → Bool) (h1 : P 1 = true) (h0 : P 0 = false) :
    MarkSet P V.heap 0x400 M where
  nodup := by decide
  sound c hc := by
    rw [List.mem_singleton.mp hc]; exact .root (o := root) rfl h1
  root _ _ _ := List.mem_singleton_self _
  closed c hc o ho b hb ob hob hP := by
    rw [List.mem_singleton.mp hc] at ho; cases ho
    rw [refs_root hb] at hob; cases hob
    rw [show ghost.1.rc = 0 from rfl, h0] at hP; cases hP

/-- The step's quiescence premise, of any marking set: every object and
its references are allocated, and nothing is being deleted. -/
theorem quiet (M' : List Nat) : MarkQuiet V.heap [] 0x400 M' := by
  refine ⟨fun _ => ⟨rfl, List.not_mem_nil⟩, fun c hc => ⟨List.not_mem_nil, fun o ho b hb => ?_⟩⟩
  refine ⟨?_, List.not_mem_nil⟩
  rcases heap_cases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [refs_root hb]; rfl
  · simp [ghost, ObjBody.refs, ObjBody.fields] at hb

theorem pre (P : Int → Bool) : MarkPre P 0x400 V :=
  ⟨.inr rfl, fun _ _ c _ o ho sz fs => by
    rcases heap_cases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [root, ghost]⟩

theorem support : Support V.heap [0x400, 0x40] :=
  ⟨by decide, fun a ha => by
    cases h : V.heap a with
    | none => rw [h] at ha; cases ha
    | some o => rcases heap_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp⟩

/-- Both ghost walks return, marking `M`. -/
theorem walks : ∃ V₁ rd₁ V₂ rd₂, MarkMt 0x400 V rd (.ok (V₁, rd₁)) ∧
    MarkPersistent 0x400 V rd (.ok (V₂, rd₂)) := by
  obtain ⟨rd₁, h₁⟩ := markWrites_exists V rd markMtRc (M := M) (by decide)
  obtain ⟨rd₂, h₂⟩ := markWrites_exists V rd (fun _ => 0) (M := M) (by decide)
  exact ⟨_, _, _, _, .of_ok ⟨M, markSet _ (by decide) (by decide), h₁⟩,
    .of_ok ⟨M, markSet _ (by decide) (by decide), h₂⟩⟩

/-- The layout of the marked objects alone (the root) holds. -/
theorem laid_marked : V.LaidOff A (· ∉ M) rd := by
  have hl : ∀ p ∈ l, (p.1 ∈ M → ObjAt A rd p.1 p.2) ∧ ObjAddrOK A p.1 p.2.extent ∧
      8 ≤ p.2.extent ∧ ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1 := by
    decide
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  refine ⟨⟨fun a o ha hX => (hl _ (mem_of_lookup ha)).1 (Decidable.of_not_not hX),
    fun a o ha => ⟨(hl _ (mem_of_lookup ha)).2.1, (hl _ (mem_of_lookup ha)).2.2.1⟩,
    fun a b oa ob ha hb hne => (hl _ (mem_of_lookup ha)).2.2.2 _ (mem_of_lookup hb) hne⟩,
    List.nodup_nil, by simp [V], by decide, fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

/-- **Admitted by a domain checking only `M`**: every premise of
`EnvMark.markMt` and of `EnvMark.markPersistent` but the layout holds at
`g`, and so does the layout of the marked objects alone in its place. -/
example : ∃ V₁ rd₁ V₂ rd₂,
    (g.V.LaidOff A (· ∉ M) g.rd ∧ MarkPre isUnshared 0x400 g.V ∧
      (∀ M', MarkSet isUnshared g.V.heap 0x400 M' → MarkQuiet g.V.heap g.D 0x400 M') ∧
      Support g.V.heap [0x400, 0x40] ∧ MarkSet isUnshared g.V.heap 0x400 M ∧
      MarkMt 0x400 g.V g.rd (.ok (V₁, rd₁))) ∧
    (g.V.LaidOff A (· ∉ M) g.rd ∧ MarkPre hasRc 0x400 g.V ∧
      (∀ M', MarkSet hasRc g.V.heap 0x400 M' → MarkQuiet g.V.heap g.D 0x400 M' ∧
        ∀ c ∈ M', .incPending c ∉ g.L ∧ .decPending c ∉ g.L) ∧
      MarkSet hasRc g.V.heap 0x400 M ∧ MarkPersistent 0x400 g.V g.rd (.ok (V₂, rd₂)) ∧
      ∀ c ∈ M, g.pendRel c = 0) := by
  obtain ⟨V₁, rd₁, V₂, rd₂, h₁, h₂⟩ := walks
  exact ⟨V₁, rd₁, V₂, rd₂,
    ⟨laid_marked, pre _, fun M' _ => quiet M', support, markSet _ (by decide) (by decide), h₁⟩,
    ⟨laid_marked, pre _, fun M' _ => ⟨quiet M', fun _ _ => ⟨List.not_mem_nil, List.not_mem_nil⟩⟩,
      markSet _ (by decide) (by decide), h₂, fun c _ => GState.pendRel_nil rfl c⟩⟩

/-- **Rejected by `EnvMark`**, either helper, whatever its result: the
skipped child is tested, and its bytes are not its ghost object's. -/
theorem rejected {V' : AllocView} {rd' : ByteReader} {L' : List InFlight} :
    ¬ EnvMark A M g V' rd' L' := by
  have key : ∀ w, ¬ g.V.LaidOff A (¬ MarkTested g.V.heap w M ·) g.rd := fun w h =>
    absurd (h.1.objAt (a := 0x40) (o := ghost) rfl fun h =>
      h (.inr (.inr ⟨0x400, List.mem_singleton_self _, root, rfl, by decide⟩))) (by decide)
  intro h
  cases h with
  | markMt h0 => exact key _ h0
  | markPersistent h0 => exact key _ h0

end MarkChild

end LeanObjectModelTests.RelyPublish
