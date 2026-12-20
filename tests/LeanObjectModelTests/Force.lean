/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.Closure

/-!
# Forcing a thunk, and waiting on a completed task (milestone 5)

Non-vacuity of `ThunkForce` and its domain: an unforced thunk whose
closure is the identity code (so forcing it computes `()`, the argument
`lean_box(0)`), with the thunk borrowed by the caller, is in
`ThunkForcePre`, and `lean_thunk_get_core` has an actual return there.
-/

namespace LeanObjectModelTests

open LeanObjectModel

def thunkHdr : ObjHdr := ⟨1, 24, 0, Layout.tagThunk⟩

/-- An unforced thunk at 0x80 whose closure is the identity closure at
0x40, both exclusive and allocator-backed. -/
def lazyView : AllocView :=
  ⟨LeanHeap.ofList [(0x40, (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])),
    (0x80, (thunkHdr, .sealed .thunk 24 [0, 0x40]))], [], [(0x40, 24), (0x80, 24)]⟩

/-- The view once the closure slot is cleared. -/
abbrev clearedView : AllocView := lazyView.setThunk 0x80 thunkHdr 24 0 0

theorem clearedView_heap (a : Nat) : clearedView.heap a =
    if a = 0x80 then some (thunkHdr, .sealed .thunk 24 [0, 0])
    else if a = 0x40 then some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) else none := by
  simp only [AllocView.setThunk, LeanHeap.set, lazyView, LeanHeap.ofList]
  by_cases h8 : a = 0x80
  · simp [h8]
  · by_cases h4 : a = 0x40
    · subst h4; simp
    · have e1 : (a == 0x40) = false := by simpa using h4
      have e2 : (a == 0x80) = false := by simpa using h8
      simp [h8, h4, List.lookup, e1, e2]

/-- Applying the identity closure to `lean_box(0)` in the cleared view:
the closure is freed and `lean_box(0)` returned. -/
theorem lazy_apply (E : RuntimeEnv) (rd : ByteReader) :
    Apply1 idSpecs E 0x40 (box 0) clearedView rd (.ok (box 0, clearedView.freeObj 0x40, rd)) := by
  have h40 : clearedView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) := by
    rw [clearedView_heap]; decide
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], h40, ?_⟩
  refine ⟨idSpec, rfl, clearedView.freeObj 0x40, rd, ?_, trivial, rfl, rfl, rfl⟩
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], h40, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 24, h40, by simp [lazyView, AllocView.setThunk], rfl, fun _ _ => rfl⟩

/-- Every return of that application is the identity's: `lean_box(0)`,
with the closure freed. -/
theorem lazy_apply_inv {E : RuntimeEnv} {rd rd₂ : ByteReader} {r : Nat} {V₂ : AllocView}
    (h : Apply1 idSpecs E 0x40 (box 0) clearedView rd (.ok (r, V₂, rd₂))) :
    r = box 0 ∧ V₂ = clearedView.freeObj 0x40 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux, List.length_cons, List.length_nil] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [clearedView_heap] at ho
  simp at ho
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
  have hcase : applyCase 0 1 1 = .exact := by decide
  simp only [List.length_nil, hcase] at h
  obtain ⟨spec, hs, V₁, rd₁, hrel, -, hpost⟩ := h
  simp [idSpecs] at hs
  subst hs
  obtain ⟨hr, rfl, -⟩ := hpost
  simp only [List.nil_append, List.cons.injEq, and_true] at hr
  obtain ⟨hdr', fn', ar', fixed', ho', hrel⟩ := hrel
  rw [clearedView_heap] at ho'
  simp at ho'
  obtain ⟨rfl, -⟩ := ho'
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hrel
  obtain ⟨-, -, -, -, rfl, -⟩ := hrel
  exact ⟨hr.symm, rfl⟩

/-- The caller's borrowed reference to the thunk. -/
def lazyExt : Nat → Nat := single 0x80

/-- `ThunkForcePre` is satisfiable: the thunk is in the domain. -/
theorem lazy_pre (E : RuntimeEnv) (rd : ByteReader) :
    ThunkForcePre idSpecs E lazyExt (fun _ => 0) 0x80 lazyView rd := by
  have h40v : lazyView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) := by
    decide
  refine ⟨thunkHdr, 24, 0x40, rfl, by decide, Or.inl (by decide), by decide,
    fun q hq => by
      rw [Reachable.eq_of_leaf h40v (by simp [ObjBody.refs, ObjBody.fields]) hq]; decide,
    fun rd₁ _ _ => ⟨?_, ?_⟩⟩
  · have hS : RCSoundMT clearedView.heap (fun q => lazyExt q + single 0x40 q) := by
      refine ⟨[0x40, 0x80], ⟨by decide, fun a ha => ?_⟩, fun a o n ha hn => ?_⟩
      · rw [clearedView_heap] at ha
        split at ha
        · simp_all
        · split at ha
          · simp_all
          · simp at ha
      · have he : edgesFrom clearedView.heap [0x40, 0x80] a = 0 := by
          simp [edgesFrom, clearedView_heap, ObjBody.refs, ObjBody.fields]
        rw [he, clearedView_heap] at *
        split at ha
        · cases ha; subst a; simp [rcKind, thunkHdr, RcKind.logical] at hn
          subst hn; decide
        · split at ha
          · cases ha; subst a; simp [rcKind, RcKind.logical] at hn
            subst hn; decide
          · cases ha
    have hown : OwnsRef clearedView (fun q => lazyExt q + single 0x40 q)
        (fun q => 0 + single 0x40 q) 0x40 :=
      ⟨hS, fun q => by simp, by simp [single]⟩
    refine ⟨by simp, hown, fun a ha => ?_, fun a ha hs => ?_, ⟨hown, ?_, fun c hc o ho _ => ?_⟩,
      ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], idSpec, ?_, rfl, rfl, fun _ _ _ => trivial⟩
    · simp only [List.count_cons, List.count_nil]
      by_cases h : a = 0x40
      · subst h; simp [single, box]
      · have : (box 0 == a) = false := by
          simp only [beq_eq_false_iff_ne]; intro e; exact ha (e ▸ box_isScalar 0)
        simp [h, this, single, Ne.symm h]
    · simp at ha; subst ha; exact absurd (box_isScalar 0) hs
    · simp [LeanHeap.Live, clearedView_heap]
    · have h40 : clearedView.heap 0x40 = some (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) := by
        rw [clearedView_heap]; decide
      have := Reachable.eq_of_leaf h40 (by simp [ObjBody.refs, ObjBody.fields]) hc
      subst this
      rw [h40] at ho; cases ho
      refine ⟨?_, by unfold Packable; decide, fun size fs => by simp⟩
      simp [AllocBacked, Obj.extent, Layout.closureObjsOff, lazyView, AllocView.setThunk]
    · rw [clearedView_heap]; decide
  · intro r V₂ rd₂ h
    obtain ⟨rfl, rfl⟩ := lazy_apply_inv h
    refine ⟨by decide, thunkHdr, ?_, rfl, rfl, Or.inl (by decide)⟩
    simp [AllocView.freeObj, LeanHeap.erase, clearedView_heap]

/-- `lean_thunk_get_core` on the thunk has an actual return: `lean_box(0)`,
the thunk forced to it. -/
theorem lazy_force (E : RuntimeEnv) (rd : ByteReader) :
    ∃ rd₁ rd', ThunkForce idSpecs E 0x80 lazyView rd
      (.ok (box 0, (clearedView.freeObj 0x40).setThunk 0x80 thunkHdr 24 (box 0) 0, rd')) ∧
      WordAt rd₁ (0x80 + 16) 0 := by
  let rd₁ := writeBytes rd (0x80 + 16) (leBytes 8 0)
  let rd' := writeBytes rd₁ (0x80 + 8) (leBytes 8 (box 0))
  have hw1 : WritesOnly rd rd₁ (0x80 + 16) 8 := by
    have := writeBytes_writesOnly rd (0x80 + 16) (leBytes 8 0); simpa using this
  have hw2 : WritesOnly rd₁ rd' (0x80 + 8) 8 := by
    have := writeBytes_writesOnly rd₁ (0x80 + 8) (leBytes 8 (box 0)); simpa using this
  refine ⟨rd₁, rd', ⟨thunkHdr, 24, 0x40, rfl, by decide, rd₁, hw1, writeBytes_bytesAt _ _ _,
    clearedView.freeObj 0x40, rd₁, thunkHdr, lazy_apply E rd₁, ?_, rfl, hw2,
    writeBytes_bytesAt _ _ _⟩, writeBytes_bytesAt _ _ _⟩
  simp [AllocView.freeObj, LeanHeap.erase, clearedView_heap]

/-- The thunk represents `fun () => ()`, unforced. -/
theorem lazy_unforced : IsUnforcedThunk idSpecs lazyView.heap 0x80 (fun (_ : Unit) => ()) := by
  refine ⟨by decide, thunkHdr, 24, 0x40, rfl, rfl, ?_, fun hc fn ar fixed ho => ?_⟩
  · refine ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, [], idSpec, rfl, rfl, by simp, rfl,
      ⟨fun _ => 0, fun _ aw V rd ext own _ hb hl hok => ⟨aw, V, rd, ext, own, hb, hl, hok,
        hok.1.hasRoom_zero⟩,
      fun _ aw V rd ext own _ _ hlive ⟨hV, hS, _, hle, hcnt⟩ =>
        ⟨trivial, .inl ⟨aw, V, rd, ⟨rfl, rfl, rfl⟩, hV, ?_, fun _ h _ => h, hlive⟩⟩⟩, ?_⟩
    · have : afterCall ext ([] ++ [aw]) aw = ext := by
        funext q
        simp only [afterCall, List.nil_append]
        by_cases hq : q = aw
        · subst hq
          by_cases hs : IsScalar q
          · simp [hs]
          · have := hcnt q hs; have := hle q
            simp only [List.nil_append, List.count_singleton_self] at *
            simp [hs]; omega
        · have hq' : ¬ aw = q := fun h => hq h.symm
          simp [hq, hq']
      rw [this]; exact hS
    intro x aw V rd r V' rd' _ hx hpost
    obtain ⟨h1, rfl, -⟩ := hpost
    simp only [List.nil_append, List.cons.injEq, and_true] at h1
    subst h1; exact hx
  · simp [lazyView, LeanHeap.ofList, List.lookup] at ho
    obtain ⟨rfl, -⟩ := ho; decide

/-- And so, by `thunkForce_correct`, its forcing returns `()`'s
representation and leaves it forced to `()`. -/
example (E : RuntimeEnv) (rd rd' : ByteReader) (r : Nat) (V' : AllocView)
    (h : ThunkForce idSpecs E 0x80 lazyView rd (.ok (r, V', rd'))) :
    r = box 0 ∧ IsForcedThunk V'.heap 0x80 () := by
  obtain ⟨V₂, hdr₂, size, -, -, hx, hfin⟩ :=
    thunkForce_correct (lazy_unforced) (lazy_pre E rd) h
  refine ⟨hx, (hfin fun a ha => ?_).2⟩
  exact absurd (hx ▸ box_isScalar 0) ha.not_isScalar

/-- A completed task at 0x80 holding `lean_box(3)`, with count 2. -/
def doneTask : AllocView :=
  .ofHeap (LeanHeap.ofList [(0x80, (⟨2, 24, 0, Layout.tagTask⟩, .sealed .task 24 [box 3]))])

/-- `IoWaitPre` is satisfiable, and so `lean_io_wait` has an actual
return there (`ioWait_satisfiable`). -/
example : IoWaitPre (single 0x80) (single 0x80) 0x80 doneTask := by
  refine ⟨⟨⟨[0x80], ⟨by decide, fun a ha => ?_⟩, fun a o n ha hn => ?_⟩, fun q => Nat.le_refl _,
    by simp [single]⟩, ⟨2, 24, 0, Layout.tagTask⟩, 24, box 3, rfl, by decide, by decide,
    fun h => absurd (box_isScalar 3) h, by decide⟩
  · simp only [doneTask, AllocView.ofHeap, LeanHeap.ofList, List.lookup] at ha
    split at ha <;> simp_all
  · simp only [doneTask, AllocView.ofHeap, LeanHeap.ofList, List.lookup] at ha
    split at ha
    · cases ha
      simp [rcKind, RcKind.logical] at hn
      subst hn
      simp only [edgesFrom, doneTask, AllocView.ofHeap, LeanHeap.ofList]
      simp_all [single]; decide
    · cases ha

end LeanObjectModelTests
