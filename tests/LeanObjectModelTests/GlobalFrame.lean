/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallGlobal

/-!
# The caller's part over the global invariant: non-vacuity

The frames of `GlobalFrame.lean` on actual returns:
- an application (`Apply.globalFrame`) of the identity closure at count
  1 that another thread's object points to through a `stale` edge
  (`CallGlobal.lean`'s `st_apply`): the caller, holding that object,
  physically reaches the closure, which the application frees while the
  frame holds; so the closure is not protected, and the object the
  caller holds is;
- the forcing of a thunk (`ThunkForce.globalFrame`) whose closure,
  reached only through the thunk, is freed, while a string the caller
  holds apart from the thunk keeps its representation and its bytes, and
  a block the caller reserved keeps its bytes
  (`ThunkForce.keeps_repr_global`, `HeapFrame.bytes`; its footprint off the thunk,
  `Footprint.globalProtectedOff`). The closure is protected in the
  plain sense (the thunk's slot is an owning edge to it), so the frame
  across forcing must exempt it;
- the owned get of the thunk once forced
  (`ThunkGetOwn.heapFrame_forced`): the whole frame holds, the thunk and
  its value protected, while the value's count moves from 1 to 2.
-/

namespace LeanObjectModelTests.GlobalFrame

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallGlobal

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A `stale` edge into what the application frees -/

/-- **The frame does not protect physical reach**: the caller holds the
object at 0x100, whose edge to the closure at 0x40 is `stale`; the
application frees the closure while keeping the frame, so the closure,
physically reached from the caller's reference, is not protected; the
object at 0x100 is, and keeps its shape. -/
example (E : RuntimeEnv A) :
    GlobalFrame stExt stL [] stView (readerOf stEnc) (stView.freeObj 0x40) (readerOf stEnc) ∧
    Reachable stView.heap (0 < stExt ·) 0x40 ∧ stView.heap 0x40 = some stClosure ∧
    (stView.freeObj 0x40).heap 0x40 = none ∧
    ¬ GlobalProtected stExt stL stView.heap 0x40 ∧
    GlobalProtected stExt stL stView.heap 0x100 ∧
    SameShape stView.heap (stView.freeObj 0x40).heap 0x100 := by
  have hap := st_apply E (readerOf stEnc)
  have hR : CallReads (fun _ => False) (fun _ => 0) stL []
      (CallState.entry [0x40, 0x200] stView (readerOf stEnc)) :=
    ⟨fun x hx c hc => by
        simp only [stL, List.mem_singleton] at hx; subst hx
        rcases st_reads hc with rfl | rfl <;> exact ⟨by decide, fun _ h => by cases h⟩,
      fun r b h => by simp [stL] at h,
      fun x hx c _ _ _ _ _ => by
        simp only [stL, List.mem_singleton] at hx; subst hx; exact .inl rfl⟩
  have hf := Apply.globalFrame (B := fun _ => 0) idSpecs_legalLaid
    (RuntimeEnv.packable_of_le E (by decide)) idSpecs_globals (fun _ h => h.elim) (fun _ => Nat.zero_le _)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; decide) st_readsLaid st_inv
    (UntrackedSkips.nil _) stView_rcRange hR hap
  have hfree : (stView.freeObj 0x40).heap 0x40 = none := by
    simp [AllocView.freeObj, LeanHeap.erase]
  have hp : GlobalProtected stExt stL stView.heap 0x100 := .root (by decide)
  refine ⟨hf, .edge (.root (show 0 < stExt 0x100 by decide)) (o := stOther) rfl (by decide), rfl, hfree,
    fun h => ?_, hp, hf.shape _ hp⟩
  have := hf.shape _ h
  simp only [SameShape, hfree] at this
  exact absurd this (by decide)

/-! ## Forcing frees what only the thunk reaches -/

/-- `CallGlobal.lean`'s forcing fixture (`ctList`) with an empty string
at 0x100 that the caller holds apart from the thunk. -/
def ktList : List (Nat × Obj) := ctList ++ [(0x100, strObj 1)]

def ktView : AllocView :=
  ⟨.ofList ktList, [(0x140, 16)], [(0x40, 33), (0x80, 32), (0xC0, 24), (0x100, 33)]⟩

/-- A block the caller has reserved, pending at 0x140. -/
def ktResv : List (Nat × Nat) := [(0x140, 16)]

def ktExt : Nat → Nat := heldOf [(0xC0, 1), (0x100, 1)]

theorem ktView_heap {c : Nat} {o : Obj} (h : ktView.heap c = some o) :
    (c = 0x40 ∧ o = strObj 1) ∨ (c = 0x80 ∧ o = ctClosure) ∨
      (c = 0xC0 ∧ o = (thunkHdr, .sealed .thunk 24 [0, 0x80])) ∨ (c = 0x100 ∧ o = strObj 1) := by
  simp only [ktView, ktList, ctList, List.cons_append, List.nil_append, LeanHeap.ofList,
    List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr (.inl ⟨by simpa using he, rfl⟩))
      · split at h
        · next he => cases h; exact .inr (.inr (.inr ⟨by simpa using he, rfl⟩))
        · cases h

/-- Clearing the thunk's slot loses nothing kept: nothing is
(`keptOff_of_tracked`). -/
theorem kt_keptOff : ThunkKeptOff (fun _ => 0) [] [] 0xC0 ktView :=
  keptOff_of_tracked fun a o ho => by
    rcases ktView_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

theorem ktView_wf : ktView.WF A (readerOf ktList) := by
  have hok : HeapListOK A ktList := by decide
  refine ⟨encodes_readerOf (by decide) hok, by decide, fun b hb => ?_, by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  · simp only [ktView, List.mem_singleton] at hb
    subst hb
    refine ⟨by decide, by decide, fun a o ho => ?_, fun c hc hne => absurd (by simpa [ktView] using hc) hne⟩
    rcases ktView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  simp only [ktView, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, fun q hq => ?_, by decide⟩
    · rcases ktView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | decide
    · simp only [ktView, List.mem_singleton] at hq; subst hq; decide

theorem kt_storage {R : Nat → Prop} : DropStorage ktView R := fun c _ o ho _ => by
  rcases ktView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨show (0x40, (strObj 1).extent) ∈ ktView.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨show (0x80, ctClosure.extent) ∈ ktView.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
  · exact ⟨show (0x100, (strObj 1).extent) ∈ ktView.blocks by decide, by unfold Packable; decide⟩

theorem kt_inv : GlobalInv ktView ktExt ([] ++ []) [] :=
  ⟨globalCount_of_check (l := ktList) (by decide), fun _ h => nomatch h⟩

/-- The view once the thunk's closure slot is cleared. -/
abbrev ktCleared : AllocView := ktView.setThunk 0xC0 thunkHdr 24 0 0

theorem ktCleared_80 : ktCleared.heap 0x80 = some ctClosure := by
  simp [AllocView.setThunk, LeanHeap.set, ktView, LeanHeap.ofList, ktList, ctList]; rfl

theorem kt_apply (E : RuntimeEnv A) (rd : ByteReader) :
    Apply1 constSpecs E 0x80 (box 0) ktCleared rd (.ok (0x40, ktCleared.freeObj 0x80, rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, 2, [0x40], ktCleared_80, ?_⟩
  refine ⟨constSpec, rfl, ktCleared.freeObj 0x80, rd, ?_, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, 2, [0x40], ktCleared_80, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 32, ktCleared_80, by simp [ktView, AllocView.setThunk], rfl, fun _ _ => rfl⟩

/-- The forced view: the closure freed, the string at 0x40 stored in the
thunk. -/
abbrev ktForced : AllocView := (ktCleared.freeObj 0x80).setThunk 0xC0 thunkHdr 24 0x40 0

theorem kt_force (E : RuntimeEnv A) (rd : ByteReader) :
    ∃ rd', ThunkForce constSpecs E 0xC0 ktView rd (.ok (0x40, ktForced, rd')) := by
  let rd₁ := writeBytes rd (0xC0 + 16) (leBytes 8 0)
  let rd' := writeBytes rd₁ (0xC0 + 8) (leBytes 8 0x40)
  have hw1 : WritesOnly rd rd₁ (0xC0 + 16) 8 := by
    have := writeBytes_writesOnly rd (0xC0 + 16) (leBytes 8 0); simpa using this
  have hw2 : WritesOnly rd₁ rd' (0xC0 + 8) 8 := by
    have := writeBytes_writesOnly rd₁ (0xC0 + 8) (leBytes 8 0x40); simpa using this
  refine ⟨rd', thunkHdr, 24, 0x80, rfl, by decide, rd₁, hw1, writeBytes_bytesAt _ _ _,
    ktCleared.freeObj 0x80, rd₁, thunkHdr, kt_apply E rd₁, ?_, rfl, hw2,
    writeBytes_bytesAt _ _ _⟩
  simp [AllocView.freeObj, LeanHeap.erase, AllocView.setThunk, LeanHeap.set]

/-- The string the caller holds apart from the thunk: its footprint is
itself. -/
theorem kt_footprint {y : Nat} (h : Footprint ktView.heap 0x100 y) : y = 0x100 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hm ih =>
    subst ih
    rcases ktView_heap ho with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
    · cases h
    · cases h
    · cases h
    · simp [strObj, ObjBody.refs, ObjBody.fields] at hm

/-- **Forcing keeps what the caller holds apart from the thunk, and
frees what only the thunk reaches**: from the global invariant, the
forcing keeps the frame on what the caller's references reach neither
from the thunk nor through it, the string at 0x100 among them, whose
representation survives; the closure at 0x80, which the thunk's slot
owns (so protected in the plain sense), is freed. -/
example (E : RuntimeEnv A) : ∃ rd',
    ThunkForce constSpecs E 0xC0 ktView (readerOf ktList) (.ok (0x40, ktForced, rd')) ∧
    HeapFrame (GlobalProtectedOff 0xC0 ktExt [] ktView.heap) ktResv ktView (readerOf ktList)
      ktForced rd' ∧
    rd' 0x140 = readerOf ktList 0x140 ∧ rd' (0x100 + 4) = readerOf ktList (0x100 + 4) ∧
    GlobalProtectedOff 0xC0 ktExt [] ktView.heap 0x100 ∧
    LeanRepr.boxed ktForced.heap "" 0x100 ∧
    GlobalProtected ktExt [] ktView.heap 0x80 ∧ ktView.heap 0x80 = some ctClosure ∧
    ktForced.heap 0x80 = none := by
  obtain ⟨rd', hf⟩ := kt_force E (readerOf ktList)
  have hW : (CallState.entry [] ktView (readerOf ktList)).ReadsLaid A (· = 0xC0) ktResv :=
    CallState.ReadsLaid.of_laid (resv := ktResv) ktView_wf.laid kt_storage
      (fun _ h => by cases h) fun b hb => ⟨hb, List.not_mem_nil, List.not_mem_nil⟩
  have hC : CallGlobal ktExt [] [] (CallState.entry [] ktView (readerOf ktList)) [] :=
    CallGlobal.entry_laid hW (kt_inv.congr_held fun q => by
      show ktExt q = ktExt q + argRefs [] q; rw [argRefs_nil, Nat.add_zero])
      (UntrackedSkips.nil _) (rcRange_of_wf ktView_wf)
  have hR : CallReads (· = 0xC0) (fun _ => 0) [] [] (CallState.entry [] ktView (readerOf ktList)) :=
    CallReads.nil
  have hoff : ThunkKeptOff (fun _ => 0) [] [] 0xC0 ktView := kt_keptOff
  have hS := RuntimeEnv.packable_of_le E (by decide)
  have hSG : ∀ fn spec, constSpecs fn = some spec → ∀ q, spec.globals q → q = 0xC0 :=
    fun fn spec h q hq => (constSpecs_globals fn spec h q hq).elim
  have hG : ∀ g, g = 0xC0 → 0 < ktExt g := fun g hg => by subst hg; decide
  have hframe := ThunkForce.globalFrame (B := fun _ => 0) constSpecs_legalLaid hS hSG hG
    (fun _ => Nat.zero_le _) hW rfl hC hR hoff hf
  have hkept : GlobalProtectedOff 0xC0 ktExt [] ktView.heap 0x100 := .root ⟨by decide, by decide⟩
  have hx : LeanRepr.boxed ktView.heap "" 0x100 :=
    ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 1, by decide, rfl⟩
  refine ⟨rd', hf, hframe,
    hframe.bytes _ (.inl ⟨_, List.mem_singleton_self _, by decide, by decide⟩),
    hframe.bytes _ (.inr ⟨0x100, strObj 1, hkept, rfl, by decide, by decide⟩), hkept,
    ThunkForce.keeps_repr_global (B := fun _ => 0) constSpecs_legalLaid hS hSG hG
      (fun _ => Nat.zero_le _) hW rfl hC hR hoff hf
      (fun a ha => Footprint.globalProtectedOff (L := []) (by decide)
        (fun y hy => by rw [kt_footprint hy]; decide) (fun _ _ _ h => nomatch h) ha) hx,
    .edge (y := 0xC0) (.root (by decide)) (o := (thunkHdr, .sealed .thunk 24 [0, 0x80])) rfl
      (by decide)
      trivial, rfl, ?_⟩
  simp [AllocView.setThunk, AllocView.freeObj, LeanHeap.erase, LeanHeap.set]

/-! ## An owned get of the forced thunk keeps the whole frame -/

theorem ktForced_C0 : ktForced.heap 0xC0 = some (thunkHdr, .sealed .thunk 24 [0x40, 0]) := by
  simp [AllocView.setThunk, LeanHeap.set]

theorem ktForced_40 : ktForced.heap 0x40 = some (strObj 1) := by
  simp [AllocView.setThunk, AllocView.freeObj, LeanHeap.erase, LeanHeap.set, ktView,
    LeanHeap.ofList, ktList, ctList]

/-- The owned view: the thunk's value retained for the caller. -/
abbrev ktOwned : AllocView := { ktForced with heap := ktForced.heap.setRc 0x40 2 }

/-- `lean_thunk_get_own` of the forced thunk: the value read, then its
increment, to count 2. -/
theorem kt_getOwn (S : CodeSpecs) (E : RuntimeEnv A) (rd : ByteReader) :
    ThunkGetOwn S E 0xC0 ktForced rd (.ok (0x40, ktOwned, writeBytes rd 0x40 (rcBytes 2))) := by
  refine ⟨ktForced, rd, ⟨thunkHdr, 24, 0x40, 0, ktForced_C0, ?_⟩, ?_⟩
  · simp only [show (0x40 : Nat) ≠ 0 by decide, ite_false]
    exact ⟨_, 24, 0, ktForced_C0, by decide, rfl, rfl⟩
  · simp only [Inc, show ¬ IsScalar 0x40 by decide, ite_false]
    refine ⟨strObj 1, ktForced_40, by rfl, fun x hx => writeBytes_writesOnly rd 0x40 _ x
      (by simpa [rcBytes] using hx), ?_⟩
    show BytesAt _ _ (rcBytes (incRefN 1 1))
    rw [show incRefN 1 1 = 2 by decide]; exact writeBytes_bytesAt _ _ _

/-- **A forced thunk's owned get keeps the whole caller's part**
(`ThunkGetOwn.heapFrame_forced`): after the forcing above, from the
state over the invariant it leaves, the get keeps `GlobalFrame`, whose
protected objects include the thunk and its value, the string at 0x40,
while the string's count moves from 1 to 2. -/
example (E : RuntimeEnv A) : ∃ rd' rd'',
    ThunkGetOwn constSpecs E 0xC0 ktForced rd' (.ok (0x40, ktOwned, rd'')) ∧
    GlobalFrame ktExt [] ktResv ktForced rd' ktOwned rd'' ∧
    GlobalProtected ktExt [] ktForced.heap 0xC0 ∧ GlobalProtected ktExt [] ktForced.heap 0x40 ∧
    (ktForced.heap 0x40).map (·.1.rc) = some 1 ∧ (ktOwned.heap 0x40).map (·.1.rc) = some 2 := by
  obtain ⟨rd', hf⟩ := kt_force E (readerOf ktList)
  have hW : (CallState.entry [] ktView (readerOf ktList)).ReadsLaid A (· = 0xC0) ktResv :=
    CallState.ReadsLaid.of_laid (resv := ktResv) ktView_wf.laid kt_storage
      (fun _ h => by cases h) fun b hb => ⟨hb, List.not_mem_nil, List.not_mem_nil⟩
  have hC : CallGlobal ktExt [] [] (CallState.entry [] ktView (readerOf ktList)) [] :=
    CallGlobal.entry_laid hW (kt_inv.congr_held fun q => by
      show ktExt q = ktExt q + argRefs [] q; rw [argRefs_nil, Nat.add_zero])
      (UntrackedSkips.nil _) (rcRange_of_wf ktView_wf)
  obtain ⟨K₂, hC', -, hW', -⟩ := ThunkForce.callGlobal (B := fun _ => 0) constSpecs_legalLaid
    (RuntimeEnv.packable_of_le E (by decide))
    (fun fn spec h q hq => (constSpecs_globals fn spec h q hq).elim)
    (fun g hg => by subst hg; decide) (fun _ => Nat.zero_le _) hW rfl hC CallReads.nil kt_keptOff hf
  have hg := kt_getOwn constSpecs E rd'
  have hp : GlobalProtected ktExt [] ktForced.heap 0xC0 := .root (by decide)
  refine ⟨rd', _, hg, ThunkGetOwn.heapFrame_forced hW' hC' ktForced_C0 (by decide) hg, hp,
    .edge hp ktForced_C0 (by decide) trivial, by rw [ktForced_40]; rfl, ?_⟩
  simp [LeanHeap.setRc, ktForced_40]

end LeanObjectModelTests.GlobalFrame
