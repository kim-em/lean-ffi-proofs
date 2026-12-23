/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.Closure
import LeanObjectModelTests.SeqMarkSpec

/-!
# Applying a closure whose code marks (SEQMARK S2)

The seven application theorems that conclude a run of operations alone
(`CallPost` over a `CallObs`, or an execution observed as `CallObs.toI`)
keep their `CodeSpecs.OpsOnly` premise: without it each is false, at its
own premises. The witness is a closure `fM` (at `0x80`) capturing a leaf
closure `kC` (at `0x40`, no captures), whose code marks the capture
(`lean_mark_mt`) and returns it, and is applied to `lean_box(0)`:

- `IsFun` and `CallableOn` hold of `fM` (`m_isFun`, `m_callable`): the
  code meets the sequential contract at every compatible entry, by
  `SCallPost.markLeaf` at an unshared count and `SCallPost.markShared`
  at any other (the capture invariant reads shapes, not counts), and
  its only observations have a mark event. So `IsFun.returns_of_callable`
  and `IsFunN.returns_of_callable` have no `CallObs.toI` execution to
  give.
- `lean_apply_1(fM, box 0)` from the caller's entry state returns
  (`m_apply1`): the release frees `fM`, the code marks `kC` from 1 to
  `markMtRc 1 = -1`. Every count after the release is `RcOK` and every
  operation keeps that (`SeqMarkSpec.runRcOK`), while `-1` is not `RcOK`
  (a drop can write `-1`, but only from `-2`, which is not `RcOK`
  either). So no `CallObs` reaches the return from that entry under `CallPost`
  (`apply1_callPost_of`, `apply1_callPost`), and no execution of the
  code is a `CallObs.toI` (`applyN_callPost_of`).
- `lean_apply_2(fM, box 0, box 0)` returns (`m_applyOver`): the code
  returns the marked `kC`, which `apply_oversat` applies to the second
  argument at its multi-threaded count; `kC`'s code (`kSpec`, legal)
  returns its argument, and the release frees `kC` (`lean_dec_ref` at
  `-1`). So `apply_over1` and `apply_overN` have no `CallObs.toI`
  execution to give.

The `_events` forms of each give the return (`m_returns_events`, say).
-/

namespace LeanObjectModelTests.MarkApply

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.SeqMarkSpec

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The closures and their codes -/

/-- The leaf closure: `kSpec`'s code, missing one argument, no captures. -/
def kC : Obj := (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x5000 1 [])

/-- The closure of the marking code, capturing the leaf closure. -/
def fM : Obj := (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40])

def mList : List (Nat × Obj) := [(0x40, kC), (0x80, fM)]

/-- The caller's view: both closures allocator-backed with their extents. -/
def mView : AllocView := ⟨.ofList mList, [], [(0x40, 24), (0x80, 32)]⟩

def mrd : ByteReader := readerOf mList

/-- A leaf closure of `kSpec`'s code at `w`. -/
def IsLeaf (H : LeanHeap) (w : Nat) : Prop := ∃ hdr, H w = some (hdr, .closure 0x5000 1 [])

/-- The value the marking code returns: the leaf closure. A
model-only type, its representation the closure's shape. -/
structure Leaf where

instance : LeanRepr Leaf where
  repr H _ v := ∃ w, v = .obj w ∧ IsLeaf H w
  boxed H _ w := IsLeaf H w

/-- After the marking code: `lean_mark_mt(0x40)` marks the leaf when its
count is unshared, and nothing otherwise. -/
def mkV (V : AllocView) (o : Obj) : AllocView :=
  if isUnshared o.1.rc then { V with heap := V.heap.markRc [0x40] markMtRc } else V

def mkRd (rd : ByteReader) (o : Obj) : ByteReader :=
  if isUnshared o.1.rc then writeBytes rd 0x40 (rcBytes (markMtRc o.1.rc)) else rd

/-- A model-only spec of code with one fixed argument (the leaf closure)
and a `Unit` argument that marks the fixed argument and returns it, its
reference passing to the result. Its observation is the mark event. -/
def mkSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd io
    | .ok (r, V', rd') => args = [0x40, box 0] ∧ r = 0x40 ∧ ∃ o, V.heap 0x40 = some o ∧
        V' = mkV V o ∧ rd' = mkRd rd o ∧ io = ⟨[.mark 0x40 [] V' rd'], none⟩
    | .abort => False

/-- A model-only spec of the leaf closure's code: it returns its `Unit`
argument, with no operation. -/
def kSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd io
    | .ok (r, V', rd') => args = [box 0] ∧ r = box 0 ∧ V' = V ∧ rd' = rd ∧ io = CallObs.toI ⟨[], none⟩
    | .abort => False

def mSpecs : CodeSpecs := fun fn =>
  if fn = 0x4000 then some mkSpec else if fn = 0x5000 then some kSpec else none

/-! ## Both codes are legal -/

theorem mRefs : argRefs [0x40, box 0] = resultRefs 0x40 := funext fun q => by
  rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
  by_cases hq : q = 0x40
  · subst hq; simp [argRefs, single, resultRefs, show ¬ IsScalar 0x40 by decide]
  · simp [argRefs, single, resultRefs, hq]

/-- The marking code is legal at every entry holding a leaf closure at
`0x40`, at any count: a mark of an unshared leaf (`SCallPost.markLeaf`)
or of a shared one (`SCallPost.markShared`), asking for nothing. -/
theorem mk_legal {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} (hl : IsLeaf V.heap 0x40)
    (hc : 0x40 < addrSpace) : mkSpec.Legal E [0x40, box 0] V rd := by
  intro io out hx
  cases out with
  | abort => exact hx.elim
  | ok res =>
    obtain ⟨r, V', rd'⟩ := res
    obtain ⟨-, rfl, o, ho, rfl, rfl, rfl⟩ := hx
    refine ⟨?_, Nat.le_of_eq (ICallObs.demand_markLeaf _ _ _)⟩
    obtain ⟨hdr, hl⟩ := hl
    rw [hl] at ho; cases ho
    cases hu : isUnshared hdr.rc
    · have e1 : mkV V (hdr, .closure 0x5000 1 []) = V := by
        unfold mkV; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hu]))]
      have e2 : mkRd rd (hdr, .closure 0x5000 1 []) = rd := by
        unfold mkRd; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hu]))]
      rw [e1, e2]
      exact SCallPost.markShared hl (by decide) hc hu mRefs
    · have e1 : mkV V (hdr, .closure 0x5000 1 []) = { V with heap := V.heap.markRc [0x40] markMtRc } := by
        unfold mkV; rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      have e2 : mkRd rd (hdr, .closure 0x5000 1 []) = writeBytes rd 0x40 (rcBytes (markMtRc hdr.rc)) := by
        unfold mkRd; rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      rw [e1, e2]
      exact SCallPost.markLeaf (o := (hdr, .closure 0x5000 1 [])) (c := 0x40) hl (by decide) hc hu rfl rfl
        (fun _ _ h => nomatch h) mRefs

/-- The marking code makes progress at such an entry: it returns. -/
theorem mk_progress {V : AllocView} {rd : ByteReader} (hl : IsLeaf V.heap 0x40) :
    mkSpec.Progress A [0x40, box 0] V rd := by
  obtain ⟨hdr, ho⟩ := hl
  exact ⟨⟨_, .ok (0x40, _, _), rfl, rfl, _, ho, rfl, rfl, rfl⟩, fun _ h => h.elim,
    fun _ => ⟨_, 0x40, _, _, rfl, rfl, _, ho, rfl, rfl, rfl⟩⟩

/-- The leaf closure's code is legal at every entry on `lean_box(0)`: it
returns its argument with no operation. -/
theorem k_legal {E : RuntimeEnv A} (V : AllocView) (rd : ByteReader) : kSpec.Legal E [box 0] V rd := by
  intro io out hx
  cases out with
  | abort => exact hx.elim
  | ok res =>
    obtain ⟨r, V', rd'⟩ := res
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hx
    have e : argRefs [box 0] = resultRefs (box 0) := funext fun q => by
      rw [argRefs_cons_scalar (box_isScalar 0)]
      simp [argRefs, resultRefs, box_isScalar 0]
    refine ⟨CallPost.sCallPost ⟨by unfold addrSpace box; decide, rfl, _, .refl _, rfl, rfl, e, rfl, rfl⟩, ?_⟩
    simp [CallObs.toI_demand, CallObs.demand, CallObs.requests, CallState.grants]

/-- The marking code's observations are no `CallObs`'s: each has its
mark event. -/
theorem mk_not_toI {args : List Nat} {V : AllocView} {rd : ByteReader} {obs : CallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} (hx : mkSpec.Exec args V rd obs.toI out) : False := by
  match out, hx with
  | .ok _, ⟨_, _, _, _, _, _, he⟩ =>
    have := congrArg ICallObs.events he
    simp only [CallObs.toI] at this
    cases e : obs.states with
    | nil => rw [e] at this; cases this
    | cons t ts => rw [e] at this; cases this

/-- The table is not `OpsOnly`. -/
theorem mSpecs_not_opsOnly : ¬ CodeSpecs.OpsOnly mSpecs := fun h => by
  have hx : mkSpec.Exec [0x40, box 0] mView mrd ⟨[.mark 0x40 [] (mkV mView kC) (mkRd mrd kC)], none⟩
      (.ok (0x40, mkV mView kC, mkRd mrd kC)) := ⟨rfl, rfl, kC, rfl, rfl, rfl, rfl⟩
  obtain ⟨obs, he⟩ := h 0x4000 mkSpec rfl _ _ _ _ _ hx
  rw [he] at hx
  exact mk_not_toI hx

/-- The code of the closure at `0x80` is the marking code. -/
theorem m_code {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {spec : CodeSpec}
    (ho : mView.heap 0x80 = some (hdr, .closure fn ar fixed)) (hs : mSpecs fn = some spec) :
    spec = mkSpec := by
  rw [show mView.heap 0x80 = some fM from rfl] at ho
  simp only [fM, Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho
  obtain ⟨-, rfl, -, -⟩ := ho
  simp only [mSpecs, ↓reduceIte, Option.some.injEq] at hs
  exact hs.symm

/-! ## `IsFun` and `CallableOn` -/

theorem mView_heap {c : Nat} {o : Obj} (h : mView.heap c = some o) :
    (c = 0x40 ∧ o = kC) ∨ (c = 0x80 ∧ o = fM) := by
  simp only [mView, mList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem mView_wf : mView.WF A mrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  simp only [mView, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨⟨kC, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases mView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · decide
  · refine ⟨⟨fM, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases mView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · exact absurd rfl hne

/-- A caller holding the closure and passing `lean_box(0)`, with no other
reference: an entry state of a call on both. -/
theorem m_entry : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [0x80, box 0] mView mrd :=
  entryOK_of mView_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := mList) (by decide)) (by decide))
    (fun a ha hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp [mView, mList, LeanHeap.Live, LeanHeap.ofList]
      · exact absurd (box_isScalar 0) hs)
    (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c _ o ho _ => by
      rcases mView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨show (0x40, kC.extent) ∈ mView.blocks by decide, by unfold Packable; decide⟩
      · exact ⟨show (0x80, fM.extent) ∈ mView.blocks by decide, by unfold Packable; decide⟩)

/-- The capture invariant, a leaf closure at `0x40`, reads its shape. -/
theorem m_capLocal : CapturesLocal [0x40] fun H => IsLeaf H 0x40 := fun H H' hsh ⟨hdr, ho⟩ => by
  obtain ⟨hd', ho', -, -⟩ := (hsh 0x40 ⟨0x40, by simp, Footprint.root (by decide)⟩).some ho
  exact ⟨hd', ho'⟩

theorem isLeaf_mkV {V : AllocView} {o : Obj} (h : IsLeaf V.heap 0x40) : IsLeaf (mkV V o).heap 0x40 := by
  obtain ⟨hdr, ho⟩ := h
  unfold mkV
  split
  · exact ⟨{ hdr with rc := markMtRc hdr.rc }, by simp [LeanHeap.markRc, ho]⟩
  · exact ⟨hdr, ho⟩

/-- **`IsFun` of the marking closure**: it represents `fun () => Leaf.mk`
under no globals, its code legal at every compatible entry, at any count
of the capture. -/
theorem m_isFun : IsFun (.anyRoom A) mSpecs .none mView.heap 0x80 (fun (_ : Unit) => Leaf.mk) := by
  refine IsFun.fold ⟨by decide, ⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, [0x40], mkSpec,
    fun H => IsLeaf H 0x40, ⟨_, _, _, _, m_entry, trivial, fun _ _ => rfl⟩, rfl, rfl, rfl,
    by simp, m_capLocal, ⟨_, rfl⟩, ⟨by simp [addrSpace], fun _ h => h,
      fun _ aw V rd _ _ hax hw hcap _ _ => ?_⟩, realizable_ofList (by decide) (by decide) _ _, ?_⟩
  · have hax : aw = box 0 := hax
    subst hax
    exact ⟨trivial, mk_legal hcap (hw 0x40 (by simp)), mk_progress hcap⟩
  intro _ aw V rd r V' rd' _ _ hcap _ hpost
  obtain ⟨_, -, rfl, o, -, rfl, -⟩ := hpost
  exact isLeaf_mkV hcap

/-- The closure is callable on its `Unit` argument: the code's bound is
0, and the release from the caller's entry state frees the exclusive
closure, leaving a compatible entry. -/
theorem m_release : ReleaseClosure 0x80 mView mrd (mView.freeObj 0x80) mrd := by
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, 2, [0x40], rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 32, rfl, by decide, rfl, fun _ _ => rfl⟩

theorem m_callable : CallableOn A mSpecs .none mView.heap 0x80 (fun _ : Unit => True) := by
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, [0x40], mkSpec, rfl, rfl, ?_⟩
  rintro ⟨⟨⟩, ⟨⟩⟩ - -
  exact ⟨0, fun _ _ _ _ _ => Nat.le_refl 0, ⟨[box 0], _, _, _,
      ReleaseClosure.callEntry (V := mView) (by decide) rfl (fun _ _ => rfl) m_entry trivial
        (by decide) (fun _ _ => ⟨box 0, [], rfl, rfl, rfl⟩) m_release, .inl rfl⟩⟩

/-! ## `IsFun.returns_of_callable` and `IsFunN.returns_of_callable` -/

/-- The general form gives the return, as a sequential call. -/
example : ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (aw : Nat) (V : AllocView)
      (rd : ByteReader) (io : ICallObs) (r : Nat) (V' : AllocView) (rd' : ByteReader),
      mView.heap 0x80 = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ mSpecs fn = some spec ∧
      LeanRepr.boxed V.heap () aw ∧ spec.Exec (fixed ++ [aw]) V rd io (.ok (r, V', rd')) ∧
      SCallPost (.anyRoom A) spec.globals spec.policy (fixed ++ [aw]) V rd io (.ok (r, V', rd')) :=
  m_isFun.returns_of_callable_events m_callable (x := ()) trivial trivial

set_option linter.unusedVariables false in
/-- **`IsFun.returns_of_callable` without `OpsOnly` is false.** -/
theorem isFun_returns_of_callable_marking_false : ¬ ∀ {E : RuntimeEnv A} {α β : Type} [LeanRepr α]
    [LeanRepr β] {S : CodeSpecs} {Γ : GlobalEnv} {H : LeanHeap} {w : Nat} {g : α → β} {D : α → Prop}
    (hf : IsFun E S Γ H w g) (hc : CallableOn A S Γ H w D) {x : α} (hx : LeanRepr.Dom x) (hD : D x),
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (aw : Nat) (V : AllocView)
      (rd : ByteReader) (obs : CallObs) (r : Nat) (V' : AllocView) (rd' : ByteReader),
      H w = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      LeanRepr.boxed V.heap x aw ∧
      spec.Exec (fixed ++ [aw]) V rd obs.toI (.ok (r, V', rd')) ∧
      CallPost E spec.globals spec.policy (fixed ++ [aw]) V rd obs (.ok (r, V', rd')) := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ho, hs, -, hx, -⟩ := h m_isFun m_callable (x := ()) trivial trivial
  cases m_code ho hs
  exact mk_not_toI hx

set_option linter.unusedVariables false in
/-- **`IsFunN.returns_of_callable` without `OpsOnly` is false.** -/
theorem isFunN_returns_of_callable_marking_false : ¬ ∀ {E : RuntimeEnv A} {ts : List ReprTy} {β : Type}
    [LeanRepr β] {S : CodeSpecs} {Γ : GlobalEnv} {H : LeanHeap} {w : Nat} {g : ReprTy.Fun ts β}
    {D : ReprTy.Args ts → Prop} (hf : IsFunN E S Γ ts H w g) (hc : CallableOnN A S Γ ts H w D)
    {xs : ReprTy.Args ts} (hx : ReprTy.ArgsDom ts xs) (hD : D xs),
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (ws : List Nat) (V : AllocView)
      (rd : ByteReader) (F : CallFrame) (obs : CallObs) (r : Nat) (V' : AllocView) (rd' : ByteReader),
      H w = some (hdr, .closure fn (fixed.length + ts.length) fixed) ∧ S fn = some spec ∧
      CallEntry A Γ ts H fixed xs ws V rd F ∧ spec.Exec (fixed ++ ws) V rd obs.toI (.ok (r, V', rd')) ∧
      CallPost E spec.globals spec.policy (fixed ++ ws) V rd obs (.ok (r, V', rd')) := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho, hs, -, hx, -⟩ :=
    h (ts := [ReprTy.of Unit]) (β := Leaf) m_isFun m_callable (xs := ((), ())) ⟨trivial, trivial⟩ trivial
  cases m_code ho hs
  exact mk_not_toI hx

/-! ## `lean_apply_1`: `applyN_callPost_of`, `apply1_callPost_of`, `apply1_callPost` -/

/-- `lean_apply_1(fM, box 0)` from the caller's entry state: the release
frees `fM`, and the code marks `kC`, from 1 to `markMtRc 1`. -/
theorem m_apply1 (E : RuntimeEnv A) :
    Apply1 mSpecs E 0x80 (box 0) mView mrd
      (.ok (0x40, mkV (mView.freeObj 0x80) kC, mkRd mrd kC)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  exact ⟨fM.1, 0x4000, 2, [0x40], rfl, mkSpec, rfl, _, _, m_release, trivial,
    _, rfl, rfl, kC, rfl, rfl, rfl, rfl⟩

theorem heapRcOK_mView : HeapRcOK mView.heap := fun a o ho => by
  rcases mView_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact rcOK_one

/-- After the release, every count is still `RcOK`. -/
theorem release_rcOK {V₁ : AllocView} {rd₁ : ByteReader} (h : ReleaseClosure 0x80 mView mrd V₁ rd₁) :
    HeapRcOK V₁.heap := by
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show mView.heap 0x80 = some fM from rfl] at ho
  simp only [fM, Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, -⟩ := ho
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
  obtain ⟨_, _, -, -, rfl, -⟩ := h
  exact heapRcOK_mView.erase

/-- The marked leaf's count is not `RcOK`. -/
theorem marked_not_rcOK : ¬ HeapRcOK (mkV (mView.freeObj 0x80) kC).heap := fun h => by
  have ho : (mkV (mView.freeObj 0x80) kC).heap 0x40 =
      some ({ kC.1 with rc := markMtRc 1 }, kC.2) := by decide
  exact absurd (h 0x40 _ ho) (by unfold RcOK; decide)

/-- No observation of operations reaches the application's return from
any state its release leads to. -/
theorem m_no_callPost {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V₁ : AllocView} {rd₁ : ByteReader} (hrel : ReleaseClosure 0x80 mView mrd V₁ rd₁) (obs : CallObs) :
    ¬ CallPost E G P args V₁ rd₁ obs (.ok (0x40, mkV (mView.freeObj 0x80) kC, mkRd mrd kC)) := by
  rintro ⟨-, -, s, hr, hv, -⟩
  have h := runRcOK hr (release_rcOK hrel)
  rw [hv] at h
  exact marked_not_rcOK h

set_option linter.unusedVariables false in
/-- **`applyN_callPost_of` without `OpsOnly` is false.** -/
theorem applyN_callPost_of_marking_false : ¬ ∀ {Γ : GlobalEnv} {ts : List ReprTy} {β : Type} [LeanRepr β]
    {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {f r fuel : Nat} {ws : List Nat} {g : ReprTy.Fun ts β} {xs : ReprTy.Args ts}
    (hf : IsFunN E S Γ ts V.heap f g) (hx : ReprTy.ArgsDom ts xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ ws, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts xs ws)
    (ha' : ∀ w ∈ ws, w < addrSpace) (hentry : EntryOK A F Γ.roots (f :: ws) V rd) (hΓ : Γ.inv V.heap)
    (h : ApplyAux S E (fuel + 1) f ws V rd (.ok (r, V', rd'))),
    ∃ (V₁ : AllocView) (rd₁ : ByteReader) (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec)
      (obs : CallObs),
      V.heap f = some (hdr, .closure fn (fixed.length + ts.length) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      ReleaseClosure f V rd V₁ rd₁ ∧ EntryOK A F spec.globals (fixed ++ ws) V₁ rd₁ ∧
      spec.Exec (fixed ++ ws) V₁ rd₁ obs.toI (.ok (r, V', rd')) ∧
      CallPost E spec.globals spec.policy (fixed ++ ws) V₁ rd₁ obs (.ok (r, V', rd')) ∧
      LeanRepr.boxed V'.heap (g.app xs) r := fun h => by
  obtain ⟨_, _, _, _, _, _, _, ho, hs, -, -, -, hx, -⟩ :=
    h (ts := [ReprTy.of Unit]) (β := Leaf) (xs := ((), ())) m_isFun ⟨trivial, trivial⟩
      (fun _ _ => ⟨box 0, [], rfl, rfl, rfl⟩) (by decide) m_entry trivial (m_apply1 (.anyRoom A)).2
  cases m_code ho hs
  exact mk_not_toI hx

set_option linter.unusedVariables false in
/-- **`apply1_callPost_of` without `OpsOnly` is false.** -/
theorem apply1_callPost_of_marking_false : ¬ ∀ {Γ : GlobalEnv} {α β : Type} [LeanRepr α] [LeanRepr β]
    {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {f a r : Nat} {g : α → β} {x : α} (hf : IsFun E S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (ha' : a < addrSpace) (hentry : EntryOK A F Γ.roots [f, a] V rd) (hΓ : Γ.inv V.heap)
    (h : Apply1 S E f a V rd (.ok (r, V', rd'))),
    ∃ (V₁ : AllocView) (rd₁ : ByteReader) (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec)
      (obs : CallObs),
      V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      ReleaseClosure f V rd V₁ rd₁ ∧ EntryOK A F spec.globals (fixed ++ [a]) V₁ rd₁ ∧
      CallPost E spec.globals spec.policy (fixed ++ [a]) V₁ rd₁ obs (.ok (r, V', rd')) ∧
      LeanRepr.boxed V'.heap (g x) r := fun h => by
  obtain ⟨_, _, _, _, _, _, obs, -, -, -, hrel, -, hpost, -⟩ :=
    h (x := ()) m_isFun trivial (fun _ _ => rfl) (by decide) m_entry trivial (m_apply1 (.anyRoom A))
  exact m_no_callPost hrel obs hpost

set_option linter.unusedVariables false in
/-- **`apply1_callPost` without `OpsOnly` is false.** -/
theorem apply1_callPost_marking_false : ¬ ∀ {Γ : GlobalEnv} {α β : Type} [LeanRepr α] [LeanRepr.Local α]
    [LeanRepr β] {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {f a r : Nat} {g : α → β} {x : α} (hf : IsFun E S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : LeanRepr.boxed V.heap x a) (ha' : a < addrSpace) (hentry : EntryOK A F Γ.roots [f, a] V rd)
    (hΓ : Γ.inv V.heap) (h : Apply1 S E f a V rd (.ok (r, V', rd'))),
    ∃ (V₁ : AllocView) (rd₁ : ByteReader) (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec)
      (obs : CallObs),
      V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      ReleaseClosure f V rd V₁ rd₁ ∧ EntryOK A F spec.globals (fixed ++ [a]) V₁ rd₁ ∧
      CallPost E spec.globals spec.policy (fixed ++ [a]) V₁ rd₁ obs (.ok (r, V', rd')) ∧
      LeanRepr.boxed V'.heap (g x) r := fun h => by
  obtain ⟨_, _, _, _, _, _, obs, -, -, -, hrel, -, hpost, -⟩ :=
    h (x := ()) m_isFun trivial rfl (by decide) m_entry trivial (m_apply1 (.anyRoom A))
  exact m_no_callPost hrel obs hpost

/-- The general form gives the return, as a sequential call. -/
example : ∃ (V₁ : AllocView) (rd₁ : ByteReader) (hdr : ObjHdr) (fn : Nat) (fixed : List Nat)
      (spec : CodeSpec) (io : ICallObs),
      mView.heap 0x80 = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ mSpecs fn = some spec ∧
      (∀ q, spec.globals q → (GlobalEnv.none).roots q) ∧
      ReleaseClosure 0x80 mView mrd V₁ rd₁ ∧ EntryOK A ⟨fun _ => 0, []⟩ spec.globals (fixed ++ [box 0]) V₁ rd₁ ∧
      SCallPost (.anyRoom A) spec.globals spec.policy (fixed ++ [box 0]) V₁ rd₁ io
        (.ok (0x40, mkV (mView.freeObj 0x80) kC, mkRd mrd kC)) ∧
      LeanRepr.boxed (mkV (mView.freeObj 0x80) kC).heap Leaf.mk 0x40 :=
  apply1_callPost_events (x := ()) m_isFun trivial rfl (by decide) m_entry trivial (m_apply1 _)

/-! ## Over-application: `apply_over1`, `apply_overN` -/

/-- The view while the code runs: `fM` retired. -/
abbrev oV₀ : AllocView := mView.retire 0x80 32

/-- After the code: `kC` marked. -/
abbrev oV₂ : AllocView := mkV oV₀ kC

abbrev ord₂ : ByteReader := mkRd mrd kC

/-- After `apply_oversat` frees `fM`'s retired block. -/
abbrev oV₃ : AllocView := { oV₂ with pending := oV₂.pending.erase (0x80, 32) }

/-- `kC`, marked. -/
def kM : Obj := (⟨markMtRc 1, 0, 0, Layout.tagClosure⟩, .closure 0x5000 1 [])

theorem oV₂_heap : oV₂.heap = oV₀.heap.markRc [0x40] markMtRc := by
  show (mkV oV₀ kC).heap = _
  unfold mkV
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]

theorem oV₃_heap {c : Nat} {o : Obj} (h : oV₃.heap c = some o) : c = 0x40 ∧ o = kM := by
  by_cases e : c = 0x40
  · subst e
    rw [show oV₃.heap 0x40 = some kM by decide] at h
    cases h; exact ⟨rfl, rfl⟩
  · by_cases e' : c = 0x80
    · subst e'; rw [show oV₃.heap 0x80 = none by decide] at h; cases h
    · have b1 : (c == 0x40) = false := beq_false_of_ne e
      have b2 : (c == 0x80) = false := beq_false_of_ne e'
      rw [show oV₃.heap c = oV₂.heap c from rfl, oV₂_heap] at h
      simp [LeanHeap.markRc, LeanHeap.erase, AllocView.retire, mView, mList, LeanHeap.ofList,
        List.lookup, e, e', b1, b2] at h

/-- The release of `kC` at `-1`: `lean_dec_ref` frees it. -/
theorem kdel : Deletion oV₃.heap 0x40 [0x40] LeanHeap.empty where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨kM, by decide +revert, by decide +revert⟩
  freed _ _ := rfl
  survivors c o hc hcF := by
    obtain ⟨rfl, -⟩ := oV₃_heap hc
    exact absurd (List.mem_singleton_self _) hcF
  absent _ _ := rfl

/-- After `kC`'s release. -/
abbrev oV₄ : AllocView := { oV₃ with heap := LeanHeap.empty, blocks := oV₃.blocks.filter fun b => b.1 ∉ [0x40] }

theorem k_release : ReleaseClosure 0x40 oV₃ ord₂ oV₄ ord₂ := by
  refine ⟨kM.1, 0x5000, 1, [], by decide, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨oV₃, ord₂, IncEach.nil _ _, kM, by decide, ?_⟩
  rw [show decRef kM.1.rc = none by decide]
  exact ⟨[0x40], LeanHeap.empty, kdel, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => nomatch h⟩

/-- **`lean_apply_2(fM, box 0, box 0)`** from the caller's entry state
(`apply_oversat`): `fM` retired, its code marks `kC` and returns it, the
retired block freed, then `kC` applied to the second argument at its
marked count, its release freeing it. -/
theorem m_applyOver (E : RuntimeEnv A) :
    Apply mSpecs E 0x80 [box 0, box 0] mView mrd (.ok (box 0, oV₄, ord₂)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨fM.1, 0x4000, 2, [0x40], rfl, mkSpec, rfl, 32, oV₀, mrd, ?_, trivial,
    .inr ⟨0x40, oV₂, ord₂, oV₃, ord₂, ⟨_, rfl, rfl, kC, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩⟩
  · exact ⟨by decide, rfl, rfl, rfl⟩
  · refine ⟨by decide, fun i hi => ?_, rfl, fun _ _ => rfl⟩
    show (if isUnshared kC.1.rc then writeBytes mrd 0x40 _ else mrd) (0x80 + i) = mrd (0x80 + i)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    exact writeBytes_writesOnly mrd 0x40 _ _ (.inr (by simp [rcBytes]; omega))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    exact ⟨kM.1, 0x5000, 1, [], by decide, kSpec, rfl, oV₄, ord₂, k_release, trivial,
      _, rfl, rfl, rfl, rfl, rfl⟩

theorem m_entry2 : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [0x80, box 0, box 0] mView mrd :=
  EntryOK.of_argRefs (argRefs_congr fun q hq => by
    have h0 : q ≠ box 0 := fun e => hq (e ▸ box_isScalar 0)
    simp [List.count_cons, Ne.symm h0]) m_entry

set_option linter.unusedVariables false in
/-- **`apply_overN` without `OpsOnly` is false.** -/
theorem apply_overN_marking_false : ¬ ∀ {Γ : GlobalEnv} {ts : List ReprTy} {δ : Type} [LeanRepr δ]
    {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V : AllocView} {rd : ByteReader} {f fuel : Nat} {args rest : List Nat}
    {g : ReprTy.Fun ts δ} {xs : ReprTy.Args ts} {out : Nat × AllocView × ByteReader}
    (hf : IsFunN E S Γ ts V.heap f g) (hx : ReprTy.ArgsDom ts xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ args, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts xs args)
    (ha' : ∀ w ∈ args, w < addrSpace) (hrest : rest ≠ [])
    (hentry : EntryOK A F Γ.roots (f :: (args ++ rest)) V rd) (hΓ : Γ.inv V.heap)
    (h : ApplyAux S E (fuel + 1) f (args ++ rest) V rd (.ok out)),
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (obs : CallObs) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView)
      (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + ts.length) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      OverCall (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr fn
        (fixed.length + ts.length) fixed n V rd V₀ rd₀ ∧
      EntryOK A ⟨fun q => F.ext q + (argRefs rest q +
          if decide (Layout.closureMaxArgs < (args ++ rest).length) = false ∧ hdr.rc ≠ 1 then single f q
          else 0),
        if decide (Layout.closureMaxArgs < (args ++ rest).length) = false ∧ hdr.rc = 1 then
          (f, n) :: F.reserved
        else F.reserved⟩ Γ.roots (fixed ++ args) V₀ rd₀ ∧
      spec.Exec (fixed ++ args) V₀ rd₀ obs.toI (.ok (w, V₂, rd₂)) ∧
      CallPost E spec.globals spec.policy (fixed ++ args) V₀ rd₀ obs (.ok (w, V₂, rd₂)) ∧
      OverReturn (decide (Layout.closureMaxArgs < (args ++ rest).length)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      LeanRepr.boxed V₂.heap (g.app xs) w ∧ (∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d) ∧
      EntryOK A F Γ.roots (w :: rest) V₃ rd₃ ∧ Γ.inv V₃.heap ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs rest q) d → SameShape V.heap V₃.heap d) ∧
      ApplyAux S E fuel w rest V₃ rd₃ (.ok out) := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ho, hs, -, -, -, hx, -⟩ :=
    h (ts := [ReprTy.of Unit]) (δ := Leaf) (xs := ((), ())) (args := [box 0]) (rest := [box 0])
      m_isFun ⟨trivial, trivial⟩ (fun _ _ => ⟨box 0, [], rfl, rfl, rfl⟩) (by decide) (by simp)
      m_entry2 trivial (m_applyOver (.anyRoom A)).2
  cases m_code ho hs
  exact mk_not_toI hx

set_option linter.unusedVariables false in
/-- **`apply_over1` without `OpsOnly` is false.** -/
theorem apply_over1_marking_false : ¬ ∀ {Γ : GlobalEnv} {α δ : Type} [LeanRepr α] [LeanRepr δ]
    {S : CodeSpecs} {E : RuntimeEnv A}
    {F : CallFrame} {V : AllocView} {rd : ByteReader} {f a : Nat} {rest : List Nat}
    {g : α → δ} {x : α} {out : Nat × AllocView × ByteReader}
    (hf : IsFun E S Γ V.heap f g) (hx : LeanRepr.Dom x)
    (ha : ∀ H, (∀ d, Footprint V.heap a d → SameShape V.heap H d) → LeanRepr.boxed H x a)
    (ha' : a < addrSpace) (hrest : rest ≠ []) (hentry : EntryOK A F Γ.roots (f :: a :: rest) V rd)
    (hΓ : Γ.inv V.heap) (h : Apply S E f (a :: rest) V rd (.ok out)),
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat) (spec : CodeSpec) (n : Nat) (V₀ : AllocView)
      (rd₀ : ByteReader) (obs : CallObs) (w : Nat) (V₂ : AllocView) (rd₂ : ByteReader) (V₃ : AllocView)
      (rd₃ : ByteReader),
      V.heap f = some (hdr, .closure fn (fixed.length + 1) fixed) ∧ S fn = some spec ∧
      (∀ q, spec.globals q → Γ.roots q) ∧
      OverCall (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr fn (fixed.length + 1) fixed n
        V rd V₀ rd₀ ∧
      EntryOK A ⟨fun q => F.ext q + (argRefs rest q +
          if decide (Layout.closureMaxArgs < rest.length + 1) = false ∧ hdr.rc ≠ 1 then single f q else 0),
        if decide (Layout.closureMaxArgs < rest.length + 1) = false ∧ hdr.rc = 1 then (f, n) :: F.reserved
        else F.reserved⟩ Γ.roots (fixed ++ [a]) V₀ rd₀ ∧
      spec.Exec (fixed ++ [a]) V₀ rd₀ obs.toI (.ok (w, V₂, rd₂)) ∧
      CallPost E spec.globals spec.policy (fixed ++ [a]) V₀ rd₀ obs (.ok (w, V₂, rd₂)) ∧
      OverReturn (decide (Layout.closureMaxArgs < rest.length + 1)) f hdr n rd₀ V₂ rd₂ V₃ rd₃ ∧
      LeanRepr.boxed V₂.heap (g x) w ∧ (∀ d, Footprint V₂.heap w d → SameShape V₂.heap V₃.heap d) ∧
      EntryOK A F Γ.roots (w :: rest) V₃ rd₃ ∧ Γ.inv V₃.heap ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs rest q) d → SameShape V.heap V₃.heap d) ∧
      Apply S E w rest V₃ rd₃ (.ok out) := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ho, hs, -, -, -, hx, -⟩ :=
    h (x := ()) (rest := [box 0]) m_isFun trivial (fun _ _ => rfl) (by decide) (by simp) m_entry2 trivial
      (m_applyOver (.anyRoom A))
  cases m_code ho hs
  exact mk_not_toI hx

end LeanObjectModelTests.MarkApply
