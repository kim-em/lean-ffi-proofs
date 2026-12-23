/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForceField

/-!
# Forcing a frame-lent thunk its own closure shares, in the runtime's order

Non-vacuity of `OwnForceLent.lean` (FORCE-ORDER). The caller's frame
holds the thunk `T` (`0x40`, count 2: the frame's reference and its
closure's capture), unforced, its closure `mF` (`0x80`, exclusive,
`OwnForceField.lean`'s) capturing `T`; nothing is protected (`lQ`), so
the closure's contract may mark `T`.

- **The walk's root allocated inside the application** (`Alloc`):
  `mF`'s code allocates `p := ctor [T]` at `0x200` (`lean_alloc_object`,
  the constructor's bytes, its publication moving the capture's
  reference to `T` into `p`), runs `lean_mark_mt(p)` (the walk marking
  `p` and `T`: `p` to `-1`, `T` to `markMtRc 2 = -2`) and returns `p`.
  `lean_thunk_get_core` then re-reads `T`, shared (object.cpp:566),
  runs `lean_mark_mt(p)` (a no-op: `p` is shared) and stores `p` on the
  shared path. The whole is `ThunkForce.ownRunLentShared`'s run, from
  the closure's contract applied at the claim. It is no run of
  `ThunkForceShared.mixedRunApply`'s: there the closure is applied by
  its contract after the walk, from the walk's end, and the walk's root
  `p` does not exist before the application.
-/

namespace LeanObjectModelTests.OwnForceLent

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnForceField

private abbrev A : AddrProfile := .aarch64_va48

/-- Nothing is protected. -/
def lQ : Nat → Prop := fun _ => False

/-- The caller's frame's reference, to `T`. -/
def lheld : Nat → Nat := heldOf [(0x40, 1)]

/-! ## The heap: `T`, lent by the frame, and its closure -/

def ll : List (Nat × Obj) := [(0x40, mT), (0x80, mF)]

def lV : AllocView := ⟨.ofList ll, [], [(0x40, 24), (0x80, 32)]⟩

def lrd : ByteReader := readerOf ll

def ls : RunState := ⟨⟨lV, lrd, lheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False⟩

theorem lwf : lV.WF A lrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ lV.blocks, ((LeanHeap.ofList ll b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ ll, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList ll b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [lV] at hq

theorem ldisc : Discipline lQ lheld ls where
  inv := show GlobalInv lV lheld [] [] from
    ⟨globalCount_of_check (l := ll) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList ll
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [ls])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [ls]) fun _ _ => by simp [ls]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem llaid : ls.Laid A lheld := lwf.laid.laidOff

theorem ltoks : ls.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ls, lV] at hb

/-! ## The claim and the release -/

def lrd₁ : ByteReader := writeBytes lrd 0x50 (leBytes 8 0)

def lV₁ : AllocView := lV.setThunk 0x40 mHdr 24 0 0

/-- After the release: `mF` freed, its capture's reference the callee's. -/
def lVr : AllocView := lV₁.freeObj 0x80

theorem lVr_T : lVr.heap 0x40 = some mT₁ := by decide

theorem lVr_heap {a : Nat} {o : Obj} (h : lVr.heap a = some o) : a = 0x40 ∧ o = mT₁ := by
  by_cases e : a = 0x40
  · subst e; rw [lVr_T] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  exfalso
  by_cases e' : a = 0x80
  · subst e'; rw [show lVr.heap 0x80 = none by decide] at h; cases h
  have hn : lVr.heap a = none := by
    have b1 : (a == 0x80) = false := beq_false_of_ne e'
    have b2 : (a == 0x40) = false := beq_false_of_ne e
    simp [lVr, lV₁, lV, ll, AllocView.freeObj, AllocView.setThunk, LeanHeap.erase, LeanHeap.set,
      LeanHeap.ofList, List.lookup, b1, b2, e, e']
  rw [hn] at h; cases h

theorem lw₁ : WritesOnly lrd lrd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly lrd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem lz₁ : WordAt lrd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem lrel : ReleaseClosure 0x80 lV₁ lrd₁ lVr lrd₁ :=
  ⟨OwnForce.fHdr, 0x1000, 2, [0x40], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨mF, 32, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

/-! ## `Unshared`: a return leaving the thunk unshared -/

section Unshared

def ul : List (Nat × Obj) := [(0x40, OwnForce.T), (0x80, OwnForce.F)]

def uV : AllocView := ⟨.ofList ul, [], [(0x40, 24), (0x80, 24)]⟩

def urd : ByteReader := readerOf ul

def us : RunState := ⟨⟨uV, urd, lheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False⟩

theorem uwf : uV.WF A urd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ uV.blocks, ((LeanHeap.ofList ul b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ ul, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList ul b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [uV] at hq

theorem udisc : Discipline lQ lheld us where
  inv := show GlobalInv uV lheld [] [] from
    ⟨globalCount_of_check (l := ul) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList ul
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [us])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [us]) fun _ _ => by simp [us]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem utoks : us.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [us, uV] at hb

def urd₁ : ByteReader := writeBytes urd 0x50 (leBytes 8 0)

def uV₁ : AllocView := uV.setThunk 0x40 OwnForce.tHdr 24 0 0

def uVr : AllocView := uV₁.freeObj 0x80

def uV' : AllocView := uVr.setThunk 0x40 OwnForce.tHdr 24 (box 0) 0

def urd' : ByteReader := writeBytes urd₁ 0x48 (leBytes 8 (box 0))

theorem urel {rdc : ByteReader} : ReleaseClosure 0x80 uV₁ rdc uVr rdc :=
  ⟨OwnForce.fHdr, 0x1000, 1, [], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨OwnForce.F, 24, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem uapp (E : RuntimeEnv A) : Apply1 OwnForce.mSpecs E 0x80 (box 0) uV₁ urd₁ (.ok (box 0, uVr, urd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 1, [], by decide, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨OwnForce.mSpec, rfl, uVr, urd₁, urel, trivial, ⟨[], none⟩, rfl, rfl, box_isScalar 0, rfl, rfl⟩

theorem uforce (E : RuntimeEnv A) :
    ThunkForce OwnForce.mSpecs E 0x40 us.g.V us.g.rd (.ok (box 0, uV', urd')) :=
  ⟨OwnForce.tHdr, 24, 0x80, rfl, by decide, urd₁,
    fun x hx => writeBytes_writesOnly urd 0x50 (leBytes 8 0) x (by simpa using hx),
    writeBytes_bytesAt _ _ _, uVr, urd₁, OwnForce.tHdr, uapp E, by decide, rfl,
    fun x hx => writeBytes_writesOnly urd₁ 0x48 (leBytes 8 (box 0)) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

theorem uapp_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 OwnForce.mSpecs E 0x80 (box 0) (us.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0) rdc
      (.ok (r, W, rdw))) :
    r = box 0 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (us.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0).heap 0x80 = some OwnForce.F by decide] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, hpost⟩ := h
  simp only [OwnForce.mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨obs, -, hg, -⟩ := hpost
  have hg' : [box 0] = [r] := hg
  simp only [List.cons.injEq, and_true] at hg'
  exact hg'.symm

/-- **The forcing's domain, met** (the merged `ForceDom`, for a `Q`
without the thunk). -/
theorem udom (E : RuntimeEnv A) : ForceDom A [] lQ lheld OwnForce.mSpecs E us 0x40 := by
  intro hdr size c ht
  rw [show us.g.V.heap 0x40 = some OwnForce.T from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h _ => ?_⟩⟩
  rotate_left
  · rw [uapp_result h]; decide
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (us.thunkClaim 0x40 OwnForce.tHdr 24 0x80 rdc).g.V.heap 0x80 = some OwnForce.F from
    (by decide : uV₁.heap 0x80 = some OwnForce.F)] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, OwnForce.F.extent) ∈ uV₁.blocks by decide),
      fun h => h.elim⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  simp only [OwnForce.mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have ha : argRefs ([] ++ [box 0]) = resultRefs (box 0) := funext fun q => by
    simp only [List.nil_append, argRefs, resultRefs, List.count_singleton]
    by_cases hs : IsScalar q
    · simp [hs, box_isScalar]
    · have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      simp [hs, box_isScalar, Ne.symm hb]
  refine OwnForce.liftsReturn (box 0) (by decide) ha (fun obs out h => ?_) (Nat.le_refl 0) trivial
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, _, h1, h2⟩ =>
    have hg' : [] ++ [box 0] = [r] := hg
    simp only [List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-- **The forcing of `T`, lent by the frame and unprotected, its closure
leaving it unshared, as one run of the caller's**
(`ThunkForce.ownRunLent`): the claim (`OwnStepM.thunkClaimLent`), `F`'s
release, the identity code, the single-threaded store
(`OwnStepM.thunkValueLent`); `T` forced to `box 0` at count 1, `F`
freed. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] lQ lheld) (OtherStep A [] lQ lheld) c p us u ∧
      u.g.V.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [box 0, 0]) ∧
      u.g.V.heap 0x80 = none ∧ u.mine = us.mine ∧ Discipline lQ lheld u := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -, hd, -⟩ :=
    ThunkForce.ownRunLent us (uforce E) (udom E)
      (fun o ho => by
        rw [show uV'.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [box 0, 0]) by decide] at ho
        cases ho; decide)
      udisc uwf.laid.laidOff utoks (GState.callIdle_nil rfl) (fun h => h) (by decide)
  exact ⟨c, p, u, hrun, by rw [hV]; decide, by rw [hV]; decide, hm, hd⟩

end Unshared

/-! ## `Alloc`: the code allocates the walk's root, marks it, returns it -/

section Alloc

/-- The code's arguments: the capture, `T`, and `lean_box(0)`. -/
def axs : List Nat := [0x40, box 0]

/-- `p`'s block pending. -/
def aV₁ : AllocView := { lVr with pending := (0x200, 16) :: lVr.pending }

/-- `p`'s bytes written. -/
def ard₂ : ByteReader := writeBytes lrd₁ 0x200 P.encode

/-- `p` published. -/
def aV₃ : AllocView := aV₁.publish 0x200 P

def aS₁ : CallState := ⟨aV₁, lrd₁, argRefs axs, [(0x200, 16)], []⟩

def aS₂ : CallState := ⟨aV₁, ard₂, argRefs axs, [(0x200, 16)], []⟩

/-- After the publication: the call holds `p` alone, `T`'s reference
`p`'s field. -/
def aS₃ : CallState := ⟨aV₃, ard₂, fun q => argRefs axs q - P.2.refs.count q + if q = 0x200 then 1 else 0,
  [(0x200, 16)].erase (0x200, P.extent), []⟩

theorem P_extent : P.extent = 16 := by decide

theorem aV₃_heap {a : Nat} {o : Obj} (h : aV₃.heap a = some o) :
    (a = 0x200 ∧ o = P) ∨ (a = 0x40 ∧ o = mT₁) := by
  by_cases e : a = 0x200
  · subst e; simp [aV₃, AllocView.publish] at h; exact .inl ⟨rfl, h.symm⟩
  · have h' : lVr.heap a = some o := by simpa [aV₃, AllocView.publish, aV₁, e] using h
    exact .inr (lVr_heap h')

theorem aV₃_P : aV₃.heap 0x200 = some P := by simp [aV₃, AllocView.publish]

theorem aV₃_T : aV₃.heap 0x40 = some mT₁ := by
  simp [aV₃, AllocView.publish, aV₁]; exact lVr_T

/-- After the walk: `p` at `-1`, `T` at `-2`. -/
def aV₄ : AllocView := { aV₃ with heap := aV₃.heap.markRc [0x200, 0x40] markMtRc }

def ard₄ : ByteReader :=
  writeBytes (writeBytes ard₂ 0x200 (rcBytes (markMtRc P.1.rc))) 0x40 (rcBytes (markMtRc mT₁.1.rc))

def aP₄ : Obj := ({ P.1 with rc := markMtRc 1 }, P.2)

theorem aV₄_P : aV₄.heap 0x200 = some aP₄ := by
  show aV₃.heap.markRc [0x200, 0x40] markMtRc 0x200 = _
  simp [LeanHeap.markRc, aV₃_P, aP₄, P]

theorem aV₄_T : aV₄.heap 0x40 = some (mHdr₂, .sealed .thunk 24 [0, 0]) := by
  show aV₃.heap.markRc [0x200, 0x40] markMtRc 0x40 = _
  simp [LeanHeap.markRc, aV₃_T, mT₁, mHdr₂, mHdr]

/-- The code's end: holding `p` alone. -/
def aS₄ : CallState := ⟨aV₄, ard₄, aS₃.held, aS₃.raw, []⟩

def aEvents : List CallEvent := [.own aS₁, .own aS₂, .own aS₃, .mark 0x200 [] aV₄ ard₄]

def aObs : ICallObs := ⟨aEvents, none⟩

/-- A code of two arguments: allocate `p := ctor [T]` (its first
argument's reference moving into `p`), `lean_mark_mt(p)`, return `p`. -/
def aSpec : CodeSpec where
  Pre xs V rd := xs = axs ∧ V = lVr ∧ rd = lrd₁
  Exec _ _ _ io out := io = aObs ∧ out = .ok (0x200, aV₄, ard₄)
  bound _ _ := 16

def aSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some aSpec else none

theorem aS₃_held : aS₃.held = resultRefs 0x200 := funext fun q => by
  show argRefs axs q - P.2.refs.count q + (if q = 0x200 then 1 else 0) = resultRefs 0x200 q
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x200
  · subst h2; decide
  have hz : argRefs axs q = 0 := by
    unfold argRefs
    split
    · rfl
    · rename_i hs
      have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      exact List.count_eq_zero.mpr (by simp [axs, h1, hb])
  have hP : P.2.refs.count q = 0 := List.count_eq_zero.mpr (by simp [P, ObjBody.refs, ObjBody.fields, h1])
  rw [hz, hP]; simp [resultRefs, h2]

/-- The walk from `p`: `p` marked (pushing `T`), `T` marked (pushing
nothing: claimed, both slots null). -/
theorem aMarkSet : MarkSet isUnshared aV₃.heap 0x200 [0x200, 0x40] where
  nodup := by decide
  sound c hc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .root aV₃_P (by decide)
    · exact .child (.root aV₃_P (by decide)) aV₃_P (by decide) aV₃_T (by decide)
  root _ _ _ := List.mem_cons_self
  closed c hc o ho b hb ob hob hu := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [aV₃_P] at ho; cases ho
      simp [P, ObjBody.refs, ObjBody.fields] at hb; rw [hb.1]; simp
    · rw [aV₃_T] at ho; cases ho
      simp [mT₁, ObjBody.refs] at hb

theorem aWrites : MarkWrites [0x200, 0x40] markMtRc aV₃ ard₂ aV₄ ard₄ := by
  refine ⟨rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · have h1 := hx 0x200 List.mem_cons_self
    have h2 := hx 0x40 (List.mem_cons_of_mem _ List.mem_cons_self)
    show writeBytes (writeBytes ard₂ 0x200 _) 0x40 _ x = ard₂ x
    rw [writeBytes_writesOnly _ 0x40 _ x (by simpa [rcBytes] using h2),
      writeBytes_writesOnly _ 0x200 _ x (by simpa [rcBytes] using h1)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [aV₃_P] at ho; cases ho
      intro i hi
      show writeBytes (writeBytes ard₂ 0x200 _) 0x40 _ (0x200 + i) = _
      rw [writeBytes_writesOnly _ 0x40 _ _ (.inr (by simp [rcBytes] at hi ⊢; omega))]
      exact writeBytes_bytesAt _ _ _ i hi
    · rw [aV₃_T] at ho; cases ho
      exact writeBytes_bytesAt _ _ _

theorem aPre : MarkMtPre 0x200 aV₃ := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [aV₃_P]; rfl), fun M hM c hc o ho sz fs => ?_⟩
  have hc' := (hM.mem_iff aMarkSet c).mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · rw [aV₃_P] at ho; cases ho; simp [P]
  · rw [aV₃_T] at ho; cases ho; simp [mT₁]

theorem aRet : MarkRet aV₃.heap ard₂ 0x200 [] aV₄.heap ard₄ := by
  refine ⟨_, .step (.mark (x := 0x200) (rest := []) (o := P) rfl (by decide) aV₃_P (by decide))
    (.step (.mark (x := 0x40) (rest := []) (o := mT₁) (by decide) (by decide) (by decide) (by decide))
      (.refl _)), by decide, by decide, fun c hc => ?_, fun c hc o ho => aWrites.2.2 c (by
        simpa [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, P, mT₁] using hc) o ho,
      fun c hc o ho y h1 h2 => aWrites.2.1 y fun c' hc' => ?_⟩
  · simp [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, P, mT₁] at hc
    rcases hc with rfl | rfl
    · rw [aV₄_P]; decide
    · rw [aV₄_T]; decide
  · simp [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, P, mT₁] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · right; omega
    · right; omega
    · rw [aV₃_T] at ho; cases ho
      have : mT₁.extent = 24 := by decide
      rw [this] at h2; left; omega
    · right; omega

theorem aRun : IRun (.anyRoom A) (fun _ => False) (CallState.entry axs lVr lrd₁) aEvents aS₄ := by
  have hok : ObjAddrOK A 0x200 16 := by decide
  have hap : lVr.Apart 0x200 16 := by
    refine ⟨fun a o h => ?_, fun b hb => by simp [lVr, lV₁, lV, AllocView.freeObj, AllocView.setThunk] at hb,
      fun b hb => ?_⟩
    · obtain ⟨rfl, rfl⟩ := lVr_heap h; decide
    · simp only [lVr, lV₁, lV, AllocView.freeObj, AllocView.setThunk] at hb
      exact (by decide : ∀ b ∈ List.filter (fun b : Nat × Nat => decide (b.fst ≠ 128)) [(64, 24), (128, 32)],
        512 + 16 ≤ b.fst ∨ b.fst + b.snd ≤ 512) b hb
  refine .own (.alloc (by unfold Packable; decide) (by decide) (by decide)
    ⟨by decide, by decide, hok, hap, rfl, fun _ _ => rfl⟩) <|
    .own (.init (p := 0x200) (n := 16) (q := 0x200) (m := P.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by decide) (writeBytes_writesOnly lrd₁ 0x200 _)) <|
    .own (.publish (p := 0x200) (o := P) (by rw [P_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [P_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl trivial
      (fun objs sc h x h1 h2 => by
        cases h; simp only [P_extent, Layout.ctorObjsOff, List.length_cons, List.length_nil] at h1 h2
        omega)
      (by simp [P]) (fun q => by
        show P.2.refs.count q ≤ argRefs axs q
        by_cases h : q = 0x40
        · subst h; decide
        · have : P.2.refs.count q = 0 := List.count_eq_zero.mpr (by simp [P, ObjBody.refs, ObjBody.fields, h])
          omega)) <|
    .mark (.inr (show 0 < aS₃.held 0x200 by decide)) (by decide) aPre
      (fun h => by
        rcases h with h | ⟨o, ho, hu⟩
        · exact absurd h (by decide)
        · change aV₃.heap 0x200 = some o at ho
          rw [aV₃_P] at ho; cases ho; exact absurd hu (by decide))
      aRet (.nil _)

theorem aLegal : aSpec.Legal (.anyRoom A) axs lVr lrd₁ := by
  rintro io out ⟨rfl, rfl⟩
  refine ⟨⟨⟨by decide, rfl, aS₄, aRun, rfl, rfl, aS₃_held, by decide, rfl⟩,
    ⟨⟨[0x200, 0x40], aMarkSet, aWrites⟩, trivial⟩, fun e he => by cases he⟩, ?_⟩
  simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request, CallEvent.next,
    CallState.grant, aObs, aEvents, aS₁, aS₂, aS₃, CallState.entry, align8, aSpec, P_extent]

theorem aLegalI :
    ∀ fn spec, aSpecs fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI (.anyRoom A) xs V rd := by
  intro fn spec hS xs V rd hpre
  simp only [aSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) aLegal
  · cases hS

/-- `lean_apply_1(mF, box 0)` from the claim: `mF` freed, then its code
allocates, marks and returns `p`. -/
theorem aapp : Apply1 aSpecs (.anyRoom A) 0x80 (box 0) (ls.g.V.setThunk 0x40 mHdr 24 0 0) lrd₁
    (.ok (0x200, aV₄, ard₄)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 2, [0x40], by decide, ?_⟩
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨aSpec, rfl, lVr, lrd₁, lrel, ⟨rfl, rfl, rfl⟩, _, rfl, rfl⟩

/-- **The application's domain**, its continuation any met at the code's
end view, through `IRun.iLifts`: at the entry the allocation's
conditions (`LiftAt`: the call reads `T` alone, allocator-backed and in
range), the publication and the initialization restarted, and the mark
of `p` reserving nothing of `lQ`. -/
theorem aDomP {Pc : Nat → RunState → Prop} (hb : ∀ u : RunState, u.g.V = aV₄ → Pc 0x200 u) :
    ApplyDom A [] lQ lQ lheld aSpecs (.anyRoom A) Pc 2 (ls.thunkClaim 0x40 mHdr 24 0x80 lrd₁) 0x80
      [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (ls.thunkClaim 0x40 mHdr 24 0x80 lrd₁).g.V.heap 0x80 = some mF from
    (by decide : lV₁.heap 0x80 = some mF)] at ho
  cases ho
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, mF.extent) ∈ lV₁.blocks by decide), fun h => h.elim⟩,
      fun h => absurd rfl h⟩,
    fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [aSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro hd hl ht hidle hV hrd hm hmt hpre
  refine ⟨aLegalI 0x1000 aSpec rfl _ _ _ hpre, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hpre
  obtain ⟨rfl, he⟩ := hx
  cases he
  have hA : (s₁.callee (argRefs ([0x40] ++ [box 0]))).At (CallState.entry axs lVr lrd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (aRun).iLifts (Ψ := [(lQ, lheld)]) (fun _ h => h) hA hd hl ht (fun _ => hidle)
    (fun _ _ _ => ⟨hd.callReads_of_at hA (fun _ h => h.elim), fun c _ o ho _ => ?_,
      fun _ h => h.elim, fun _ _ h => h.elim, fun c o ho => ?_⟩)
    (fun _ _ => by simp [CallState.entry]) ?_
  · change lVr.heap c = some o at ho
    obtain ⟨rfl, rfl⟩ := lVr_heap ho
    exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
  · change lVr.heap c = some o at ho
    obtain ⟨rfl, rfl⟩ := lVr_heap ho
    unfold RcRange; decide
  intro K₁ _ _ _ _ K₂ _ _ _ _ K₃ _ _ _ _
  exact ⟨.inr fun _ _ _ _ h => h, fun τ hS hVτ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), hS.2.1, hb _ hVτ⟩⟩

theorem aDom : ApplyDom A [] lQ lQ lheld aSpecs (.anyRoom A)
    (fun w u => w = 0x200 → u.g.V = aV₄ → u.g.rd = ard₄ → ResultPrivate lQ lheld w u)
    2 (ls.thunkClaim 0x40 mHdr 24 0x80 lrd₁) 0x80 [box 0] :=
  aDomP fun _ hu _ _ _ => .inr (.inl ⟨_, by rw [hu]; exact aV₄_P, by decide⟩)

/-- **The forcing of `T`, lent by the frame and made shared by its
closure's code through a walk from an object the code allocates, as one
run of the caller's, in the runtime's order**
(`ThunkForce.ownRunLentShared`): the claim, the application from the
claim's state by the closure's contract (the release, the allocation,
initialization and publication of `p`, `lean_mark_mt(p)` marking `p`
and `T`), the re-read finding `T` shared, `lean_mark_mt(p)` a no-op,
the store of `p`. At the application's end `u₀` the walk's root `p`
exists and is shared, `T` shared; at the run's end `T` is forced to
`p`. -/
example : ∃ (c p : Nat → Nat) (u₀ v u : RunState),
    GRun (OwnStep A [] lQ lheld) (OtherStep A [] lQ lheld) c p ls u ∧
      u₀.g.V = aV₄ ∧ u₀.g.V.heap 0x200 = some aP₄ ∧
      u₀.g.V.heap 0x40 = some (mHdr₂, .sealed .thunk 24 [0, 0]) ∧
      ThunkForceShared.MarkPhase A [] lQ lheld 0x200 u₀ v ∧
      u.g.V.heap 0x40 = some (mHdr₂, .sealed .thunk 24 [0x200, 0]) ∧
      u.mine = ls.mine ∧ Discipline lQ lheld u := by
  obtain ⟨c, p, u₀, v, u, hrun, huV, -, hph, -, -, hu, hm, -, hd, -, -, -, -⟩ :=
    ThunkForce.ownRunLentShared (Ψ := []) (A := A) (E := .anyRoom A) ls ldisc llaid ltoks
      (GState.callIdle_nil rfl) (fun h => h) (by decide) rfl (by decide) (by decide) lw₁ lz₁ aapp aV₄_T
      (by decide) aDom (fun h => absurd h (by decide))
  refine ⟨c, p, u₀, v, u, hrun, huV, by rw [huV]; exact aV₄_P, by rw [huV]; exact aV₄_T, hph, ?_, hm, hd⟩
  rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _

end Alloc

end LeanObjectModelTests.OwnForceLent
