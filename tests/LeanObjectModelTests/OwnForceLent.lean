/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForceField
import LeanObjectModelTests.RefSwapSupport

/-!
# Forcing a frame-lent thunk its own closure shares, in the runtime's order

Non-vacuity of `OwnForceLent.lean` (FORCE-ORDER). In each fixture the
caller's frame holds the thunk `T` (`0x40`), unforced, its closure at
`0x80` exclusive; nothing is protected (`lQ`), so the closure's
contract may mark `T`.

- **A return leaving `T` unshared** (`Unshared`,
  `ThunkForce.ownRunLent`): `T` at count 1, its closure `OwnForce.F`
  of the identity code applied to `lean_box(0)`; the merged `ForceDom`
  met for a `Q` without `T`; the run ends with `T` forced to `box 0`.

In the next two `T` is at count 2 (the frame's reference and the
capture), its closure `mF` (`OwnForceField.lean`'s) capturing `T`.

- **The walk's root allocated inside the application** (`Alloc`):
  `mF`'s code allocates `p := ctor [T]` at `0x200` (`lean_alloc_object`,
  the constructor's bytes, its publication moving the capture's
  reference to `T` into `p`), runs `lean_mark_mt(p)` (the walk marking
  `p` and `T`: `p` to `-1`, `T` to `markMtRc 2 = -2`) and returns `p`.
  `lean_thunk_get_core` then re-reads `T`, shared (object.cpp:569),
  runs `lean_mark_mt(p)` (a no-op: `p` is shared) and stores `p` on the
  shared path. The whole is `ThunkForce.ownRunLentShared`'s run, from
  the closure's contract applied at the claim. It is no run of
  `ThunkForceShared.mixedRunApply`'s: there the closure is applied by
  its contract after the walk, from the walk's end, and the walk's root
  `p` does not exist before the application.
- **The ref escape** (`RefEscape`): `T` at count 3, its closure
  capturing `T` twice and a multi-threaded ref `g` (`0x100`, count
  `-2`, another thread's reference and the capture). The code allocates
  `p := ctor [T]`, runs `lean_mark_mt(p)` (marking `p` and `T`), then
  `Ref.set g p` (`lean_st_ref_swap`, `IRun.refSwap`: the call's own
  exchange, `p` escaping into `g`), drops `g` and returns `T`. Its
  contract is legal among other threads directly (`CodeSpec.LegalI`,
  its execution `ICallObs.SeqX`: the exchange is outside
  `ICallObs.Seq`); the exchange's `RefSwapOK` at every end of the mark's
  segment from `RefSwapSupport.lean` (what `p` reaches shared and
  unmarked, the lender-slot clause from the discipline,
  `Discipline.refSwap_notLender`, whoever holds `g`). The run ends with `T` forced to itself.
- **A distinct unshared result** (`Distinct`,
  `ThunkForce.ownRunLentSharedDisjoint`): `T` at count 2, its closure
  `dF` (`OwnForceField.lean`'s) capturing `T` and `K`; the code marks
  `T`, drops it and returns `K`, unshared, so the forcing's re-read
  finds `T` shared and its `lean_mark_mt(K)` marks `K` before the store
  (the other fixtures' results are already shared there).
- **An exclusive capture updated in place before the walk** (`Excl`):
  `T` at count 2 (the frame's reference and `X`'s field), its closure
  capturing `X := ctor [T, lean_box(0)]` (`0x200`, exclusive). The code
  sets `X`'s second field in place (`CallStep.write`: `X` exclusive),
  runs `lean_mark_mt(X)` (marking `X` and `T`) and returns `X`. From a
  walk that has already shared `X` (`mixedRunApply`'s order) a code
  branching on `lean_is_exclusive(X)` would copy instead.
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

def ls : RunState := ⟨⟨lV, lrd, lheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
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

def us : RunState := ⟨⟨uV, urd, lheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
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

/-! ## `RefEscape`: the closure stores the cell holding its thunk into a captured ref -/

section RefEscape

/-- A ref at count `r`, holding `x` (`ApplyRefSet.gO`'s layout). -/
def rO (r : Int) (x : Nat) : Obj := (⟨r, 16, 0, OpaqueKind.ref.tag⟩, .sealed .ref 16 [x])

/-- `T`, unforced, at count 3: the frame's reference and its closure's two captures. -/
def eHdr : ObjHdr := ⟨3, 24, 0, Layout.tagThunk⟩

def eT : Obj := (eHdr, .sealed .thunk 24 [0, 0x80])

/-- `T`'s closure, exclusive, capturing `T` twice and the ref `g`, of a
code of four arguments. -/
def eF : Obj := (OwnForce.fHdr, .closure 0x1000 4 [0x40, 0x40, 0x100])

/-- The ref `g`, multi-threaded (another thread holds it), holding `lean_box(0)`. -/
def eG : Obj := rO (-2) (box 0)

def el : List (Nat × Obj) := [(0x40, eT), (0x80, eF), (0x100, eG)]

def eV : AllocView := ⟨.ofList el, [], [(0x40, 24), (0x80, 48), (0x100, 16)]⟩

def erd : ByteReader := readerOf el

/-- The frame's reference to `T` and another thread's to `g`. -/
def eheld : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

def es : RunState := ⟨⟨eV, erd, eheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem ewf : eV.WF A erd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ eV.blocks, ((LeanHeap.ofList el b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ el, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList el b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [eV] at hq

theorem ehle (q : Nat) : 0 + lheld q ≤ eheld q := by
  unfold lheld eheld heldOf
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x100
  · subst h2; decide
  have b1 : (q == 0x40) = false := beq_false_of_ne h1
  have b2 : (q == 0x100) = false := beq_false_of_ne h2
  simp [List.lookup, b1, b2]

theorem edisc : Discipline lQ lheld es where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv eV eheld [] [] from
    ⟨globalCount_of_check (l := el) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl ehle
  committed := RunState.committed_of_nil rfl ehle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList el
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [es])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [es]) fun _ _ => by simp [es]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem elaid : es.Laid A lheld := ewf.laid.laidOff

theorem etoks : es.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [es, eV] at hb

/-! ### The claim and the release -/

def erd₁ : ByteReader := writeBytes erd 0x50 (leBytes 8 0)

def eV₁ : AllocView := eV.setThunk 0x40 eHdr 24 0 0

/-- `T` claimed. -/
def eT₁ : Obj := (eHdr, .sealed .thunk 24 [0, 0])

/-- After the release: `eF` freed, its captures' references the callee's. -/
def eVr : AllocView := eV₁.freeObj 0x80

theorem eVr_heap {a : Nat} {o : Obj} (h : eVr.heap a = some o) :
    (a = 0x40 ∧ o = eT₁) ∨ (a = 0x100 ∧ o = eG) := by
  by_cases e : a = 0x40
  · subst e; rw [show eVr.heap 0x40 = some eT₁ by decide] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  by_cases e2 : a = 0x100
  · subst e2; rw [show eVr.heap 0x100 = some eG by decide] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  exfalso
  by_cases e' : a = 0x80
  · subst e'; rw [show eVr.heap 0x80 = none by decide] at h; cases h
  have hn : eVr.heap a = none := by
    have b1 : (a == 0x80) = false := beq_false_of_ne e'
    have b2 : (a == 0x40) = false := beq_false_of_ne e
    have b3 : (a == 0x100) = false := beq_false_of_ne e2
    simp [eVr, eV₁, eV, el, AllocView.freeObj, AllocView.setThunk, LeanHeap.erase, LeanHeap.set,
      LeanHeap.ofList, List.lookup, b1, b2, b3, e, e']
  rw [hn] at h; cases h

theorem ew₁ : WritesOnly erd erd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly erd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem ez₁ : WordAt erd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem erel : ReleaseClosure 0x80 eV₁ erd₁ eVr erd₁ :=
  ⟨OwnForce.fHdr, 0x1000, 4, [0x40, 0x40, 0x100], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨eF, 48, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

/-! ### The code: allocate `p := ctor [T]`, mark it, store it into `g`, drop `g`, return `T` -/

/-- The code's arguments: the captures `T`, `T`, `g`, and `lean_box(0)`. -/
def exs : List Nat := [0x40, 0x40, 0x100, box 0]

/-- `p`'s block pending. -/
def eVa : AllocView := { eVr with pending := (0x200, 16) :: eVr.pending }

/-- `p`'s bytes written. -/
def erd₂ : ByteReader := writeBytes erd₁ 0x200 P.encode

/-- `p` published. -/
def eV₃ : AllocView := eVa.publish 0x200 P

def eS₁ : CallState := ⟨eVa, erd₁, argRefs exs, [(0x200, 16)], []⟩

def eS₂ : CallState := ⟨eVa, erd₂, argRefs exs, [(0x200, 16)], []⟩

/-- After the publication: one capture's reference to `T` is `p`'s field. -/
def eS₃ : CallState := ⟨eV₃, erd₂, fun q => argRefs exs q - P.2.refs.count q + if q = 0x200 then 1 else 0,
  [(0x200, 16)].erase (0x200, P.extent), []⟩

theorem eV₃_heap {a : Nat} {o : Obj} (h : eV₃.heap a = some o) :
    (a = 0x200 ∧ o = P) ∨ (a = 0x40 ∧ o = eT₁) ∨ (a = 0x100 ∧ o = eG) := by
  by_cases e : a = 0x200
  · subst e; simp [eV₃, AllocView.publish] at h; exact .inl ⟨rfl, h.symm⟩
  · have h' : eVr.heap a = some o := by simpa [eV₃, AllocView.publish, eVa, e] using h
    exact .inr (eVr_heap h')

theorem eV₃_P : eV₃.heap 0x200 = some P := by simp [eV₃, AllocView.publish]

theorem eV₃_T : eV₃.heap 0x40 = some eT₁ := by
  simp [eV₃, AllocView.publish, eVa]; decide

theorem eV₃_G : eV₃.heap 0x100 = some eG := by
  simp [eV₃, AllocView.publish, eVa]; decide

/-- After the walk: `p` at `-1`, `T` at `markMtRc 3 = -3`; `g` untouched. -/
def eV₄ : AllocView := { eV₃ with heap := eV₃.heap.markRc [0x200, 0x40] markMtRc }

def erd₄ : ByteReader :=
  writeBytes (writeBytes erd₂ 0x200 (rcBytes (markMtRc P.1.rc))) 0x40 (rcBytes (markMtRc eT₁.1.rc))

def eHdr₄ : ObjHdr := { eHdr with rc := markMtRc 3 }

theorem eV₄_P : eV₄.heap 0x200 = some aP₄ := by
  show eV₃.heap.markRc [0x200, 0x40] markMtRc 0x200 = _
  simp [LeanHeap.markRc, eV₃_P, aP₄, P]

theorem eV₄_T : eV₄.heap 0x40 = some (eHdr₄, .sealed .thunk 24 [0, 0]) := by
  show eV₃.heap.markRc [0x200, 0x40] markMtRc 0x40 = _
  simp [LeanHeap.markRc, eV₃_T, eT₁, eHdr₄, eHdr]

theorem eV₄_G : eV₄.heap 0x100 = some eG := by
  show eV₃.heap.markRc [0x200, 0x40] markMtRc 0x100 = _
  simp [LeanHeap.markRc, eV₃_G]

/-- The exchange's new ref: `g` holding `p`. -/
def eG₅ : Obj := (eG.1, .sealed .ref 16 [0x200])

/-- After the exchange (`lean_st_ref_swap(g, p)`): `g` holds `p`, the
call's reference to `p` now `g`'s field; the old word a scalar. -/
def eV₅ : AllocView := { eV₄ with heap := eV₄.heap.set 0x100 eG₅ }

def erd₅ : ByteReader := writeBytes erd₄ 0x100 eG₅.encode

def eS₅ : CallState := ⟨eV₅, erd₅,
  fun q => eS₃.held q + eG.2.refs.count q - (ObjBody.sealed .ref 16 [0x200]).refs.count q, eS₃.raw, eS₃.resv⟩

theorem eV₅_G : eV₅.heap 0x100 = some eG₅ := by simp [eV₅, LeanHeap.set]

theorem eV₅_heap {a : Nat} {o : Obj} (h : eV₅.heap a = some o) :
    (a = 0x200 ∧ o = aP₄) ∨ (a = 0x40 ∧ o = (eHdr₄, .sealed .thunk 24 [0, 0])) ∨ (a = 0x100 ∧ o = eG₅) := by
  by_cases e1 : a = 0x100
  · subst e1; rw [eV₅_G] at h; exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  have h4 : eV₄.heap a = some o := by simpa [eV₅, LeanHeap.set, e1] using h
  by_cases e2 : a = 0x200
  · subst e2; rw [eV₄_P] at h4; exact .inl ⟨rfl, (Option.some.inj h4).symm⟩
  by_cases e3 : a = 0x40
  · subst e3; rw [eV₄_T] at h4; exact .inr (.inl ⟨rfl, (Option.some.inj h4).symm⟩)
  have h3 : eV₃.heap a = some o := by
    have : eV₄.heap a = eV₃.heap a := by
      show eV₃.heap.markRc [0x200, 0x40] markMtRc a = _
      simp [LeanHeap.markRc, e2, e3]
    rwa [this] at h4
  rcases eV₃_heap h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd rfl e2
  · exact absurd rfl e3
  · exact absurd rfl e1

/-- After the drop of `g` (shared: `-2` to `-1`, the other thread's reference left). -/
def eV₆ : AllocView := { eV₅ with heap := eV₅.heap.setRc 0x100 (-1) }

def erd₆ : ByteReader := writeBytes erd₅ 0x100 (rcBytes (-1))

def eS₆ : CallState := ⟨eV₆, erd₆, fun q => eS₅.held q - if q = 0x100 then 1 else 0, eS₅.raw, eS₅.resv⟩

theorem eV₆_T : eV₆.heap 0x40 = some (eHdr₄, .sealed .thunk 24 [0, 0]) := by
  simp [eV₆, eV₅, LeanHeap.setRc, LeanHeap.set, eV₄_T]

theorem eV₆_P : eV₆.heap 0x200 = some aP₄ := by
  simp [eV₆, eV₅, LeanHeap.setRc, LeanHeap.set, eV₄_P]

theorem eV₆_G : eV₆.heap 0x100 = some (rO (-1) 0x200) := by
  simp [eV₆, LeanHeap.setRc, eV₅_G, eG₅, eG, rO]

def eEvents : List CallEvent :=
  [.own eS₁, .own eS₂, .own eS₃, .mark 0x200 [] eV₄ erd₄, .refSwap .swap 0x100 eS₅, .own eS₆]

def eObs : ICallObs := ⟨eEvents, none⟩

/-- A code of four arguments: allocate `p := ctor [T]` (a capture's
reference moving into `p`), `lean_mark_mt(p)`, `Ref.set g p`
(`lean_st_ref_swap`, `p` moving into `g`), drop `g`, return `T` (the
other capture's reference). -/
def eSpec : CodeSpec where
  Pre xs V rd := xs = exs ∧ V = eVr ∧ rd = erd₁
  Exec _ _ _ io out := io = eObs ∧ out = .ok (0x40, eV₆, erd₆)
  bound _ _ := 16

def eSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some eSpec else none

theorem eS₆_held : eS₆.held = resultRefs 0x40 := funext fun q => by
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x100
  · subst h2; decide
  by_cases h3 : q = 0x200
  · subst h3; decide
  have hz : argRefs exs q = 0 := by
    unfold argRefs
    split
    · rfl
    · rename_i hs
      have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      exact List.count_eq_zero.mpr (by simp [exs, h1, h2, hb])
  have hP : P.2.refs.count q = 0 := List.count_eq_zero.mpr (by simp [P, ObjBody.refs, ObjBody.fields, h1])
  have hG : eG.2.refs.count q = 0 := by rw [show eG.2.refs = [] by decide]; rfl
  have hN : (ObjBody.sealed .ref 16 [0x200]).refs.count q = 0 := by
    rw [show (ObjBody.sealed .ref 16 [0x200]).refs = [0x200] by decide]
    exact List.count_eq_zero.mpr (by simp [h3])
  show argRefs exs q - P.2.refs.count q + (if q = 0x200 then 1 else 0) + eG.2.refs.count q -
    (ObjBody.sealed .ref 16 [0x200]).refs.count q - (if q = 0x100 then 1 else 0) = resultRefs 0x40 q
  rw [hz, hP, hG, hN]; simp [resultRefs, h1, h2, h3]

/-- The walk from `p`: `p`, then `T` (claimed, a leaf); `g` is not reached. -/
theorem eMarkSet : MarkSet isUnshared eV₃.heap 0x200 [0x200, 0x40] where
  nodup := by decide
  sound c hc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .root eV₃_P (by decide)
    · exact .child (.root eV₃_P (by decide)) eV₃_P (by decide) eV₃_T (by decide)
  root _ _ _ := List.mem_cons_self
  closed c hc o ho b hb ob hob hu := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [eV₃_P] at ho; cases ho
      simp [P, ObjBody.refs, ObjBody.fields] at hb; rw [hb.1]; simp
    · rw [eV₃_T] at ho; cases ho
      simp [eT₁, ObjBody.refs] at hb

theorem eWrites : MarkWrites [0x200, 0x40] markMtRc eV₃ erd₂ eV₄ erd₄ := by
  refine ⟨rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · have h1 := hx 0x200 List.mem_cons_self
    have h2 := hx 0x40 (List.mem_cons_of_mem _ List.mem_cons_self)
    show writeBytes (writeBytes erd₂ 0x200 _) 0x40 _ x = erd₂ x
    rw [writeBytes_writesOnly _ 0x40 _ x (by simpa [rcBytes] using h2),
      writeBytes_writesOnly _ 0x200 _ x (by simpa [rcBytes] using h1)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [eV₃_P] at ho; cases ho
      intro i hi
      show writeBytes (writeBytes erd₂ 0x200 _) 0x40 _ (0x200 + i) = _
      rw [writeBytes_writesOnly _ 0x40 _ _ (.inr (by simp [rcBytes] at hi ⊢; omega))]
      exact writeBytes_bytesAt _ _ _ i hi
    · rw [eV₃_T] at ho; cases ho
      exact writeBytes_bytesAt _ _ _

theorem eMarkPre : MarkMtPre 0x200 eV₃ := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [eV₃_P]; rfl), fun M hM c hc o ho sz fs => ?_⟩
  have hc' := (hM.mem_iff eMarkSet c).mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · rw [eV₃_P] at ho; cases ho; simp [P]
  · rw [eV₃_T] at ho; cases ho; simp [eT₁]

theorem eRet : MarkRet eV₃.heap erd₂ 0x200 [] eV₄.heap erd₄ := by
  refine ⟨_, .step (.mark (x := 0x200) (rest := []) (o := P) rfl (by decide) eV₃_P (by decide))
    (.step (.mark (x := 0x40) (rest := []) (o := eT₁) (by decide) (by decide) (by decide) (by decide))
      (.refl _)), by decide, by decide, fun c hc => ?_, fun c hc o ho => eWrites.2.2 c (by
        simpa [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, P,
          eT₁] using hc) o ho,
      fun c hc o ho y h1 h2 => eWrites.2.1 y fun c' hc' => ?_⟩
  · simp [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, P, eT₁] at hc
    rcases hc with rfl | rfl
    · rw [eV₄_P]; decide
    · rw [eV₄_T]; decide
  · simp [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, P, eT₁] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · right; omega
    · right; omega
    · rw [eV₃_T] at ho; cases ho
      have : eT₁.extent = 24 := by decide
      rw [this] at h2; left; omega
    · right; omega

theorem eSwapWrites : WritesOnly erd₄ erd₅ 0x100 eG.extent := fun x hx =>
  writeBytes_writesOnly erd₄ 0x100 _ x (by
    have : eG₅.encode.length = 16 := by decide
    have : eG.extent = 16 := by decide
    omega)

/-- **`Ref.set g p` on the multi-threaded `g`, after the walk**: the
exchange of `lean_box(0)` for `p`, `p` shared. -/
theorem eSwap : RefSwapEffect A (fun _ => False) .swap (eS₃.withView eV₄ erd₄) 0x100 eS₅ :=
  ⟨eG, 16, box 0, 0x200, erd₅, .root (.inl (show 0 < eS₃.held 0x100 by decide)),
    eV₄_G, rfl, ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inr ⟨aP₄, eV₄_P, by decide⟩)⟩,
    fun q => by
      show (ObjBody.sealed .ref 16 [0x200]).refs.count q ≤ eS₃.held q
      rw [show (ObjBody.sealed .ref 16 [0x200]).refs = [0x200] by decide]
      by_cases h : q = 0x200
      · subst h; decide
      · simp [Ne.symm h],
    eSwapWrites, by decide, rfl⟩

theorem eTaskFree : TaskFree eV₅.heap 0x100 := fun _ _ o ho _ _ _ => by
  rcases eV₅_heap ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (intro e; cases e)

theorem eDec : DecRef 0x100 eV₅ erd₅ (.ok (eV₆, erd₆)) :=
  ⟨eG₅, eV₅_G, by
    rw [show decRef eG₅.1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨eG₅, eV₅_G, rfl, fun x hx =>
      writeBytes_writesOnly erd₅ 0x100 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

/-- **The execution is a run of the contract from the entry** (`IRun`):
the allocation, initialization and publication of `p`, the walking
mark, the exchange, the drop of `g`. -/
theorem eRun : IRun (.anyRoom A) (fun _ => False) (CallState.entry exs eVr erd₁) eEvents eS₆ := by
  have hok : ObjAddrOK A 0x200 16 := by decide
  have hap : eVr.Apart 0x200 16 := by
    refine ⟨fun a o h => ?_, fun b hb => by simp [eVr, eV₁, eV, AllocView.freeObj, AllocView.setThunk] at hb,
      fun b hb => ?_⟩
    · rcases eVr_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · simp only [eVr, eV₁, eV, AllocView.freeObj, AllocView.setThunk] at hb
      exact (by decide : ∀ b ∈ List.filter (fun b : Nat × Nat => decide (b.fst ≠ 128))
        [(64, 24), (128, 48), (256, 16)], 512 + 16 ≤ b.fst ∨ b.fst + b.snd ≤ 512) b hb
  refine .own (.alloc (by unfold Packable; decide) (by decide) (by decide)
    ⟨by decide, by decide, hok, hap, rfl, fun _ _ => rfl⟩) <|
    .own (.init (p := 0x200) (n := 16) (q := 0x200) (m := P.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by decide) (writeBytes_writesOnly erd₁ 0x200 _)) <|
    .own (.publish (p := 0x200) (o := P) (by rw [P_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [P_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl trivial
      (fun objs sc h x h1 h2 => by
        cases h; simp only [P_extent, Layout.ctorObjsOff, List.length_cons, List.length_nil] at h1 h2
        omega)
      (by simp [P]) (fun q => by
        show P.2.refs.count q ≤ argRefs exs q
        by_cases h : q = 0x40
        · subst h; decide
        · have : P.2.refs.count q = 0 := List.count_eq_zero.mpr (by simp [P, ObjBody.refs, ObjBody.fields, h])
          omega)) <|
    .mark (.inr (show 0 < eS₃.held 0x200 by decide)) (by decide) eMarkPre
      (fun h => by
        rcases h with h | ⟨o, ho, hu⟩
        · exact absurd h (by decide)
        · change eV₃.heap 0x200 = some o at ho
          rw [eV₃_P] at ho; cases ho; exact absurd hu (by decide))
      eRet <|
    .refSwap eSwap <|
    .own (.drop (show 0 < eS₅.held 0x100 by decide) eTaskFree eDec) (.nil _)

/-- **The execution is a sequential one, its exchange admitted**
(`ICallObs.SeqX`): the walking mark returns as `lean_mark_mt` does alone,
the rest the call's own. -/
theorem eSeqX : eObs.SeqX (CallState.entry exs eVr erd₁) :=
  ⟨⟨⟨[0x200, 0x40], eMarkSet, eWrites⟩, trivial⟩, fun _ h => nomatch h⟩

/-- **The code is legal among other threads** (`CodeSpec.LegalI`,
directly: its exchange is outside `ICallObs.Seq`, so `CodeSpec.Legal`
does not apply). -/
theorem eLegal : eSpec.LegalI (.anyRoom A) exs eVr erd₁ := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hx
    exact eSeqX
  · obtain ⟨rfl, rfl⟩ := hx
    refine ⟨⟨by decide, rfl, eS₆, eRun, rfl, rfl, eS₆_held, by decide, rfl⟩, ?_⟩
    simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request, CallEvent.next,
      CallState.grant, eObs, eEvents, eS₁, eS₂, eS₃, eS₅, eS₆, CallState.entry, align8, eSpec, P_extent]

/-- `lean_apply_1(eF, box 0)` from the claim: `eF` freed, then its code. -/
theorem eapp : Apply1 eSpecs (.anyRoom A) 0x80 (box 0) (es.g.V.setThunk 0x40 eHdr 24 0 0) erd₁
    (.ok (0x40, eV₆, erd₆)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 4, [0x40, 0x40, 0x100], by decide, ?_⟩
  simp only [show applyCase ([0x40, 0x40, 0x100] : List Nat).length 4 [box 0].length = .exact by decide]
  exact ⟨eSpec, rfl, eVr, erd₁, erel, ⟨rfl, rfl, rfl⟩, _, rfl, rfl⟩

/-- **The application's domain** through `IRun.iLifts`: at the entry the
allocation's conditions; the mark of `p` reserving nothing of `lQ`; at
**every** end `τ` of the mark's segment, the exchange's `RefSwapOK`
(`RefSwapSupport.refSwapOK_word`): what `p` reaches (`p`, `T`) shared
and unmarked (`RefSwapSupport.reach_closed`,
`DisciplineP.callAccessible_unmarked`), the lender-slot clause from the
discipline (`Discipline.refSwap_notLender`: no operation in flight lends
through a ref's slot, whoever holds it; that another thread holds `g`
makes the exchange a publication, and is not what discharges it);
the lift's conditions before the drop; the continuation at the code's
end view. -/
theorem eDomP {Pc : Nat → RunState → Prop} (hPc : ∀ u : RunState, u.g.V = eV₆ → Pc 0x40 u) :
    ApplyDom A [] lQ lQ lheld eSpecs (.anyRoom A) Pc 2 (es.thunkClaim 0x40 eHdr 24 0x80 erd₁) 0x80
      [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (es.thunkClaim 0x40 eHdr 24 0x80 erd₁).g.V.heap 0x80 = some eF from
    (by decide : eV₁.heap 0x80 = some eF)] at ho
  cases ho
  simp only [show applyCase ([0x40, 0x40, 0x100] : List Nat).length 4 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, eF.extent) ∈ eV₁.blocks by decide), fun h => h.elim⟩,
      fun h => absurd rfl h⟩,
    fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [eSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro hd hl ht hidle hV hrd hm hmt hpre
  obtain ⟨-, rfl, rfl⟩ := hpre
  refine ⟨eLegal, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨rfl, he⟩ := hx
  cases he
  have hA : (s₁.callee (argRefs ([0x40, 0x40, 0x100] ++ [box 0]))).At (CallState.entry exs eVr erd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (eRun).iLifts (Ψ := [(lQ, lheld)]) (fun _ h => h) hA hd hl ht (fun _ => hidle)
    (fun _ _ _ => ⟨hd.callReads_of_at hA (fun _ h => h.elim), fun c _ o ho _ => ?_,
      fun _ h => h.elim, fun _ _ h => h.elim, fun c o ho => ?_⟩)
    (fun _ _ => by simp [CallState.entry]) ?_
  · change eVr.heap c = some o at ho
    rcases eVr_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
  · change eVr.heap c = some o at ho
    rcases eVr_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)
  intro K₁ _ _ _ _ K₂ _ _ _ _ K₃ _ _ _ _
  refine ⟨.inr fun _ _ _ _ h => h, ?_⟩
  intro τ hS hVτ _ hdτ _ _ hAτ
  have hτi : τ.g.CallIdle := hS.2.1
  refine ⟨fun _ _ h => (by cases h), ?_⟩
  dsimp only [IRestartsP]
  refine ⟨fun h => h, fun _ h => h.elim, fun o b ho hb => ⟨fun _ => ⟨?_, fun e => nomatch e⟩, fun h => ?_⟩,
    fun hd₁ _ _ hA₁ => ⟨fun _ _ _ => ?_, fun _ _ _ _ _ => ⟨hτi, hPc _ rfl⟩⟩⟩
  · have ho' := ho
    rw [hVτ, eV₄_G] at ho
    cases ho
    rw [show eS₅.view.heap 0x100 = some eG₅ from eV₅_G] at hb
    cases hb
    have hacc : ∀ x, 0 < eS₃.held x → ¬ τ.g.Marked x := fun x hx =>
      (hdτ.callAccessible_unmarked hτi (.root (.inl (by
        rw [hAτ.mine]
        exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))))).1
    refine RefSwapSupport.refSwapOK_word (by decide) (fun _ h => h) (fun P R hm a hP => ?_)
      (RefSwapSupport.reach_closed [0x200, 0x40] List.mem_cons_self fun z hz => ?_)
      (hdτ.refSwap_notLender ho' rfl _)
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact hP
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · refine ⟨aP₄, by rw [hVτ, eV₄_P], fun y hy => ?_, by decide, hacc _ (by decide)⟩
        simp [aP₄, P, ObjBody.refs, ObjBody.fields] at hy
        simp [hy.1]
      · refine ⟨_, by rw [hVτ, eV₄_T], fun y hy => ?_, by decide, hacc _ (by decide)⟩
        simp [ObjBody.refs] at hy
  · rw [hVτ, eV₄_G] at ho
    cases ho; exact absurd h (by decide)
  · refine ⟨hd₁.callReads_of_at hA₁ (fun _ h => h.elim), fun c _ o ho _ => ?_, fun _ h => h.elim,
      fun _ _ h => h.elim, fun c o ho => ?_⟩
    · rcases eV₅_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
      · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
      · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
    · rcases eV₅_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)

theorem eDom : ApplyDom A [] lQ lQ lheld eSpecs (.anyRoom A)
    (fun w u => w = 0x40 → u.g.V = eV₆ → u.g.rd = erd₆ → ResultPrivate lQ lheld w u)
    2 (es.thunkClaim 0x40 eHdr 24 0x80 erd₁) 0x80 [box 0] :=
  eDomP fun _ hu _ _ _ => .inr (.inl ⟨_, by rw [hu]; exact eV₆_T, by decide⟩)

/-- **The forcing of `T`, lent by the frame, its closure's code storing
the cell holding `T` into a captured multi-threaded ref, as one run of
the caller's, in the runtime's order** (`ThunkForce.ownRunLentShared`):
the claim; the application from the claim's state by the closure's
contract (the release; the allocation, initialization and publication of
`p := ctor [T]`; `lean_mark_mt(p)` marking `p` and `T`;
`lean_st_ref_swap(g, p)`, the exchange the call's own, `p` escaping
into `g`, which another thread holds; the drop of `g`; the return of
`T`); the re-read finding `T` shared; `lean_mark_mt(T)`, a no-op; the
store of `T` itself. At the application's end `g` holds `p`, `p` holds
`T`, both shared; at the run's end `T` is forced to itself. -/
example : ∃ (c p : Nat → Nat) (u₀ v u : RunState),
    GRun (OwnStep A [] lQ lheld) (OtherStep A [] lQ lheld) c p es u ∧
      u₀.g.V = eV₆ ∧ u₀.g.V.heap 0x100 = some (rO (-1) 0x200) ∧ u₀.g.V.heap 0x200 = some aP₄ ∧
      ThunkForceShared.MarkPhase A [] lQ lheld 0x40 u₀ v ∧
      u.g.V.heap 0x40 = some (eHdr₄, .sealed .thunk 24 [0x40, 0]) ∧
      u.mine = es.mine ∧ Discipline lQ lheld u := by
  obtain ⟨c, p, u₀, v, u, hrun, huV, -, hph, -, -, hu, hm, -, hd, -, -, -, -⟩ :=
    ThunkForce.ownRunLentShared (Ψ := []) (A := A) (E := .anyRoom A) es edisc elaid etoks
      (GState.callIdle_nil rfl) (fun h => h) (by decide) rfl (by decide) (by decide) ew₁ ez₁ eapp eV₆_T
      (by decide) eDom (fun h => absurd h (by decide))
  refine ⟨c, p, u₀, v, u, hrun, huV, by rw [huV]; exact eV₆_G, by rw [huV]; exact eV₆_P, hph, ?_, hm, hd⟩
  rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _

end RefEscape

/-! ## `Excl`: the closure updates its exclusive capture in place, then marks it -/

section Excl

/-- `T`, unforced, at count 2: the frame's reference and `X`'s field. -/
def xHdr : ObjHdr := ⟨2, 24, 0, Layout.tagThunk⟩

def xT : Obj := (xHdr, .sealed .thunk 24 [0, 0x80])

/-- `T`'s closure, exclusive, capturing `X` alone, of a code of two arguments. -/
def xF : Obj := (OwnForce.fHdr, .closure 0x1000 2 [0x200])

/-- `X := ctor [T, lean_box(0)]`, exclusive: its one reference the closure's capture. -/
def xX : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, box 0] [])

/-- `X` updated in place: its second field `lean_box(1)`. -/
def xX' : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, box 1] [])

def xl : List (Nat × Obj) := [(0x40, xT), (0x80, xF), (0x200, xX)]

def xV : AllocView := ⟨.ofList xl, [], [(0x40, 24), (0x80, 32), (0x200, 24)]⟩

def xrd : ByteReader := readerOf xl

def xst : RunState := ⟨⟨xV, xrd, lheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem xwf : xV.WF A xrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ xV.blocks, ((LeanHeap.ofList xl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ xl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList xl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [xV] at hq

theorem xdisc : Discipline lQ lheld xst where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv xV lheld [] [] from
    ⟨globalCount_of_check (l := xl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList xl
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [xst])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [xst]) fun _ _ => by simp [xst]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem xlaid : xst.Laid A lheld := xwf.laid.laidOff

theorem xtoks : xst.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [xst, xV] at hb

/-! ### The claim and the release -/

def xrd₁ : ByteReader := writeBytes xrd 0x50 (leBytes 8 0)

def xV₁ : AllocView := xV.setThunk 0x40 xHdr 24 0 0

/-- `T` claimed. -/
def xT₁ : Obj := (xHdr, .sealed .thunk 24 [0, 0])

/-- After the release: `xF` freed, its capture's reference to `X` the callee's. -/
def xVr : AllocView := xV₁.freeObj 0x80

theorem xVr_heap {a : Nat} {o : Obj} (h : xVr.heap a = some o) :
    (a = 0x40 ∧ o = xT₁) ∨ (a = 0x200 ∧ o = xX) := by
  by_cases e : a = 0x40
  · subst e; rw [show xVr.heap 0x40 = some xT₁ by decide] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  by_cases e2 : a = 0x200
  · subst e2; rw [show xVr.heap 0x200 = some xX by decide] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  exfalso
  by_cases e' : a = 0x80
  · subst e'; rw [show xVr.heap 0x80 = none by decide] at h; cases h
  have hn : xVr.heap a = none := by
    have b1 : (a == 0x80) = false := beq_false_of_ne e'
    have b2 : (a == 0x40) = false := beq_false_of_ne e
    have b3 : (a == 0x200) = false := beq_false_of_ne e2
    simp [xVr, xV₁, xV, xl, AllocView.freeObj, AllocView.setThunk, LeanHeap.erase, LeanHeap.set,
      LeanHeap.ofList, List.lookup, b1, b2, b3, e, e']
  rw [hn] at h; cases h

theorem xw₁ : WritesOnly xrd xrd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly xrd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem xz₁ : WordAt xrd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem xrel : ReleaseClosure 0x80 xV₁ xrd₁ xVr xrd₁ :=
  ⟨OwnForce.fHdr, 0x1000, 2, [0x200], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨xF, 32, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

/-! ### The code: `X` updated in place (exclusive), `lean_mark_mt(X)`, return `X` -/

/-- The code's arguments: the capture `X` and `lean_box(0)`. -/
def xxs : List Nat := [0x200, box 0]

/-- `X` updated in place. -/
def xV₂ : AllocView := { xVr with heap := xVr.heap.set 0x200 xX' }

def xrd₂ : ByteReader := writeBytes xrd₁ 0x200 xX'.encode

def xS₁ : CallState := ⟨xV₂, xrd₂, fun q => argRefs xxs q + xX.2.refs.count q - xX'.2.refs.count q, [], []⟩

theorem xV₂_X : xV₂.heap 0x200 = some xX' := by simp [xV₂, LeanHeap.set]

theorem xV₂_T : xV₂.heap 0x40 = some xT₁ := by
  simp [xV₂, LeanHeap.set]; decide

/-- After the walk: `X` at `-1`, `T` at `markMtRc 2 = -2`. -/
def xV₃ : AllocView := { xV₂ with heap := xV₂.heap.markRc [0x200, 0x40] markMtRc }

def xrd₃ : ByteReader :=
  writeBytes (writeBytes xrd₂ 0x200 (rcBytes (markMtRc xX'.1.rc))) 0x40 (rcBytes (markMtRc xT₁.1.rc))

def xX₃ : Obj := ({ xX'.1 with rc := markMtRc 1 }, xX'.2)

def xHdr₃ : ObjHdr := { xHdr with rc := markMtRc 2 }

theorem xV₃_X : xV₃.heap 0x200 = some xX₃ := by
  show xV₂.heap.markRc [0x200, 0x40] markMtRc 0x200 = _
  simp [LeanHeap.markRc, xV₂_X, xX₃, xX']

theorem xV₃_T : xV₃.heap 0x40 = some (xHdr₃, .sealed .thunk 24 [0, 0]) := by
  show xV₂.heap.markRc [0x200, 0x40] markMtRc 0x40 = _
  simp [LeanHeap.markRc, xV₂_T, xT₁, xHdr₃, xHdr]

/-- The code's end: holding `X` alone. -/
def xS₃ : CallState := ⟨xV₃, xrd₃, xS₁.held, [], []⟩

def xEvents : List CallEvent := [.own xS₁, .mark 0x200 [] xV₃ xrd₃]

def xObs : ICallObs := ⟨xEvents, none⟩

/-- A code of two arguments: `lean_is_exclusive(X)` holding, `X`'s
second field set in place; `lean_mark_mt(X)` (the walk marking `X` and
`T`); return `X`. -/
def xSpec : CodeSpec where
  Pre xs V rd := xs = xxs ∧ V = xVr ∧ rd = xrd₁
  Exec _ _ _ io out := io = xObs ∧ out = .ok (0x200, xV₃, xrd₃)
  bound _ _ := 0

def xSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some xSpec else none

theorem xS₁_held : xS₁.held = resultRefs 0x200 := funext fun q => by
  by_cases h1 : q = 0x200
  · subst h1; decide
  have hz : argRefs xxs q = 0 := by
    unfold argRefs
    split
    · rfl
    · rename_i hs
      have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      exact List.count_eq_zero.mpr (by simp [xxs, h1, hb])
  have he : xX.2.refs.count q = xX'.2.refs.count q := by
    rw [(show xX.2.refs = [0x40] by decide), (show xX'.2.refs = [0x40] by decide)]
  show argRefs xxs q + xX.2.refs.count q - xX'.2.refs.count q = resultRefs 0x200 q
  rw [hz, he]; simp [resultRefs, h1]

/-- The walk from `X`: `X`, then `T` (claimed, a leaf). -/
theorem xMarkSet : MarkSet isUnshared xV₂.heap 0x200 [0x200, 0x40] where
  nodup := by decide
  sound c hc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .root xV₂_X (by decide)
    · exact .child (.root xV₂_X (by decide)) xV₂_X (by decide) xV₂_T (by decide)
  root _ _ _ := List.mem_cons_self
  closed c hc o ho b hb ob hob hu := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [xV₂_X] at ho; cases ho
      rw [show xX'.2.refs = [0x40] by decide] at hb
      obtain rfl := List.mem_singleton.mp hb
      simp
    · rw [xV₂_T] at ho; cases ho
      simp [xT₁, ObjBody.refs] at hb

theorem xWrites : MarkWrites [0x200, 0x40] markMtRc xV₂ xrd₂ xV₃ xrd₃ := by
  refine ⟨rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · have h1 := hx 0x200 List.mem_cons_self
    have h2 := hx 0x40 (List.mem_cons_of_mem _ List.mem_cons_self)
    show writeBytes (writeBytes xrd₂ 0x200 _) 0x40 _ x = xrd₂ x
    rw [writeBytes_writesOnly _ 0x40 _ x (by simpa [rcBytes] using h2),
      writeBytes_writesOnly _ 0x200 _ x (by simpa [rcBytes] using h1)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [xV₂_X] at ho; cases ho
      intro i hi
      show writeBytes (writeBytes xrd₂ 0x200 _) 0x40 _ (0x200 + i) = _
      rw [writeBytes_writesOnly _ 0x40 _ _ (.inr (by simp [rcBytes] at hi ⊢; omega))]
      exact writeBytes_bytesAt _ _ _ i hi
    · rw [xV₂_T] at ho; cases ho
      exact writeBytes_bytesAt _ _ _

theorem xMarkPre : MarkMtPre 0x200 xV₂ := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [xV₂_X]; rfl), fun M hM c hc o ho sz fs => ?_⟩
  have hc' := (hM.mem_iff xMarkSet c).mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · rw [xV₂_X] at ho; cases ho; simp [xX']
  · rw [xV₂_T] at ho; cases ho; simp [xT₁]

theorem xRet : MarkRet xV₂.heap xrd₂ 0x200 [] xV₃.heap xrd₃ := by
  refine ⟨_, .step (.mark (x := 0x200) (rest := []) (o := xX') rfl (by decide) xV₂_X (by decide))
    (.step (.skip (x := box 1) (rest := [0x40]) (by decide) (.inl (box_isScalar 1)))
      (.step (.mark (x := 0x40) (rest := []) (o := xT₁) (by decide) (by decide) (by decide) (by decide))
        (.refl _))), by decide, by decide, fun c hc => ?_, fun c hc o ho => xWrites.2.2 c (by
        simpa [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, xX',
          xT₁] using hc) o ho,
      fun c hc o ho y h1 h2 => xWrites.2.1 y fun c' hc' => ?_⟩
  · simp [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, xX', xT₁] at hc
    rcases hc with rfl | rfl
    · rw [xV₃_X]; decide
    · rw [xV₃_T]; decide
  · simp [MarkWalk.start, MarkWalk.push, ObjBody.markPushList, ObjBody.fields, markWorklistInline, xX', xT₁] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · right; omega
    · rw [xV₂_X] at ho; cases ho
      have : xX'.extent = 24 := by decide
      rw [this] at h2; right; omega
    · rw [xV₂_T] at ho; cases ho
      have : xT₁.extent = 24 := by decide
      rw [this] at h2; left; omega
    · right; omega

/-- **The execution is a run of the contract from the entry** (`IRun`):
the in-place update of the exclusive `X` (`CallStep.write`), then the
walking mark from `X`. -/
theorem xRun : IRun (.anyRoom A) (fun _ => False) (CallState.entry xxs xVr xrd₁) xEvents xS₃ :=
  .own (.write (show 0 < argRefs xxs 0x200 by decide) (show xVr.heap 0x200 = some xX by decide) rfl rfl
      (by decide) ⟨rfl, rfl, rfl⟩ ⟨24, by decide⟩ (fun _ _ e => by cases e) (by decide)
      (fun _ => by
        rw [(show xX.2.refs = [0x40] by decide), (show xX'.2.refs = [0x40] by decide)]
        exact Nat.le_add_left _ _)
      (fun x hx => writeBytes_writesOnly xrd₁ 0x200 _ x (by
        have : xX'.encode.length = 24 := by decide
        have : xX.extent = 24 := by decide
        omega))
      (ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt _ _ _))
      (fun objs sc h x h1 h2 => by
        cases h; simp only [Layout.ctorObjsOff, List.length_cons, List.length_nil] at h1 h2
        have : xX'.extent = 24 := by decide
        omega)
      (fun _ _ _ _ _ _ h => by cases h)) <|
    .mark (.inr (show 0 < xS₁.held 0x200 by decide)) (by decide) xMarkPre
      (fun h => by
        rcases h with h | ⟨o, ho, hu⟩
        · exact absurd h (by decide)
        · change xV₂.heap 0x200 = some o at ho
          rw [xV₂_X] at ho; cases ho; exact absurd hu (by decide))
      xRet (.nil _)

theorem xLegal : xSpec.Legal (.anyRoom A) xxs xVr xrd₁ := by
  rintro io out ⟨rfl, rfl⟩
  refine ⟨⟨⟨by decide, rfl, xS₃, xRun, rfl, rfl, xS₁_held, rfl, rfl⟩,
    ⟨⟨[0x200, 0x40], xMarkSet, xWrites⟩, trivial⟩, fun e he => by cases he⟩, ?_⟩
  simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request,     CallState.grant, xObs, xEvents, xS₁, CallState.entry, xSpec]

theorem xLegalI :
    ∀ fn spec, xSpecs fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI (.anyRoom A) xs V rd := by
  intro fn spec hS xs V rd hpre
  simp only [xSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) xLegal
  · cases hS

/-- `lean_apply_1(xF, box 0)` from the claim: `xF` freed, then its code. -/
theorem xapp : Apply1 xSpecs (.anyRoom A) 0x80 (box 0) (xst.g.V.setThunk 0x40 xHdr 24 0 0) xrd₁
    (.ok (0x200, xV₃, xrd₃)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 2, [0x200], by decide, ?_⟩
  simp only [show applyCase ([0x200] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨xSpec, rfl, xVr, xrd₁, xrel, ⟨rfl, rfl, rfl⟩, _, rfl, rfl⟩

/-- **The application's domain**, through `IRun.iLifts`: at the entry
`X`'s update in place (`LiftAt`: the call reads `T` and `X`,
allocator-backed and in range), the mark of `X` reserving nothing of
`lQ`. -/
theorem xDomP {Pc : Nat → RunState → Prop} (hb : ∀ u : RunState, u.g.V = xV₃ → Pc 0x200 u) :
    ApplyDom A [] lQ lQ lheld xSpecs (.anyRoom A) Pc 2 (xst.thunkClaim 0x40 xHdr 24 0x80 xrd₁) 0x80
      [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (xst.thunkClaim 0x40 xHdr 24 0x80 xrd₁).g.V.heap 0x80 = some xF from
    (by decide : xV₁.heap 0x80 = some xF)] at ho
  cases ho
  simp only [show applyCase ([0x200] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, xF.extent) ∈ xV₁.blocks by decide), fun h => h.elim⟩,
      fun h => absurd rfl h⟩,
    fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [xSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro hd hl ht hidle hV hrd hm hmt hpre
  refine ⟨xLegalI 0x1000 xSpec rfl _ _ _ hpre, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hpre
  obtain ⟨rfl, he⟩ := hx
  cases he
  have hA : (s₁.callee (argRefs ([0x200] ++ [box 0]))).At (CallState.entry xxs xVr xrd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (xRun).iLifts (Ψ := [(lQ, lheld)]) (fun _ h => h) hA hd hl ht (fun _ => hidle)
    (fun _ _ _ => ⟨hd.callReads_of_at hA (fun _ h => h.elim), fun c _ o ho _ => ?_,
      fun _ h => h.elim, fun _ _ h => h.elim, fun c o ho => ?_⟩)
    (fun _ _ => by simp [CallState.entry]) ?_
  · change xVr.heap c = some o at ho
    rcases xVr_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
  · change xVr.heap c = some o at ho
    rcases xVr_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)
  intro K₁ _ _ _ _
  exact ⟨.inr fun _ _ _ _ h => h, fun τ hS hVτ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), hS.2.1, hb _ hVτ⟩⟩

theorem xDom : ApplyDom A [] lQ lQ lheld xSpecs (.anyRoom A)
    (fun w u => w = 0x200 → u.g.V = xV₃ → u.g.rd = xrd₃ → ResultPrivate lQ lheld w u)
    2 (xst.thunkClaim 0x40 xHdr 24 0x80 xrd₁) 0x80 [box 0] :=
  xDomP fun _ hu _ _ _ => .inr (.inl ⟨_, by rw [hu]; exact xV₃_X, by decide⟩)

/-- **The forcing of `T`, lent by the frame, its closure's code updating
its exclusive capture `X` in place before the walk that shares `X` and
`T`, as one run of the caller's, in the runtime's order**
(`ThunkForce.ownRunLentShared`): the claim; the application from the
claim's state (the release; `X` exclusive, so its field set in place,
`CallStep.write`; `lean_mark_mt(X)` marking `X` and `T`); the re-read
finding `T` shared; `lean_mark_mt(X)`, a no-op; the store of `X`. At the
application's end `X` holds `lean_box(1)` in place. It is no outcome
of `ThunkForceShared.mixedRunApply`'s from a walk that has already
shared `X`: there `lean_is_exclusive(X)` fails, and a code branching on
it takes its copying branch. -/
example : ∃ (c p : Nat → Nat) (u₀ v u : RunState),
    GRun (OwnStep A [] lQ lheld) (OtherStep A [] lQ lheld) c p xst u ∧
      u₀.g.V = xV₃ ∧ u₀.g.V.heap 0x200 = some xX₃ ∧
      ThunkForceShared.MarkPhase A [] lQ lheld 0x200 u₀ v ∧
      u.g.V.heap 0x40 = some (xHdr₃, .sealed .thunk 24 [0x200, 0]) ∧
      u.mine = xst.mine ∧ Discipline lQ lheld u := by
  obtain ⟨c, p, u₀, v, u, hrun, huV, -, hph, -, -, hu, hm, -, hd, -, -, -, -⟩ :=
    ThunkForce.ownRunLentShared (Ψ := []) (A := A) (E := .anyRoom A) xst xdisc xlaid xtoks
      (GState.callIdle_nil rfl) (fun h => h) (by decide) rfl (by decide) (by decide) xw₁ xz₁ xapp xV₃_T
      (by decide) xDom (fun h => absurd h (by decide))
  refine ⟨c, p, u₀, v, u, hrun, huV, by rw [huV]; exact xV₃_X, hph, ?_, hm, hd⟩
  rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _

end Excl

/-! ## `Distinct`: made shared by its closure, a distinct unshared result marked by the forcing -/

section Distinct

def kl : List (Nat × Obj) := [(0x40, mT), (0x80, dF), (0x100, OwnForce.hK)]

def kV : AllocView := ⟨.ofList kl, [], [(0x40, 24), (0x80, 40), (0x100, 8)]⟩

def krd : ByteReader := readerOf kl

def ks : RunState := ⟨⟨kV, krd, lheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem kwf : kV.WF A krd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ kV.blocks, ((LeanHeap.ofList kl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ kl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList kl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [kV] at hq

theorem kdisc : Discipline lQ lheld ks where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv kV lheld [] [] from
    ⟨globalCount_of_check (l := kl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + lheld q ≤ lheld q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList kl
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [ks])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [ks]) fun _ _ => by simp [ks]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem ktoks : ks.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ks, kV] at hb

/-! ### The heaps of the code's run -/

def kHl (rc : Int) : List (Nat × Obj) := [(0x40, dTo rc), (0x100, OwnForce.hK)]

def kH (rc : Int) : LeanHeap := .ofList (kHl rc)

theorem kH_some {rc : Int} {c : Nat} {o : Obj} (h : kH rc c = some o) :
    (c = 0x40 ∧ o = dTo rc) ∨ (c = 0x100 ∧ o = OwnForce.hK) := by
  have := mem_of_lookup h
  simp only [kHl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact this

theorem kH_setRc40 (a b : Int) : (kH a).setRc 0x40 b = kH b := by
  funext y
  unfold LeanHeap.setRc
  split
  · next h => subst h; rfl
  · next h =>
    have b2 : (y == 0x40) = false := beq_false_of_ne h
    simp [kH, kHl, LeanHeap.ofList, List.lookup, b2]

def krd₁ : ByteReader := writeBytes krd 0x50 (leBytes 8 0)

def kV₁ : AllocView := kV.setThunk 0x40 mHdr 24 0 0

/-- After the release: `dF` freed, its captures' references the callee's. -/
def kVr : AllocView := kV₁.freeObj 0x80

theorem kVr_heap : kVr.heap = kH 2 := by
  funext c
  by_cases h1 : c = 0x80
  · subst h1; decide
  by_cases h2 : c = 0x40
  · subst h2; decide
  have b1 : (c == 0x80) = false := beq_false_of_ne h1
  have b2 : (c == 0x40) = false := beq_false_of_ne h2
  simp [kVr, kV₁, kV, kl, kH, kHl, AllocView.freeObj, AllocView.setThunk, LeanHeap.erase, LeanHeap.set,
    LeanHeap.ofList, List.lookup, b1, b2, h1, h2]

theorem kVr_T : kVr.heap 0x40 = some mT₁ := by rw [kVr_heap]; rfl

/-- After the code's `lean_mark_mt(T)`: `T` at `-2`. -/
def kV₂ : AllocView := { kVr with heap := kVr.heap.markRc [0x40] markMtRc }

def krd₂ : ByteReader := writeBytes krd₁ 0x40 (rcBytes (markMtRc mT₁.1.rc))

theorem kV₂_heap : kV₂.heap = kH (-2) := by
  show kVr.heap.markRc [0x40] markMtRc = _
  rw [markRc_single kVr_T, kVr_heap, kH_setRc40, show markMtRc mT₁.1.rc = -2 by decide]

/-- After the code's drop of `T`: `T` at `-1`, the frame's reference left. -/
def kV₃ : AllocView := { kV₂ with heap := kV₂.heap.setRc 0x40 (-1) }

def krd₃ : ByteReader := writeBytes krd₂ 0x40 (rcBytes (-1))

theorem kV₃_heap : kV₃.heap = kH (-1) := by
  show kV₂.heap.setRc 0x40 (-1) = _
  rw [kV₂_heap, kH_setRc40]

/-! ### The code -/

/-- After the drop: the call holds `K` alone. -/
def kt : CallState := ⟨kV₃, krd₃, fun q => argRefs dxs q - if q = 0x40 then 1 else 0, [], []⟩

def kEvents : List CallEvent := [.mark 0x40 [] kV₂ krd₂, .own kt]

def kObs : ICallObs := ⟨kEvents, none⟩

/-- A code of three arguments: `lean_mark_mt` of its first, `T`, the drop
of it, and `K`, its second, returned. -/
def kSpec : CodeSpec where
  Pre xs V rd := xs = dxs ∧ V = kVr ∧ rd = krd₁
  Exec _ _ _ io out := io = kObs ∧ out = .ok (0x100, kV₃, krd₃)
  bound _ _ := 0

def kSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some kSpec else none

theorem kMarkSet : MarkSet isUnshared kVr.heap 0x40 [0x40] := markSet_leaf kVr_T (by decide) rfl

theorem kWrites : MarkWrites [0x40] markMtRc kVr krd₁ kV₂ krd₂ := markWrites_leaf (rd := krd₁) kVr_T

theorem kPre : MarkMtPre 0x40 kVr := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [kVr_T]; rfl), fun M hM c hc o ho sz fs => ?_⟩
  have hc' := (hM.mem_iff kMarkSet c).mp hc
  rw [List.mem_singleton] at hc'; subst hc'
  rw [kVr_T] at ho; cases ho; simp [mT₁]

theorem kRet : MarkRet kVr.heap krd₁ 0x40 [] kV₂.heap krd₂ := by
  refine ⟨_, .step (.mark (x := 0x40) (rest := []) (o := mT₁) rfl (by decide) kVr_T (by decide)) (.refl _),
    rfl, rfl, fun c hc => ?_, fun c hc o ho => ?_, fun c hc o ho y h1 h2 => ?_⟩
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc; rfl
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    rw [kVr_T] at ho; cases ho
    exact writeBytes_bytesAt _ _ _
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    exact writeBytes_writesOnly _ 0x40 _ y (.inr (by simpa [rcBytes] using h1))

theorem kTaskFree : TaskFree kV₂.heap 0x40 := fun _ _ o ho _ => by
  rw [kV₂_heap] at ho
  rcases kH_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem kdec : DecRef 0x40 kV₂ krd₂ (.ok (kV₃, krd₃)) :=
  ⟨dTo (-2), by rw [kV₂_heap]; rfl, by
    rw [show decRef (dTo (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨dTo (-2), by rw [kV₂_heap]; rfl, rfl, fun x hx =>
      writeBytes_writesOnly krd₂ 0x40 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem kt_held : kt.held = resultRefs 0x100 := funext fun q => by
  show argRefs dxs q - (if q = 0x40 then 1 else 0) = resultRefs 0x100 q
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x100
  · subst h2; decide
  have hz : argRefs dxs q = 0 := by
    unfold argRefs
    split
    · rfl
    · rename_i hs
      have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      exact List.count_eq_zero.mpr (by simp [dxs, h1, h2, hb])
  rw [hz]; simp [resultRefs, h2]

theorem kRun {E : RuntimeEnv A} : IRun E (fun _ => False) (CallState.entry dxs kVr krd₁) kEvents kt :=
  .mark (.inr (show 0 < argRefs dxs 0x40 by decide)) (by decide) kPre
    (fun h => by
      rcases h with h | ⟨o, ho, hu⟩
      · exact absurd h (by decide)
      · rw [show (CallState.entry dxs kVr krd₁).view.heap 0x40 = some mT₁ from kVr_T] at ho
        cases ho; exact absurd hu (by decide))
    kRet
    (.own (.drop (show 0 < argRefs dxs 0x40 by decide) kTaskFree kdec) (.nil _))

theorem kLegal {E : RuntimeEnv A} : kSpec.Legal E dxs kVr krd₁ := by
  rintro io out ⟨rfl, rfl⟩
  exact ⟨⟨⟨by decide, rfl, kt, kRun, rfl, rfl, kt_held, rfl, rfl⟩,
    ⟨⟨[0x40], kMarkSet, kWrites⟩, trivial⟩, fun e he => by cases he⟩, Nat.le_refl 0⟩

theorem kLegalI {E : RuntimeEnv A} :
    ∀ fn spec, kSpecs fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd := by
  intro fn spec hS xs V rd hpre
  simp only [kSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) kLegal
  · cases hS

/-! ### The forcing -/

theorem kw₁ : WritesOnly krd krd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly krd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem kz₁ : WordAt krd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem krel : ReleaseClosure 0x80 kV₁ krd₁ kVr krd₁ :=
  ⟨OwnForce.fHdr, 0x1000, 3, [0x40, 0x100], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨dF, 40, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem kapp (E : RuntimeEnv A) :
    Apply1 kSpecs E 0x80 (box 0) (ks.g.V.setThunk 0x40 mHdr 24 0 0) krd₁ (.ok (0x100, kV₃, krd₃)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 3, [0x40, 0x100], by decide, ?_⟩
  simp only [show applyCase ([0x40, 0x100] : List Nat).length 3 [box 0].length = .exact by decide]
  exact ⟨kSpec, rfl, kVr, krd₁, krel, ⟨rfl, rfl, rfl⟩, _, rfl, rfl⟩

/-- **The application's domain** at any continuation met at the code's
end view (`kV₃`), through `IRun.iLifts`: the mark of `T` reserving
nothing of `lQ`, and at **every** end `τ` of its segment the drop's
conditions (`LiftAt`). -/
theorem kDomP (E : RuntimeEnv A) {Pc : Nat → RunState → Prop}
    (hb : ∀ u : RunState, u.g.V = kV₃ → Pc 0x100 u) :
    ApplyDom A [] lQ lQ lheld kSpecs E Pc 2 (ks.thunkClaim 0x40 mHdr 24 0x80 krd₁) 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (ks.thunkClaim 0x40 mHdr 24 0x80 krd₁).g.V.heap 0x80 = some dF from
    (by decide : kV₁.heap 0x80 = some dF)] at ho
  cases ho
  simp only [show applyCase ([0x40, 0x100] : List Nat).length 3 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, dF.extent) ∈ kV₁.blocks by decide), fun h => h.elim⟩,
      fun h => absurd rfl h⟩,
    fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro hd hl ht hidle hV hrd hm hmt hpre
  refine ⟨kLegalI (E := E) 0x1000 kSpec rfl _ _ _ hpre, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hpre
  obtain ⟨rfl, he⟩ := hx
  cases he
  have hA : (s₁.callee (argRefs ([0x40, 0x100] ++ [box 0]))).At (CallState.entry dxs kVr krd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (kRun (E := E)).iLifts (Ψ := [(lQ, lheld)]) (fun _ h => h) hA hd hl ht (fun _ => hidle)
    (fun _ _ h => by cases h) (fun _ _ h => nomatch h) ⟨.inr fun _ _ _ _ h => h, ?_⟩
  intro τ hS hVτ _ hdτ _ _ hAτ
  have hτi : τ.g.CallIdle := hS.2.1
  refine ⟨fun _ _ _ => ⟨hdτ.callReads_of_at hAτ (fun _ h => h.elim), fun c _ o ho _ => ?_,
      fun _ h => h.elim, fun _ _ h => h.elim, fun c o ho => ?_⟩, fun _ _ _ _ _ => ⟨hτi, hb _ rfl⟩⟩
  · change kV₂.heap c = some o at ho
    rw [kV₂_heap] at ho
    rcases kH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
  · change kV₂.heap c = some o at ho
    rw [kV₂_heap] at ho
    rcases kH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)

/-- **The forcing of `T`, lent by the frame, made shared by its closure's
code, to the distinct unshared result `K`**
(`ThunkForce.ownRunLentSharedDisjoint`): the application's end `u₀`
holds `K` unshared, so the marking phase is the result's own
`lean_mark_mt(K)` (object.cpp:569-570), not the other threads' steps
alone; at the store's end `K` is shared and `T`'s value is `K`. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u₀ v u : RunState),
    GRun (OwnStep A [] lQ lheld) (OtherStep A [] lQ lheld) c p ks u ∧
      u₀.g.V = kV₃ ∧ u₀.g.V.heap 0x100 = some OwnForce.hK ∧ isUnshared OwnForce.hK.1.rc = true ∧
      ThunkForceShared.MarkPhase A [] lQ lheld 0x100 u₀ v ∧
      ¬ ((∃ c p, GRun (fun _ _ _ _ => False) (OtherStep A [] lQ lheld) c p u₀ v) ∧
        (IsScalar 0x100 ∨ ∃ o, u₀.g.V.heap 0x100 = some o ∧ isUnshared o.1.rc = false)) ∧
      v.g.V.heap 0x40 = some ((dTo (-1)).1, .sealed .thunk 24 [0, 0]) ∧
      u = v.thunkStore 0x40 (dTo (-1)).1 24 0x100 (writeBytes v.g.rd (0x40 + 8) (leBytes 8 0x100)) ∧
      (∃ o, u.g.V.heap 0x100 = some o ∧ isUnshared o.1.rc = false) ∧
      u.g.V.heap 0x40 = some ((dTo (-1)).1, .sealed .thunk 24 [0x100, 0]) ∧
      Discipline lQ lheld u := by
  obtain ⟨c, p, u₀, v, u, hrun, huV, -, hph, -, hvt, hu, -, -, hd, -, -, -, hres⟩ :=
    ThunkForce.ownRunLentSharedDisjoint (Ψ := []) (A := A) (E := E) (hdr₂ := (dTo (-1)).1) ks kdisc
      kwf.laid.laidOff ktoks (GState.callIdle_nil rfl) (fun h => h) (by decide) rfl (by decide)
      (by decide) kw₁ kz₁ (kapp E) (by rw [kV₃_heap]; rfl) (by decide)
      (kDomP E fun _ _ _ _ _ _ _ _ _ h => h)
      (fun h => absurd h (by decide))
  have hK₀ : u₀.g.V.heap 0x100 = some OwnForce.hK := by rw [huV, kV₃_heap]; rfl
  refine ⟨c, p, u₀, v, u, hrun, huV, hK₀, by decide, hph, ?_, hvt, hu, hres (by decide), ?_, hd⟩
  · rintro ⟨-, hs | ⟨o, ho, hsh⟩⟩
    · exact absurd hs (by decide)
    · rw [hK₀] at ho; cases ho; exact absurd hsh (by decide)
  · rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _

end Distinct

end LeanObjectModelTests.OwnForceLent
