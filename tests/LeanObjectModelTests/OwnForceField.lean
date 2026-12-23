/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForce

/-!
# Forcing a thunk borrowed from a field, on a small heap

Non-vacuity of `OwnForceField.lean`, every premise discharged on a
concrete heap and bytes. In both fixtures the caller's frame holds a
parent `P` (`0x200`, count 1, protected: `Q = {P}`) whose one field is
an unforced thunk `T` (`0x40`), which no thread holds a reference to and
which is not protected: the merged `ThunkForce.ownRun` does not apply
(its `ForceDom` asks `Q t` and the caller's reference to `t`).
- **Unshared to the end** (`ThunkForce.ownRunField_direct`,
  `ThunkGetAny.ownRunField_direct`): `T` at count 1 (`P`'s field), its
  closure `F` (`0x80`, exclusive, the identity code `OwnForce.mSpec`)
  applied to `lean_box(0)`; `ForceDomField` met, its end guard (`T`
  unshared when the application returns) holding at the application's
  end. The run ends with `T` forced to `box 0`, `P` still reached and
  its edge to `T` kept. Without the caller's reference to `P` the path
  premise fails (`no_path`).
- **Made shared by its own closure** (`ThunkForce.ownRunFieldShared`):
  `T` at count 2 (`P`'s field and its closure's capture), its closure
  `mF` (`0x80`, exclusive) capturing `T`, of a code of two arguments
  that runs `lean_mark_mt` on its first, `T`, and returns it
  (`mSpec`). The release frees `mF`, moving the capture's reference to
  the callee; the code's mark takes `T` (a leaf once claimed, `[0, 0]`)
  to `markMtRc 2 = -2`, shared. The forcing then follows the runtime's
  re-read (object.cpp:566): `lean_mark_mt` of the result, `T` itself,
  already shared (`MarkPhase.of_result_keep`), and the store of
  `m_value`. The run ends with `T` shared, its value itself (the code's
  result: the cycle `T.m_value = T` the model admits; counts balance,
  `P`'s field and `T`'s value the two references), `P` reached and its
  edge kept, and the result shared.
-/

namespace LeanObjectModelTests.OwnForceField

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-- The parent: one field, the thunk. -/
def P : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def Q : Nat → Prop := fun q => q = 0x200

/-- The thunk is not protected. -/
theorem tQ : ¬ Q 0x40 := by unfold Q; decide

/-- The caller's frame's reference, to `P`. -/
def held : Nat → Nat := heldOf [(0x200, 1)]

/-! ## A thunk borrowed from a field, unshared to the end -/

def l : List (Nat × Obj) := [(0x40, OwnForce.T), (0x80, OwnForce.F), (0x200, P)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 24), (0x200, 16)]⟩

def rd : ByteReader := readerOf l

def s : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False⟩

theorem wf : V.WF A rd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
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

/-- Nothing refers to `P`. -/
theorem not_reach_P {roots : Nat → Prop} (hr : ¬ roots 0x200) :
    ¬ OwnedReach V.heap [] (fun _ => True) roots 0x200 := by
  have key : ∀ p ∈ l, p.2.2.refs.count 0x200 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem disc : Discipline Q held s where
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [show s.g.V.heap 0x200 = some P from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_P ?_, not_reach_P ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show s.g.V.heap 0x200 = some P from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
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

theorem laid : s.Laid A held := wf.laid.laidOff

theorem toks : s.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [s, V] at hb

/-- `P`'s field is an owning edge to `T`. -/
theorem edge : s.g.OwnsEdge 0x200 0x40 := ⟨P, rfl, by decide⟩

/-! ### The forcing's states -/

def rd₁ : ByteReader := writeBytes rd 0x50 (leBytes 8 0)

def V₁ : AllocView := V.setThunk 0x40 OwnForce.tHdr 24 0 0

def Vr : AllocView := V₁.freeObj 0x80

def V' : AllocView := Vr.setThunk 0x40 OwnForce.tHdr 24 (box 0) 0

def rd' : ByteReader := writeBytes rd₁ 0x48 (leBytes 8 (box 0))

theorem hw₁ : WritesOnly rd rd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly rd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hz₁ : WordAt rd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem hrel {rdc : ByteReader} : ReleaseClosure 0x80 V₁ rdc Vr rdc :=
  ⟨OwnForce.fHdr, 0x1000, 1, [], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨OwnForce.F, 24, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem happ (E : RuntimeEnv A) : Apply1 OwnForce.mSpecs E 0x80 (box 0) V₁ rd₁ (.ok (box 0, Vr, rd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 1, [], by decide, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨OwnForce.mSpec, rfl, Vr, rd₁, hrel, trivial, ⟨[], none⟩, rfl, rfl, box_isScalar 0, rfl, rfl⟩

theorem hforce (E : RuntimeEnv A) :
    ThunkForce OwnForce.mSpecs E 0x40 s.g.V s.g.rd (.ok (box 0, V', rd')) :=
  ⟨OwnForce.tHdr, 24, 0x80, rfl, by decide, rd₁, hw₁, hz₁, Vr, rd₁, OwnForce.tHdr, happ E, by decide, rfl,
    fun x hx => writeBytes_writesOnly rd₁ 0x48 (leBytes 8 (box 0)) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

theorem app_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 OwnForce.mSpecs E 0x80 (box 0) (s.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0) rdc
      (.ok (r, W, rdw))) :
    r = box 0 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (s.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0).heap 0x80 = some OwnForce.F by decide] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, hpost⟩ := h
  simp only [OwnForce.mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨obs, -, hg, -⟩ := hpost
  have hg' : [box 0] = [r] := hg
  simp only [List.cons.injEq, and_true] at hg'
  exact hg'.symm

/-- **The field forcing's domain, met**: `T` unshared; the application's
domain at the claim's state, the identity code's contract met with no
step (`OwnForce.liftsReturn`), its end guard `T` unshared after the
release (`F`'s free leaves `T` claimed at count 1); the result a scalar
word. -/
theorem hdom (E : RuntimeEnv A) : ForceDomField A [] Q held OwnForce.mSpecs E s 0x40 := by
  intro hdr size c ht
  rw [show s.g.V.heap 0x40 = some OwnForce.T from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h _ => ?_⟩⟩
  rotate_left
  · rw [app_result h]; decide
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (s.thunkClaim 0x40 OwnForce.tHdr 24 0x80 rdc).g.V.heap 0x80 = some OwnForce.F from
    (by decide : V₁.heap 0x80 = some OwnForce.F)] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, OwnForce.F.extent) ∈ V₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' hrc s₁ hRE => ?_⟩
  simp only [OwnForce.mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have ha : argRefs ([] ++ [box 0]) = resultRefs (box 0) := funext fun q => by
    simp only [List.nil_append, argRefs, resultRefs, List.count_singleton]
    by_cases hs : IsScalar q
    · simp [hs, box_isScalar]
    · have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      simp [hs, box_isScalar, Ne.symm hb]
  -- the release frees `F` alone
  have hVc : Vc = Vr := by
    obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := hrc
    rw [show (s.thunkClaim 0x40 OwnForce.tHdr 24 0x80 rdc).g.V.heap 0x80 = some OwnForce.F from
      (by decide : V₁.heap 0x80 = some OwnForce.F)] at ho
    cases ho
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)] at h
    obtain ⟨o, n, -, -, rfl, -⟩ := h
    rfl
  obtain ⟨-, -, K, -, rfl⟩ := hRE
  refine OwnForce.liftsReturn (box 0) (by decide) ha (fun obs out h => ?_) (Nat.le_refl 0) ?_
  · match out, h with
    | .ok (r, W, rdw), ⟨h0, hg, _, h1, h2⟩ =>
      have hg' : [] ++ [box 0] = [r] := hg
      simp only [List.nil_append, List.cons.injEq, and_true] at hg'
      subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩
  · intro o ho
    change Vc.heap 0x40 = some o at ho
    rw [hVc, show Vr.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [0, 0]) by decide] at ho
    cases ho; decide

/-- **The forcing of `T`, borrowed from `P`'s field, as one run of the
caller's** (`ThunkForce.ownRunField_direct`): the claim, `F`'s release,
the identity code, the store; `T` forced to `box 0`, `F` freed, the
call holding what it held, `P` reached and its edge to `T` kept. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p s u ∧
      u.g.V = V' ∧ u.g.V.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [box 0, 0]) ∧
      u.g.V.heap 0x80 = none ∧ u.mine = s.mine ∧ Discipline Q held u ∧
      CallAccessible held u 0x200 ∧ u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -, hd, -, -, -, hz, he⟩ :=
    ThunkForce.ownRunField_direct s (hforce E) (hdom E) disc laid toks (GState.callIdle_nil rfl) rfl
      (by decide) edge tQ
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hV]; decide, hm, hd, hz, he⟩

/-- **`lean_thunk_get` of `T` through `P`'s field**
(`ThunkGetAny.ownRunField_direct`): the unforced thunk's forcing. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p s u ∧ u.g.V = V' ∧
      u.g.OwnsEdge 0x200 0x40 := by
  have hget : ThunkGetAny OwnForce.mSpecs E 0x40 s.g.V s.g.rd (.ok (box 0, V', rd')) :=
    ⟨OwnForce.tHdr, 24, 0, 0x80, rfl, by rw [iteT rfl]; exact hforce E⟩
  obtain ⟨c, p, u, hrun, hV, -, -, -, -, -, -, -, -, he⟩ :=
    ThunkGetAny.ownRunField_direct s hget (fun _ _ _ _ => hdom E) disc laid toks (GState.callIdle_nil rfl)
      rfl (by decide) edge tQ
  exact ⟨c, p, u, hrun, hV, he⟩

/-- **Without the caller's reference to `P`, the path premise fails**:
at a caller's frame holding nothing, `P` is no root, and nothing refers
to it. -/
theorem no_path : ¬ OwnedReach s.g.V.heap s.g.L Q (fun a => Q a ∧ 0 < s.mine a + (fun _ => 0) a) 0x200 := by
  intro h
  cases h with
  | root h => exact absurd h.2 (by decide)
  | edge _ hy hlt _ =>
    have key : ∀ p ∈ l, p.2.2.refs.count 0x200 = 0 := by decide
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

/-! ## A thunk borrowed from a field, made shared by its own closure -/

/-- `T`, at count 2: `P`'s field and its closure's capture. -/
def mHdr : ObjHdr := ⟨2, 24, 0, Layout.tagThunk⟩
def mT : Obj := (mHdr, .sealed .thunk 24 [0, 0x80])

/-- The closure, exclusive, capturing `T`, of a code of two arguments. -/
def mF : Obj := (OwnForce.fHdr, .closure 0x1000 2 [0x40])

def ml : List (Nat × Obj) := [(0x40, mT), (0x80, mF), (0x200, P)]

def mV : AllocView := ⟨.ofList ml, [], [(0x40, 24), (0x80, 32), (0x200, 16)]⟩

def mrd : ByteReader := readerOf ml

def ms : RunState := ⟨⟨mV, mrd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False⟩

theorem mwf : mV.WF A mrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ mV.blocks, ((LeanHeap.ofList ml b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ ml, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList ml b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [mV] at hq

theorem m_not_reach_P {roots : Nat → Prop} (hr : ¬ roots 0x200) :
    ¬ OwnedReach mV.heap [] (fun _ => True) roots 0x200 := by
  have key : ∀ p ∈ ml, p.2.2.refs.count 0x200 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem mdisc : Discipline Q held ms where
  inv := show GlobalInv mV held [] [] from
    ⟨globalCount_of_check (l := ml) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList ml
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [show ms.g.V.heap 0x200 = some P from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨m_not_reach_P ?_, m_not_reach_P ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show ms.g.V.heap 0x200 = some P from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [ms])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [ms]) fun _ _ => by simp [ms]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem mlaid : ms.Laid A held := mwf.laid.laidOff

theorem mtoks : ms.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ms, mV] at hb

theorem medge : ms.g.OwnsEdge 0x200 0x40 := ⟨P, rfl, by decide⟩

/-! ### The forcing's states -/

def mrd₁ : ByteReader := writeBytes mrd 0x50 (leBytes 8 0)

/-- `T` claimed: both slots null. -/
def mV₁ : AllocView := mV.setThunk 0x40 mHdr 24 0 0

/-- After the release: `mF` freed, its capture's reference the callee's. -/
def mVr : AllocView := mV₁.freeObj 0x80

/-- `T` claimed, a leaf. -/
def mT₁ : Obj := (mHdr, .sealed .thunk 24 [0, 0])

theorem mVr_T : mVr.heap 0x40 = some mT₁ := by decide

/-- After the code's `lean_mark_mt(T)`: `T` at `markMtRc 2 = -2`. -/
def mV₂ : AllocView := { mVr with heap := mVr.heap.markRc [0x40] markMtRc }

def mrd₂ : ByteReader := writeBytes mrd₁ 0x40 (rcBytes (markMtRc mT₁.1.rc))

def mHdr₂ : ObjHdr := { mHdr with rc := markMtRc 2 }

theorem mV₂_T : mV₂.heap 0x40 = some (mHdr₂, .sealed .thunk 24 [0, 0]) := by decide

/-- The code's observation: its mark of `T`. -/
def mObs : ICallObs := ⟨[.mark 0x40 [] mV₂ mrd₂], none⟩

/-- A code of two arguments that marks the first, `T`, and returns it,
at the entry `lean_apply_1(mF, box 0)` reaches from the claim. -/
def mSpec : CodeSpec where
  Pre xs V rd := xs = [0x40, box 0] ∧ V = mVr ∧ rd = mrd₁
  Exec _ _ _ io out := io = mObs ∧ out = .ok (0x40, mV₂, mrd₂)
  bound _ _ := 0

def mSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some mSpec else none

theorem mMarkSet : MarkSet isUnshared mVr.heap 0x40 [0x40] := markSet_leaf mVr_T (by decide) rfl

theorem mWrites : MarkWrites [0x40] markMtRc mVr mrd₁ mV₂ mrd₂ := markWrites_leaf (rd := mrd₁) mVr_T

theorem mPre : MarkMtPre 0x40 mVr := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [mVr_T]; rfl), fun M hM c hc o ho sz fs => ?_⟩
  have hc' := (hM.mem_iff mMarkSet c).mp hc
  rw [List.mem_singleton] at hc'; subst hc'
  rw [mVr_T] at ho; cases ho; simp [mT₁]

theorem mRet : MarkRet mVr.heap mrd₁ 0x40 [] mV₂.heap mrd₂ := by
  refine ⟨_, .step (.mark (x := 0x40) (rest := []) (o := mT₁) rfl (by decide) mVr_T (by decide)) (.refl _),
    rfl, rfl, fun c hc => ?_, fun c hc o ho => ?_, fun c hc o ho y h1 h2 => ?_⟩
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc; decide
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    rw [mVr_T] at ho; cases ho
    exact writeBytes_bytesAt _ _ _
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    exact writeBytes_writesOnly _ 0x40 _ y (.inr (by simpa [rcBytes] using h1))

theorem mRefs : argRefs [0x40, box 0] = resultRefs 0x40 := funext fun q => by
  rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
  by_cases hq : q = 0x40
  · subst hq; simp [argRefs, single, resultRefs, show ¬ IsScalar 0x40 by decide]
  · simp [argRefs, single, resultRefs, hq]

theorem mLegal {E : RuntimeEnv A} : mSpec.Legal E [0x40, box 0] mVr mrd₁ := by
  rintro io out ⟨rfl, rfl⟩
  refine ⟨⟨⟨by decide, rfl, _, .mark (.inr (show 0 < argRefs [0x40, box 0] 0x40 by decide)) (by decide)
    mPre (fun h => ?_) mRet (.nil _), rfl, rfl, mRefs, rfl, rfl⟩,
    ⟨⟨[0x40], mMarkSet, mWrites⟩, trivial⟩, fun e he => by cases he⟩, Nat.le_refl 0⟩
  rcases h with h | ⟨o, ho, hu⟩
  · exact absurd h (by decide)
  · rw [show (CallState.entry [0x40, box 0] mVr mrd₁).view.heap 0x40 = some mT₁ from mVr_T] at ho
    cases ho; exact absurd hu (by decide)

theorem mLegalI {E : RuntimeEnv A} :
    ∀ fn spec, mSpecs fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd := by
  intro fn spec hS xs V rd hpre
  simp only [mSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) mLegal
  · cases hS

theorem mw₁ : WritesOnly mrd mrd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly mrd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem mz₁ : WordAt mrd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem mrel : ReleaseClosure 0x80 mV₁ mrd₁ mVr mrd₁ :=
  ⟨OwnForce.fHdr, 0x1000, 2, [0x40], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨mF, 32, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

/-- `lean_apply_1(mF, box 0)` from the claim: `mF` freed, then its code
marks `T` and returns it. -/
theorem mapp (E : RuntimeEnv A) :
    Apply1 mSpecs E 0x80 (box 0) (ms.g.V.setThunk 0x40 mHdr 24 0 0) mrd₁ (.ok (0x40, mV₂, mrd₂)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 2, [0x40], by decide, ?_⟩
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨mSpec, rfl, mVr, mrd₁, mrel, ⟨rfl, rfl, rfl⟩, _, rfl, rfl⟩

/-- **The application's domain, its continuation the result private**:
the release's (`mF` exclusive, not protected), and the code's contract
among other threads, whose one event, the mark of `T`, reserves nothing
of `Q` (`MarkDom`: `T` a leaf once claimed) and ends idle; at the
application's end `T`, the result, is shared (`ResultPrivate`'s shared
case). -/
theorem mDom (E : RuntimeEnv A) : ApplyDom A [] Q Q held mSpecs E
    (fun w u => w = 0x40 → u.g.V = mV₂ → u.g.rd = mrd₂ → ResultPrivate Q held w u)
    2 (ms.thunkClaim 0x40 mHdr 24 0x80 mrd₁) 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (ms.thunkClaim 0x40 mHdr 24 0x80 mrd₁).g.V.heap 0x80 = some mF from
    (by decide : mV₁.heap 0x80 = some mF)] at ho
  cases ho
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, mF.extent) ∈ mV₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro _ _ _ hidle hV _ _ _ hpre
  refine ⟨mLegalI (E := E) 0x1000 mSpec rfl _ _ _ hpre, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hpre
  obtain ⟨rfl, he⟩ := hx
  cases he
  refine ⟨hidle, .inr fun M hM x hx => ?_, fun τ hS hτV _ _ _ _ => ⟨hS.2.1, fun _ hu _ => ?_⟩⟩
  · rw [hV] at hM
    have hx' := (hM.mem_iff mMarkSet x).mp hx
    rw [List.mem_singleton] at hx'; subst hx'
    unfold Q; decide
  · exact .inr (.inl ⟨_, by rw [hu]; exact mV₂_T, by decide⟩)

/-- **The forcing of `T`, borrowed from `P`'s field and made shared by
its own closure's code, as one run of the caller's**
(`ThunkForce.ownRunFieldShared`): the claim, `mF`'s release, the code's
mark of `T`, the runtime's re-read finding `T` shared (object.cpp:566)
and `lean_mark_mt` of the result, `T`, already shared, then the store;
the call holding what it held, `P` reached and its edge to `T` kept,
`T` shared at the end and forced to itself. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms u ∧
      (∃ o, u.g.V.heap 0x40 = some o ∧ isUnshared o.1.rc = false ∧
        o.2 = .sealed .thunk 24 [0x40, 0]) ∧
      u.mine = ms.mine ∧ Discipline Q held u ∧
      CallAccessible held u 0x200 ∧ u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, u₀, v, u, hrun, -, -, -, hvt, rfl, hm, -, hd, -, -, -, hz, he, -⟩ :=
    ThunkForce.ownRunFieldShared (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks (GState.callIdle_nil rfl)
      (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁ (mapp E) mV₂_T
      (by decide) (mDom E) (fun h => absurd h (by decide))
  refine ⟨c, p, _, hrun, ⟨(mHdr₂, .sealed .thunk 24 [0x40, 0]), ?_, by decide, rfl⟩, hm, hd, hz, he⟩
  simp [RunState.thunkStore, AllocView.setThunk, LeanHeap.set]

/-- **`lean_thunk_get` and `lean_thunk_get_own` of the same thunk**
(`ThunkGetAny.ownRunFieldShared`, `ThunkGetOwn.ownRunFieldShared`): the
same premises, the forcing's run; for `lean_thunk_get_own`, each
`lean_inc` of the result, `T` (shared, an atomic increment), extends it
to a run ending holding the returned reference. -/
example (E : RuntimeEnv A) :
    (∃ (c p : Nat → Nat) (u : RunState), GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms u ∧
      u.g.OwnsEdge 0x200 0x40) ∧
    ∃ u : RunState, ∀ V' rd', Inc 0x40 u.g.V u.g.rd (.ok (V', rd')) →
      ∃ (c p : Nat → Nat) (w : RunState), GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms w ∧
        w.g.V = V' ∧ (∀ q, w.mine q = ms.mine q + resultRefs 0x40 q) ∧ w.g.OwnsEdge 0x200 0x40 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, p, -, -, u, hrun, -, -, -, -, -, -, -, -, -, -, -, -, he, -⟩ :=
      ThunkGetAny.ownRunFieldShared (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks
        (GState.callIdle_nil rfl) (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁
        (mapp E) mV₂_T (by decide) (mDom E) (fun h => absurd h (by decide))
    exact ⟨c, p, u, hrun, he⟩
  · obtain ⟨-, -, -, -, u, -, -, -, -, -, hinc⟩ :=
      ThunkGetOwn.ownRunFieldShared (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks
        (GState.callIdle_nil rfl) (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁
        (mapp E) mV₂_T (by decide) (mDom E) (fun h => absurd h (by decide))
    refine ⟨u, fun V' rd' h => ?_⟩
    obtain ⟨c, p, w, hrun, hV, -, hm, -, -, -, -, -, -, he⟩ := hinc V' rd' h
    exact ⟨c, p, w, hrun, hV, hm, he⟩

end LeanObjectModelTests.OwnForceField
