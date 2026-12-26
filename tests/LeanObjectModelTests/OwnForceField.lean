/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForce

/-!
# Forcing a thunk borrowed from a field, on a small heap

Non-vacuity of `OwnForceField.lean`, every premise discharged on a
concrete heap and bytes. In the direct fixtures (all but `Edge`, which
holds only a root `R` whose field is `P`, `Q = {P, R}`) the caller's
frame holds a parent `P` (`0x200`, count 1, protected: `Q = {P}`) whose one field is
an unforced thunk `T` (`0x40`), which no thread holds a reference to and
which is not protected: the merged `ThunkForce.ownRun` does not apply
(beside `ForceDom` it asks `Q t` and the caller's reference to `t`,
premises of the theorem; `ForceDom` itself is met here with neither).
- **Unshared to the end** (`ThunkForce.ownRunField_direct`,
  `ThunkGetAny.ownRunField_direct`): `T` at count 1 (`P`'s field), its
  closure `F` (`0x80`, exclusive, the identity code `OwnForce.mSpec`)
  applied to `lean_box(0)`; the merged `ForceDom` met, `T` unshared at
  the selected outcome (`hu'`). The run ends with `T` forced to `box 0`,
  `P` still reached and its edge to `T` kept. Without the caller's
  reference to `P` the path premise fails (`no_path`).
- **A path with an edge** (`Edge`, `ThunkForce.ownRunField`,
  `GRun.fieldReach`): the parent reached through a held protected root's
  edge, the path again at the run's end.
- **A heap result** (`ThunkGetOwn.ownRunField_direct`): `T`'s closure
  captures `K` and returns it; `lean_thunk_get_own` moves `K`'s
  reference into `T`, then increments it (`ThunkGetOwnDom` met); were
  `K` protected the domain would fail (`kdomO_rejects`).
- **Made shared by its own closure** (`ThunkForce.ownRunFieldShared`,
  `ThunkForce.ownRunFieldSharedDisjoint`, `ThunkGetAny.ownRunFieldShared`,
  `ThunkGetOwn.ownRunFieldSharedInc`): `T` at count 2 (`P`'s field and
  its closure's capture), its closure `mF` (`0x80`, exclusive) capturing
  `T`, of a code of two arguments that runs `lean_mark_mt` on its first,
  `T`, and returns it (`mSpec`). The release frees `mF`, moving the
  capture's reference to the callee; the code's mark takes `T` (a leaf
  once claimed, `[0, 0]`) to `markMtRc 2 = -2`, shared. The forcing then
  follows the runtime's re-read (object.cpp:569): `lean_mark_mt` of the
  result, `T` itself, already shared (`MarkPhase.of_result_keep`), and
  the store of `m_value`. The run ends with `T` shared, its value itself
  (the code's result: the cycle `T.m_value = T` the model admits; counts
  balance, `P`'s field and `T`'s value the two references), `P` reached
  and its edge kept, the protected path again a premise (`GRun.fieldReach`),
  and the result shared; `lean_thunk_get_own`'s increment taken.
- **A distinct unshared result** (`Distinct`,
  `ThunkForce.ownRunFieldSharedDisjoint`): the closure captures `T` and
  `K`; its code marks `T`, drops it (`T` shared) and returns `K`,
  unshared; the result's marking marks `K`, `T`'s header kept.
- **Two returns** (`TwoReturns`): a code whose contract admits both a
  return leaving `T` untouched and one marking it; the first lifts
  through `ThunkForce.ownRunField`, the second through
  `ThunkForce.ownRunFieldShared`, and an unshared guard in the
  application's continuation (the replaced design) fails
  (`old_guard_excludes`).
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

def s : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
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

/-- **The forcing's domain, met** (the merged `ForceDom`): `T` unshared;
the application's domain at the claim's state, the identity code's
contract met with no step (`OwnForce.liftsReturn`); the result a scalar
word. -/
theorem hdom (E : RuntimeEnv A) : ForceDom A [] Q held OwnForce.mSpecs E s 0x40 := by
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

/-- At the selected outcome `T`, forced, is still at count 1. -/
theorem hu' : ∀ o, V'.heap 0x40 = some o → isUnshared o.1.rc = true := fun o ho => by
  rw [show V'.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [box 0, 0]) by decide] at ho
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
    ThunkForce.ownRunField_direct s (hforce E) (hdom E) hu' disc laid toks (GState.callIdle_nil rfl) rfl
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
    ThunkGetAny.ownRunField_direct s hget (fun _ _ _ _ => hdom E) (fun _ => hu') disc laid toks (GState.callIdle_nil rfl)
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

/-! ## A protected path with an edge

The caller's frame holds a root `R` (`0x300`, protected) whose field is
`P` (count 1, protected, held by no one), whose field is `T`: the path
to the parent is `R`'s edge to `P` (`OwnedReach.edge`), not a root.
`ThunkForce.ownRunField` lifts the forcing, and `GRun.fieldReach` gives
the protected path at the run's end, again through `R`'s edge (`P` no
root there: neither the call nor its frame holds it), so a further
field lift from `P` can follow. -/

section Edge

def R : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x200] [])

def eQ : Nat → Prop := fun q => q = 0x200 ∨ q = 0x300

def eheld : Nat → Nat := heldOf [(0x300, 1)]

def el : List (Nat × Obj) := [(0x40, OwnForce.T), (0x80, OwnForce.F), (0x200, P), (0x300, R)]

def eV : AllocView := ⟨.ofList el, [], [(0x40, 24), (0x80, 24), (0x200, 16), (0x300, 16)]⟩

def erd : ByteReader := readerOf el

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

/-- What owning edges reach from roots the call does not hold: neither
`R` (nothing refers to it) nor `P` (only `R` does). -/
theorem e_not_reach {roots : Nat → Prop} {a : Nat} (ha : a = 0x200 ∨ a = 0x300)
    (hr : ¬ roots 0x200) (hr' : ¬ roots 0x300) :
    ¬ OwnedReach eV.heap [] (fun _ => True) roots a := by
  have kR : ∀ p ∈ el, p.2.2.refs.count 0x300 = 0 := by decide
  have nR : ¬ OwnedReach eV.heap [] (fun _ => True) roots 0x300 := fun h => by
    cases h with
    | root h => exact hr' h
    | edge _ hy hlt _ => rw [kR _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)
  rcases ha with rfl | rfl
  · intro h
    cases h with
    | root h => exact hr h
    | @edge y _ o hy' hy hlt _ =>
      have hp : 0 < o.2.refs.count 0x200 := by omega
      have hm := mem_of_lookup hy
      simp only [el, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact nR hy'
  · exact nR

theorem edisc : Discipline eQ eheld es where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv eV eheld [] [] from
    ⟨globalCount_of_check (l := el) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + eheld q ≤ eheld q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + eheld q ≤ eheld q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList el
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl <;> simp only [show es.g.V.heap 0x200 = some P from rfl,
      show es.g.V.heap 0x300 = some R from rfl, Option.some.injEq] at hx <;> subst hx <;>
      exact absurd hrc (by decide)
  owned a o ha ho h := by
    have hroot : ∀ q, q = 0x200 ∨ q = 0x300 → ¬ (es.mine q + eheld q < es.g.held q ∨
        (∃ o, es.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ es.g.D) := by
      rintro q hq (h' | ⟨⟨o', ho', h0⟩, -⟩)
      · rcases hq with rfl | rfl <;> exact absurd h' (by decide)
      · rcases hq with rfl | rfl <;>
          simp only [show es.g.V.heap 0x200 = some P from rfl, show es.g.V.heap 0x300 = some R from rfl,
            Option.some.injEq] at ho' <;> subst ho' <;> exact absurd h0 (by decide)
    refine ⟨e_not_reach ha (hroot _ (.inl rfl)) (hroot _ (.inr rfl)), e_not_reach ha ?_ ?_⟩ <;>
      intro h <;> cases h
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

theorem etoks : es.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [es, eV] at hb

/-- The path to `P`: `R`, held, then its edge. -/
theorem epath : OwnedReach es.g.V.heap es.g.L eQ (fun a => eQ a ∧ 0 < es.mine a + eheld a) 0x200 :=
  .edge (.root ⟨.inr rfl, by decide⟩) (show es.g.V.heap 0x300 = some R from rfl) (by decide) (.inl rfl)

theorem eedge : es.g.OwnsEdge 0x200 0x40 := ⟨P, rfl, by decide⟩

def eV' : AllocView := ((eV.setThunk 0x40 OwnForce.tHdr 24 0 0).freeObj 0x80).setThunk 0x40 OwnForce.tHdr 24
  (box 0) 0

def erd' : ByteReader := writeBytes (writeBytes erd 0x50 (leBytes 8 0)) 0x48 (leBytes 8 (box 0))

theorem eforce (E : RuntimeEnv A) : ThunkForce OwnForce.mSpecs E 0x40 es.g.V es.g.rd (.ok (box 0, eV', erd')) := by
  have hrel : ReleaseClosure 0x80 (eV.setThunk 0x40 OwnForce.tHdr 24 0 0) (writeBytes erd 0x50 (leBytes 8 0))
      ((eV.setThunk 0x40 OwnForce.tHdr 24 0 0).freeObj 0x80) (writeBytes erd 0x50 (leBytes 8 0)) :=
    ⟨OwnForce.fHdr, 0x1000, 1, [], by decide, by
      rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
      exact ⟨OwnForce.F, 24, by decide, by decide, rfl, fun _ _ => rfl⟩⟩
  have happ : Apply1 OwnForce.mSpecs E 0x80 (box 0) (eV.setThunk 0x40 OwnForce.tHdr 24 0 0)
      (writeBytes erd 0x50 (leBytes 8 0))
      (.ok (box 0, (eV.setThunk 0x40 OwnForce.tHdr 24 0 0).freeObj 0x80, writeBytes erd 0x50 (leBytes 8 0))) := by
    refine ⟨by simp, ?_⟩
    simp only [ApplyAux]
    rw [iteF (show ¬ IsScalar 0x80 by decide)]
    refine ⟨OwnForce.fHdr, 0x1000, 1, [], by decide, ?_⟩
    simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
    exact ⟨OwnForce.mSpec, rfl, _, _, hrel, trivial, ⟨[], none⟩, rfl, rfl, box_isScalar 0, rfl, rfl⟩
  exact ⟨OwnForce.tHdr, 24, 0x80, rfl, by decide, _,
    fun x hx => writeBytes_writesOnly erd 0x50 (leBytes 8 0) x (by simpa using hx),
    writeBytes_bytesAt _ _ _, _, _, OwnForce.tHdr, happ, by decide, rfl,
    fun x hx => writeBytes_writesOnly _ 0x48 (leBytes 8 (box 0)) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

theorem eapp_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 OwnForce.mSpecs E 0x80 (box 0) (es.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0) rdc
      (.ok (r, W, rdw))) :
    r = box 0 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (es.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0).heap 0x80 = some OwnForce.F by decide] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, hpost⟩ := h
  simp only [OwnForce.mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨obs, -, hg, -⟩ := hpost
  have hg' : [box 0] = [r] := hg
  simp only [List.cons.injEq, and_true] at hg'
  exact hg'.symm

theorem edom (E : RuntimeEnv A) : ForceDom A [] eQ eheld OwnForce.mSpecs E es 0x40 := by
  intro hdr size c ht
  rw [show es.g.V.heap 0x40 = some OwnForce.T from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h _ => ?_⟩⟩
  rotate_left
  · rw [eapp_result h]; decide
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (es.thunkClaim 0x40 OwnForce.tHdr 24 0x80 rdc).g.V.heap 0x80 = some OwnForce.F from
    (by decide : (eV.setThunk 0x40 OwnForce.tHdr 24 0 0).heap 0x80 = some OwnForce.F)] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _,
      (show (0x80, OwnForce.F.extent) ∈ (eV.setThunk 0x40 OwnForce.tHdr 24 0 0).blocks by decide),
      fun h => absurd h (by unfold eQ; decide)⟩,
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

/-- **The forcing through a protected path with an edge**
(`ThunkForce.ownRunField`), and **the path at the run's end**
(`GRun.fieldReach`): `P`, not held by the call or its frame there, is
reached through `R`'s edge, a premise for a further lift. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] eQ eheld) (OtherStep A [] eQ eheld) c p es u ∧ u.g.V = eV' ∧
      OwnedReach u.g.V.heap u.g.L eQ (fun a => eQ a ∧ 0 < u.mine a + eheld a) 0x200 ∧
      ¬ (0 < u.mine 0x200 + eheld 0x200) ∧ u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -, -, -, -, -, -, he⟩ :=
    ThunkForce.ownRunField es (eforce E) (edom E)
      (fun o ho => by
        rw [show eV'.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [box 0, 0]) by decide] at ho
        cases ho; decide)
      edisc ewf.laid.laidOff etoks (GState.callIdle_nil rfl) epath eedge (by unfold eQ; decide)
  exact ⟨c, p, u, hrun, hV, GRun.fieldReach hrun edisc (fun q => by rw [hm]; exact Nat.le_refl _) epath,
    by rw [hm]; decide, he⟩

end Edge

/-! ## `lean_thunk_get_own` of a thunk borrowed from a field, a heap result -/

/-- `P`'s field `T` (count 1), its exclusive closure `OwnForce.hF`
capturing `K` (`0x100`, count 1, the capture's), of the code returning
its capture (`OwnForce.kSpec`). -/
def kl : List (Nat × Obj) :=
  [(0x40, OwnForce.T), (0x80, OwnForce.hF), (0x100, OwnForce.hK), (0x200, P)]

def kV : AllocView := ⟨.ofList kl, [], [(0x40, 24), (0x80, 32), (0x100, 8), (0x200, 16)]⟩

def krd : ByteReader := readerOf kl

def ks : RunState := ⟨⟨kV, krd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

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

theorem k_not_reach_P {roots : Nat → Prop} (hr : ¬ roots 0x200) :
    ¬ OwnedReach kV.heap [] (fun _ => True) roots 0x200 := by
  have key : ∀ p ∈ kl, p.2.2.refs.count 0x200 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem kdisc : Discipline Q held ks where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv kV held [] [] from
    ⟨globalCount_of_check (l := kl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList kl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [show ks.g.V.heap 0x200 = some P from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨k_not_reach_P ?_, k_not_reach_P ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show ks.g.V.heap 0x200 = some P from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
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

theorem kedge : ks.g.OwnsEdge 0x200 0x40 := ⟨P, rfl, by decide⟩

def krd₁ : ByteReader := writeBytes krd 0x50 (leBytes 8 0)

def kV₁ : AllocView := kV.setThunk 0x40 OwnForce.tHdr 24 0 0

def kVr : AllocView := kV₁.freeObj 0x80

/-- After the store: `T` holding `K`. -/
def kV' : AllocView := kVr.setThunk 0x40 OwnForce.tHdr 24 0x100 0

def krd' : ByteReader := writeBytes krd₁ 0x48 (leBytes 8 0x100)

/-- After `lean_inc_ref(K)`: `K` at count 2. -/
def kV'' : AllocView := { kV' with heap := kV'.heap.setRc 0x100 (incRefN 1 1) }

def krd'' : ByteReader := writeBytes krd' 0x100 (rcBytes (incRefN 1 1))

theorem kw₁ : WritesOnly krd krd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly krd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem kz₁ : WordAt krd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem krel {rdc : ByteReader} : ReleaseClosure 0x80 kV₁ rdc kVr rdc :=
  ⟨OwnForce.fHdr, 0x2000, 2, [0x100], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨OwnForce.hF, 32, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem kapp (E : RuntimeEnv A) :
    Apply1 OwnForce.kSpecs E 0x80 (box 0) kV₁ krd₁ (.ok (0x100, kVr, krd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x2000, 2, [0x100], by decide, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨OwnForce.kSpec, rfl, kVr, krd₁, krel, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩

theorem kforce (E : RuntimeEnv A) :
    ThunkForce OwnForce.kSpecs E 0x40 ks.g.V ks.g.rd (.ok (0x100, kV', krd')) :=
  ⟨OwnForce.tHdr, 24, 0x80, rfl, by decide, krd₁, kw₁, kz₁, kVr, krd₁, OwnForce.tHdr, kapp E, by decide,
    rfl, fun x hx => writeBytes_writesOnly krd₁ 0x48 (leBytes 8 0x100) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

theorem kget (E : RuntimeEnv A) :
    ThunkGetAny OwnForce.kSpecs E 0x40 ks.g.V ks.g.rd (.ok (0x100, kV', krd')) :=
  ⟨OwnForce.tHdr, 24, 0, 0x80, rfl, by rw [iteT rfl]; exact kforce E⟩

theorem kinc : Inc 0x100 kV' krd' (.ok (kV'', krd'')) := by
  simp only [Inc, show ¬ IsScalar 0x100 by decide, ↓reduceIte]
  exact ⟨OwnForce.hK, by decide, rfl, fun x hx => writeBytes_writesOnly krd' 0x100 _ x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem kapp_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 OwnForce.kSpecs E 0x80 (box 0) (ks.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0) rdc
      (.ok (r, W, rdw))) :
    r = 0x100 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (ks.g.V.setThunk 0x40 OwnForce.tHdr 24 0 0).heap 0x80 = some OwnForce.hF by decide] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, hpost⟩ := h
  simp only [OwnForce.kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨obs, -, hg, -⟩ := hpost
  have hg' : [0x100, box 0] = [r, box 0] := hg
  simp only [List.cons.injEq, and_true] at hg'
  exact hg'.symm

/-- **The forcing's domain, met** (`ForceDom`), as `OwnForce.hhdom`. -/
theorem kdom (E : RuntimeEnv A) : ForceDom A [] Q held OwnForce.kSpecs E ks 0x40 := by
  intro hdr size c ht
  rw [show ks.g.V.heap 0x40 = some OwnForce.T from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h hsc => ?_⟩⟩
  rotate_left
  · rw [kapp_result h] at hsc; exact absurd hsc (by decide)
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (ks.thunkClaim 0x40 OwnForce.tHdr 24 0x80 rdc).g.V.heap 0x80 = some OwnForce.hF from
    (by decide : kV₁.heap 0x80 = some OwnForce.hF)] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, OwnForce.hF.extent) ∈ kV₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  simp only [OwnForce.kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine OwnForce.liftsReturn 0x100 (by decide) (funext OwnForce.hargs) (fun obs out h => ?_)
    (Nat.le_refl 0) trivial
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [0x100] ++ [box 0] = [r, box 0] := hg
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-- **The get's domain, met** (`ThunkGetOwnDom`): the result `K` is not
protected. -/
theorem kdomO (E : RuntimeEnv A) : ThunkGetOwnDom A [] Q held OwnForce.kSpecs E ks 0x40 := by
  intro hdr size v c ht
  rw [show ks.g.V.heap 0x40 = some OwnForce.T from rfl] at ht
  cases ht
  exact ⟨fun _ => ⟨kdom E, fun _ _ _ r _ _ h hq _ => by
    rw [kapp_result h] at hq; exact absurd hq (by unfold Q; decide)⟩, fun h => absurd rfl h⟩

/-- **`lean_thunk_get_own(T)` through `P`'s field, a heap result**
(`ThunkGetOwn.ownRunField_direct`): the forcing, `K`'s reference moved
into `T`, then `lean_inc_ref(K)`, an own step through `P`'s edge and
`T`'s; `K` at count 2, one reference `T`'s and one the call's. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ks u ∧
      u.g.V = kV'' ∧ u.g.V.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [0x100, 0]) ∧
      u.g.V.heap 0x100 = some (⟨2, 8, 0, 0⟩, .ctor [] []) ∧ u.mine 0x100 = 1 ∧
      u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -, -, -, -, -, -, he⟩ :=
    ThunkGetOwn.ownRunField_direct ks (kget E) kinc (kdomO E)
      (fun _ o ho => by
        rw [show kV'.heap 0x40 = some (OwnForce.tHdr, .sealed .thunk 24 [0x100, 0]) by decide] at ho
        cases ho; decide)
      kdisc kwf.laid.laidOff ktoks (GState.callIdle_nil rfl) rfl (by decide) kedge tQ
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hV]; decide,
    by rw [hm]; simp [ks, resultRefs]; decide, he⟩

/-- **The increment's guard rejects a protected result at a positive
count**: were `K` protected beside `P`, `ThunkGetOwnDom` would fail, `K`
at count 1 where the application returns it. -/
theorem kdomO_rejects (E : RuntimeEnv A) :
    ¬ ThunkGetOwnDom A [] (fun q => q = 0x200 ∨ q = 0x100) held OwnForce.kSpecs E ks 0x40 := by
  intro h
  obtain ⟨hF, -⟩ := h OwnForce.tHdr 24 0 0x80 rfl
  have := (hF rfl).2 krd₁ kw₁ kz₁ 0x100 kVr krd₁ (kapp E) (.inr rfl) (by decide) OwnForce.hK
    (by decide)
  exact absurd this (by decide)

/-! ## A thunk borrowed from a field, made shared by its own closure -/

/-- `T`, at count 2: `P`'s field and its closure's capture. -/
def mHdr : ObjHdr := ⟨2, 24, 0, Layout.tagThunk⟩
def mT : Obj := (mHdr, .sealed .thunk 24 [0, 0x80])

/-- The closure, exclusive, capturing `T`, of a code of two arguments. -/
def mF : Obj := (OwnForce.fHdr, .closure 0x1000 2 [0x40])

def ml : List (Nat × Obj) := [(0x40, mT), (0x80, mF), (0x200, P)]

def mV : AllocView := ⟨.ofList ml, [], [(0x40, 24), (0x80, 32), (0x200, 16)]⟩

def mrd : ByteReader := readerOf ml

def ms : RunState := ⟨⟨mV, mrd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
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

/-- A traversal starts at a root whose count passes. -/
theorem markReach_root {P : Int → Bool} {H : LeanHeap} {r c : Nat} (h : MarkReach P H r c) :
    ∃ o, H r = some o ∧ P o.1.rc = true := by
  induction h with
  | root ho hp => exact ⟨_, ho, hp⟩
  | child _ _ _ _ _ ih => exact ih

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
theorem mDomP (E : RuntimeEnv A) {Pc : Nat → RunState → Prop}
    (hb : ∀ u : RunState, u.g.V = mV₂ → Pc 0x40 u) :
    ApplyDom A [] Q Q held mSpecs E Pc 2 (ms.thunkClaim 0x40 mHdr 24 0x80 mrd₁) 0x80 [box 0] := by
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
  refine ⟨hidle, .inr fun M hM x hx => ?_, fun τ hS hτV _ _ _ _ => ⟨hS.2.1, hb _ hτV⟩⟩
  rw [hV] at hM
  have hx' := (hM.mem_iff mMarkSet x).mp hx
  rw [List.mem_singleton] at hx'; subst hx'
  unfold Q; decide

theorem mDom (E : RuntimeEnv A) : ApplyDom A [] Q Q held mSpecs E
    (fun w u => w = 0x40 → u.g.V = mV₂ → u.g.rd = mrd₂ → ResultPrivate Q held w u)
    2 (ms.thunkClaim 0x40 mHdr 24 0x80 mrd₁) 0x80 [box 0] :=
  mDomP E fun _ hu _ _ _ => .inr (.inl ⟨_, by rw [hu]; exact mV₂_T, by decide⟩)

/-- **The forcing of `T`, borrowed from `P`'s field and made shared by
its own closure's code, as one run of the caller's**
(`ThunkForce.ownRunFieldShared`): the claim, `mF`'s release, the code's
mark of `T`, the runtime's re-read finding `T` shared (object.cpp:569)
and `lean_mark_mt` of the result, `T`, already shared, then the store;
the call holding what it held, `P` reached and its edge to `T` kept,
`T` shared at the end and forced to itself. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms u ∧
      (∃ o, u.g.V.heap 0x40 = some o ∧ isUnshared o.1.rc = false ∧
        o.2 = .sealed .thunk 24 [0x40, 0]) ∧
      u.mine = ms.mine ∧ Discipline Q held u ∧
      CallAccessible held u 0x200 ∧ u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, u₀, v, u, hrun, -, -, -, -, hvt, rfl, hm, -, hd, -, -, -, hz, he, -⟩ :=
    ThunkForce.ownRunFieldShared (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks (GState.callIdle_nil rfl)
      (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁ (mapp E) mV₂_T
      (by decide) (mDom E) (fun h => absurd h (by decide))
  refine ⟨c, p, _, hrun, ⟨(mHdr₂, .sealed .thunk 24 [0x40, 0]), ?_, by decide, rfl⟩, hm, hd, hz, he⟩
  simp [RunState.thunkStore, AllocView.setThunk, LeanHeap.set]

/-- **`lean_thunk_get` and `lean_thunk_get_own` of the same thunk**
(`ThunkGetAny.ownRunFieldShared`, `ThunkGetOwn.ownRunFieldSharedInc`):
the forcing's run ends with `T` forced to itself at `-2`; for
`lean_thunk_get_own`, the run continues from that state through the
result's `lean_inc` (`T`, shared: an atomic increment, `-2` to `-3`) to
one ending holding the returned reference. -/
example (E : RuntimeEnv A) :
    (∃ (c p : Nat → Nat) (u : RunState), GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms u ∧
      u.g.V.heap 0x40 = some (mHdr₂, .sealed .thunk 24 [0x40, 0]) ∧ u.g.OwnsEdge 0x200 0x40) ∧
    ∃ (c₀ p₀ c p : Nat → Nat) (u w : RunState),
      GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c₀ p₀ ms u ∧
      u.g.V.heap 0x40 = some (mHdr₂, .sealed .thunk 24 [0x40, 0]) ∧
      (∃ c' p' : Nat → Nat, GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c' p' u w) ∧
      GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms w ∧
      w.g.V.heap 0x40 = some ({ mHdr₂ with rc := -3 }, .sealed .thunk 24 [0x40, 0]) ∧
      (∀ q, w.mine q = ms.mine q + resultRefs 0x40 q) ∧ w.g.OwnsEdge 0x200 0x40 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, p, -, v, u, hrun, -, -, -, -, -, hu, -, -, -, -, -, -, -, he, -⟩ :=
      ThunkGetAny.ownRunFieldShared (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks
        (GState.callIdle_nil rfl) (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁
        (mapp E) mV₂_T (by decide) (mDom E) (fun h => absurd h (by decide))
    exact ⟨c, p, u, hrun, by rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _, he⟩
  · obtain ⟨c₀, p₀, c, p, u, w, hru, hut, huw, hrun, hinc, hm, -, -, -, -, -, -, he⟩ :=
      ThunkGetOwn.ownRunFieldSharedInc (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks
        (GState.callIdle_nil rfl) (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁
        (mapp E) mV₂_T (by decide) (mDom E) (fun h => absurd h (by decide))
    have hw : w.g.V.heap 0x40 = some ({ mHdr₂ with rc := -3 }, .sealed .thunk 24 [0x40, 0]) := by
      simp only [Inc, show ¬ IsScalar 0x40 by decide, ↓reduceIte] at hinc
      obtain ⟨o, ho, hV, -⟩ := hinc
      rw [hut] at ho; cases ho
      rw [hV]
      simp only [LeanHeap.setRc_apply, ↓reduceIte, hut, Option.map_some]
      rfl
    exact ⟨c₀, p₀, c, p, u, w, hru, hut, huw, hrun, hw, hm, he⟩

/-- **The same forcing with the result's continuation its `MarkSet`'s
disjointness from `Q`** (`ThunkForce.ownRunFieldSharedDisjoint`: the
rest of `ResultPrivate` derived; here `T`, shared, marks nothing), and
the protected path to `P` again a premise at the run's end
(`GRun.fieldReach`), so a further field lift from `P` can follow. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms u ∧
      OwnedReach u.g.V.heap u.g.L Q (fun a => Q a ∧ 0 < u.mine a + held a) 0x200 ∧
      u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, -, -, u, hrun, -, -, -, -, -, -, hm, -, -, -, -, -, -, he, -⟩ :=
    ThunkForce.ownRunFieldSharedDisjoint (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks
      (GState.callIdle_nil rfl) (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁
      (mapp E) mV₂_T (by decide)
      (mDomP E fun _ hu _ _ _ M hM x hx => by
        obtain ⟨o, ho, hu'⟩ := markReach_root (hM.sound x hx)
        rw [hu, mV₂_T] at ho; cases ho; exact absurd hu' (by decide))
      (fun h => absurd h (by decide))
  exact ⟨c, p, u, hrun, GRun.fieldReach hrun mdisc (fun q => by rw [hm]; exact Nat.le_refl _)
    (.root ⟨rfl, by decide⟩), he⟩

/-! ## Two returns: one leaves the thunk unshared, one shares it

The design this replaces (`ForceDomField`, never merged) asked the
thunk unshared in the application's continuation, so at every return
the closure's contract admits. A code whose contract admits a return
leaving `T` unchanged and one marking it (`tSpec`) defeats that: the
unchanged return is the runtime's unshared path, but the guard fails at
the marking return (`old_guard_excludes`), and the marking return's
lift asks `T` shared. With the guard at the selected outcome (`hu'`),
the unchanged return lifts through `ThunkForce.ownRunField` and the
marking one through `ThunkForce.ownRunFieldShared`. -/

section TwoReturns

/-- A code of two arguments that, from the entry after `mF`'s release,
returns its first, `T`, either untouched, with no step, or after its
`lean_mark_mt`. -/
def tSpec : CodeSpec where
  Pre xs V rd := xs = [0x40, box 0] ∧ V = mVr ∧ rd = mrd₁
  Exec _ _ _ io out := (io = ⟨[], none⟩ ∧ out = .ok (0x40, mVr, mrd₁)) ∨
    (io = mObs ∧ out = .ok (0x40, mV₂, mrd₂))
  bound _ _ := 0

def tSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some tSpec else none

theorem tLegal {E : RuntimeEnv A} : tSpec.Legal E [0x40, box 0] mVr mrd₁ := by
  rintro io out (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨⟨⟨by decide, rfl, _, .nil _, rfl, rfl, mRefs, rfl, rfl⟩, trivial, fun e he => by cases he⟩,
      Nat.le_refl 0⟩
  · exact mLegal (E := E) _ _ ⟨rfl, rfl⟩

theorem tLegalI {E : RuntimeEnv A} :
    ∀ fn spec, tSpecs fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd := by
  intro fn spec hS xs V rd hpre
  simp only [tSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) tLegal
  · cases hS

/-- The application's domain, at any continuation met at both returns'
views. -/
theorem tDom (E : RuntimeEnv A) (rdc : ByteReader) {Pc : Nat → RunState → Prop}
    (ha : ∀ u : RunState, u.g.V = mVr → Pc 0x40 u) (hb : ∀ u : RunState, u.g.V = mV₂ → Pc 0x40 u) :
    ApplyDom A [] Q Q held tSpecs E Pc 2 (ms.thunkClaim 0x40 mHdr 24 0x80 rdc) 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (ms.thunkClaim 0x40 mHdr 24 0x80 rdc).g.V.heap 0x80 = some mF from
    (by decide : mV₁.heap 0x80 = some mF)] at ho
  cases ho
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, mF.extent) ∈ mV₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [tSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro _ _ _ hidle hV _ _ _ hpre
  refine ⟨tLegalI (E := E) 0x1000 tSpec rfl _ _ _ hpre, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hpre
  rcases hx with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> cases he
  · exact ⟨hidle, ha _ hV⟩
  · refine ⟨hidle, .inr fun M hM x hx => ?_, fun τ hS hτV _ _ _ _ => ⟨hS.2.1, hb _ hτV⟩⟩
    rw [hV] at hM
    have hx' := (hM.mem_iff mMarkSet x).mp hx
    rw [List.mem_singleton] at hx'; subst hx'
    unfold Q; decide

theorem tapp_unchanged (E : RuntimeEnv A) :
    Apply1 tSpecs E 0x80 (box 0) (ms.g.V.setThunk 0x40 mHdr 24 0 0) mrd₁ (.ok (0x40, mVr, mrd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 2, [0x40], by decide, ?_⟩
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨tSpec, rfl, mVr, mrd₁, mrel, ⟨rfl, rfl, rfl⟩, _, .inl ⟨rfl, rfl⟩⟩

theorem tapp_mark (E : RuntimeEnv A) :
    Apply1 tSpecs E 0x80 (box 0) (ms.g.V.setThunk 0x40 mHdr 24 0 0) mrd₁ (.ok (0x40, mV₂, mrd₂)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 2, [0x40], by decide, ?_⟩
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨tSpec, rfl, mVr, mrd₁, mrel, ⟨rfl, rfl, rfl⟩, _, .inr ⟨rfl, rfl⟩⟩

theorem tapp_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 tSpecs E 0x80 (box 0) (ms.g.V.setThunk 0x40 mHdr 24 0 0) rdc (.ok (r, W, rdw))) :
    r = 0x40 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (ms.g.V.setThunk 0x40 mHdr 24 0 0).heap 0x80 = some mF by decide] at ho
  cases ho
  simp only [show applyCase ([0x40] : List Nat).length 2 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, io, hex⟩ := h
  simp only [tSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  rcases hex with ⟨-, he⟩ | ⟨-, he⟩ <;>
    simp only [Outcome.ok.injEq, Prod.mk.injEq] at he <;> exact he.1

/-- The forcing's domain (`ForceDom`) of the two-return code. -/
theorem tForceDom (E : RuntimeEnv A) : ForceDom A [] Q held tSpecs E ms 0x40 := by
  intro hdr size c ht
  rw [show ms.g.V.heap 0x40 = some mT from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h hsc => ?_⟩⟩
  rotate_left
  · rw [tapp_result h] at hsc; exact absurd hsc (by decide)
  exact tDom E rdc (fun _ _ => trivial) (fun _ _ => trivial)

/-- The two returns' views differ (at `T`'s count). -/
theorem mVr_ne_mV₂ : mVr ≠ mV₂ := fun e => by
  have h : mVr.heap 0x40 = mV₂.heap 0x40 := congrArg (fun V : AllocView => V.heap 0x40) e
  rw [mVr_T, mV₂_T] at h
  exact absurd h (by decide)

/-- The unchanged return's outcome: `T` forced to itself, still at
count 2. -/
def tV' : AllocView := mVr.setThunk 0x40 mHdr 24 0x40 0

def trd' : ByteReader := writeBytes mrd₁ 0x48 (leBytes 8 0x40)

theorem tforce (E : RuntimeEnv A) : ThunkForce tSpecs E 0x40 ms.g.V ms.g.rd (.ok (0x40, tV', trd')) :=
  ⟨mHdr, 24, 0x80, rfl, by decide, mrd₁, mw₁, mz₁, mVr, mrd₁, mHdr, tapp_unchanged E, mVr_T, rfl,
    fun x hx => writeBytes_writesOnly mrd₁ 0x48 (leBytes 8 0x40) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

/-- **The unchanged return lifts through `ThunkForce.ownRunField`**: the
merged `ForceDom` met, `T` unshared at that outcome. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms u ∧ u.g.V = tV' ∧
      u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, u, hrun, hV, -, -, -, -, -, -, -, -, he⟩ :=
    ThunkForce.ownRunField_direct ms (tforce E) (tForceDom E)
      (fun o ho => by
        rw [show tV'.heap 0x40 = some (mHdr, .sealed .thunk 24 [0x40, 0]) by decide] at ho
        cases ho; decide)
      mdisc mlaid mtoks (GState.callIdle_nil rfl) rfl (by decide) medge tQ
  exact ⟨c, p, u, hrun, hV, he⟩

/-- **The marking return lifts through `ThunkForce.ownRunFieldShared`**:
the continuation the result's privacy at that return alone (the
unchanged return's view is not `mV₂`). -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ms u ∧
      (∃ o, u.g.V.heap 0x40 = some o ∧ isUnshared o.1.rc = false) ∧ u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, -, -, u, hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, he, hres⟩ :=
    ThunkForce.ownRunFieldShared (Ψ := []) (A := A) (E := E) ms mdisc mlaid mtoks
      (GState.callIdle_nil rfl) (.root ⟨rfl, by decide⟩) medge tQ rfl (by decide) (by decide) mw₁ mz₁
      (tapp_mark E) mV₂_T (by decide)
      (tDom E mrd₁ (Pc := fun w u => w = 0x40 → u.g.V = mV₂ → u.g.rd = mrd₂ → ResultPrivate Q held w u)
        (fun _ hu _ h2 _ => absurd (hu.symm.trans h2) mVr_ne_mV₂)
        (fun _ hu _ _ _ => .inr (.inl ⟨_, by rw [hu]; exact mV₂_T, by decide⟩)))
      (fun h => absurd h (by decide))
  exact ⟨c, p, u, hrun, hres (by decide), he⟩

/-- **The guard in the continuation excludes the code**: the application's
domain with `T` asked unshared at every return (the replaced
`ForceDomField`'s) fails, the marking return's run (`ApplyAux.nestRun`
from the claim) ending with `T` at `-2`; so under it the unchanged
return had no lift. -/
theorem old_guard_excludes (E : RuntimeEnv A) :
    ¬ ApplyDom A [] Q Q held tSpecs E (fun _ u => ∀ o, u.g.V.heap 0x40 = some o → isUnshared o.1.rc = true)
      2 (ms.thunkClaim 0x40 mHdr 24 0x80 mrd₁) 0x80 [box 0] := by
  intro hAD
  have hs1 : OwnStep A [] Q held _ _ ms (ms.thunkClaim 0x40 mHdr 24 0x80 mrd₁) :=
    OwnStepM.thunkClaimField (Ψ := []) (A := A) (Q' := Q) (Qm := Q) ms mdisc mlaid tQ (by decide)
      (.root (.inl (show 0 < ms.mine 0x200 + held 0x200 by decide))) medge rfl (by decide) (by decide)
      mw₁ mz₁ (GState.callIdle_nil rfl)
  obtain ⟨-, hd₁, -⟩ := OwnStep.discipline hs1 mdisc
  have hargs : ∀ q, argRefs (0x80 :: [box 0]) q ≤ (ms.thunkClaim 0x40 mHdr 24 0x80 mrd₁).mine q :=
    fun q => by
      rw [show (0x80 :: [box 0]) = [0x80] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [RunState.thunkClaim, resultRefs, box_isScalar]
  obtain ⟨-, -, u, -, huV, -, -, -, -, hP⟩ :=
    ApplyAux.nestRun (Ψ := []) (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2 _ (tapp_mark E).2
      hAD hd₁ (hs1.laid mdisc mlaid) (hs1.tokens mlaid mtoks) (GState.callIdle_nil rfl) hargs
  have := hP _ (by rw [huV]; exact mV₂_T)
  exact absurd this (by decide)

end TwoReturns

/-! ## Made shared by its closure, a distinct unshared result

The closure `dF` captures `T` and `K` (`0x100`, count 1); its code
marks `T`, drops its reference to it (an atomic decrement, `T` shared),
and returns `K`, still unshared. The runtime's re-read finds `T` shared
and runs `lean_mark_mt(K)`: the result's marking marks `K`
(`ThunkForce.ownRunFieldSharedDisjoint`, the continuation `K`'s
`MarkSet`, `[K]`, none of `Q`), keeping `T`'s header. -/

section Distinct

/-- `T` at count 2: `P`'s field and `dF`'s capture. -/
def dT : Obj := (mHdr, .sealed .thunk 24 [0, 0x80])

/-- The closure, exclusive, capturing `T` and `K`, of a code of three
arguments. -/
def dF : Obj := (OwnForce.fHdr, .closure 0x1000 3 [0x40, 0x100])

def dl : List (Nat × Obj) := [(0x40, dT), (0x80, dF), (0x100, OwnForce.hK), (0x200, P)]

def dV : AllocView := ⟨.ofList dl, [], [(0x40, 24), (0x80, 40), (0x100, 8), (0x200, 16)]⟩

def drd : ByteReader := readerOf dl

def ds : RunState := ⟨⟨dV, drd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem dwf : dV.WF A drd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ dV.blocks, ((LeanHeap.ofList dl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ dl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList dl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [dV] at hq

theorem d_not_reach_P {roots : Nat → Prop} (hr : ¬ roots 0x200) :
    ¬ OwnedReach dV.heap [] (fun _ => True) roots 0x200 := by
  have key : ∀ p ∈ dl, p.2.2.refs.count 0x200 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem ddisc : Discipline Q held ds where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv dV held [] [] from
    ⟨globalCount_of_check (l := dl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + held q ≤ held q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList dl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [show ds.g.V.heap 0x200 = some P from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨d_not_reach_P ?_, d_not_reach_P ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show ds.g.V.heap 0x200 = some P from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [ds])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [ds]) fun _ _ => by simp [ds]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem dtoks : ds.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ds, dV] at hb

theorem dedge : ds.g.OwnsEdge 0x200 0x40 := ⟨P, rfl, by decide⟩

/-! ### The heaps of the code's run -/

/-- `T` claimed (a leaf) at the count `rc`. -/
def dTo (rc : Int) : Obj := (⟨rc, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0])

def dHl (rc : Int) : List (Nat × Obj) := [(0x40, dTo rc), (0x100, OwnForce.hK), (0x200, P)]

def dH (rc : Int) : LeanHeap := .ofList (dHl rc)

theorem dH_some {rc : Int} {c : Nat} {o : Obj} (h : dH rc c = some o) :
    (c = 0x40 ∧ o = dTo rc) ∨ (c = 0x100 ∧ o = OwnForce.hK) ∨ (c = 0x200 ∧ o = P) := by
  have := mem_of_lookup h
  simp only [dHl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact this

theorem dH_setRc40 (a b : Int) : (dH a).setRc 0x40 b = dH b := by
  funext y
  unfold LeanHeap.setRc
  split
  · next h => subst h; rfl
  · next h =>
    have b2 : (y == 0x40) = false := beq_false_of_ne h
    simp [dH, dHl, LeanHeap.ofList, List.lookup, b2]

theorem markRc_single {H : LeanHeap} {x : Nat} {o : Obj} (ho : H x = some o) (f : Int → Int) :
    H.markRc [x] f = H.setRc x (f o.1.rc) := by
  funext y
  unfold LeanHeap.markRc LeanHeap.setRc
  by_cases h : y = x
  · subst h; simp [ho]
  · simp [h]

def drd₁ : ByteReader := writeBytes drd 0x50 (leBytes 8 0)

def dV₁ : AllocView := dV.setThunk 0x40 mHdr 24 0 0

/-- After the release: `dF` freed, its captures' references the callee's. -/
def dVr : AllocView := dV₁.freeObj 0x80

theorem dVr_heap : dVr.heap = dH 2 := by
  funext c
  by_cases h1 : c = 0x80
  · subst h1; decide
  by_cases h2 : c = 0x40
  · subst h2; decide
  have b1 : (c == 0x80) = false := beq_false_of_ne h1
  have b2 : (c == 0x40) = false := beq_false_of_ne h2
  simp [dVr, dV₁, dV, dl, dH, dHl, AllocView.freeObj, AllocView.setThunk, LeanHeap.erase, LeanHeap.set,
    LeanHeap.ofList, List.lookup, b1, b2, h1, h2]

theorem dVr_T : dVr.heap 0x40 = some mT₁ := by rw [dVr_heap]; rfl

/-- After the code's `lean_mark_mt(T)`: `T` at `-2`. -/
def dV₂ : AllocView := { dVr with heap := dVr.heap.markRc [0x40] markMtRc }

def drd₂ : ByteReader := writeBytes drd₁ 0x40 (rcBytes (markMtRc mT₁.1.rc))

theorem dV₂_heap : dV₂.heap = dH (-2) := by
  show dVr.heap.markRc [0x40] markMtRc = _
  rw [markRc_single dVr_T, dVr_heap, dH_setRc40, show markMtRc mT₁.1.rc = -2 by decide]

/-- After the code's drop of `T`: `T` at `-1`. -/
def dV₃ : AllocView := { dV₂ with heap := dV₂.heap.setRc 0x40 (-1) }

def drd₃ : ByteReader := writeBytes drd₂ 0x40 (rcBytes (-1))

theorem dV₃_heap : dV₃.heap = dH (-1) := by
  show dV₂.heap.setRc 0x40 (-1) = _
  rw [dV₂_heap, dH_setRc40]

/-! ### The code -/

def dxs : List Nat := [0x40, 0x100, box 0]

/-- After the drop: the call holds `K` alone. -/
def dt : CallState := ⟨dV₃, drd₃, fun q => argRefs dxs q - if q = 0x40 then 1 else 0, [], []⟩

def dEvents : List CallEvent := [.mark 0x40 [] dV₂ drd₂, .own dt]

def dObs : ICallObs := ⟨dEvents, none⟩

/-- A code of three arguments: `lean_mark_mt` of its first, `T`, the drop
of it, and `K`, its second, returned. -/
def dSpec : CodeSpec where
  Pre xs V rd := xs = dxs ∧ V = dVr ∧ rd = drd₁
  Exec _ _ _ io out := io = dObs ∧ out = .ok (0x100, dV₃, drd₃)
  bound _ _ := 0

def dSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some dSpec else none

theorem dMarkSet : MarkSet isUnshared dVr.heap 0x40 [0x40] := markSet_leaf dVr_T (by decide) rfl

theorem dWrites : MarkWrites [0x40] markMtRc dVr drd₁ dV₂ drd₂ := markWrites_leaf (rd := drd₁) dVr_T

theorem dPre : MarkMtPre 0x40 dVr := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [dVr_T]; rfl), fun M hM c hc o ho sz fs => ?_⟩
  have hc' := (hM.mem_iff dMarkSet c).mp hc
  rw [List.mem_singleton] at hc'; subst hc'
  rw [dVr_T] at ho; cases ho; simp [mT₁]

theorem dRet : MarkRet dVr.heap drd₁ 0x40 [] dV₂.heap drd₂ := by
  refine ⟨_, .step (.mark (x := 0x40) (rest := []) (o := mT₁) rfl (by decide) dVr_T (by decide)) (.refl _),
    rfl, rfl, fun c hc => ?_, fun c hc o ho => ?_, fun c hc o ho y h1 h2 => ?_⟩
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc; rfl
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    rw [dVr_T] at ho; cases ho
    exact writeBytes_bytesAt _ _ _
  · change c ∈ [0x40] at hc
    rw [List.mem_singleton] at hc; subst hc
    exact writeBytes_writesOnly _ 0x40 _ y (.inr (by simpa [rcBytes] using h1))

theorem dTaskFree : TaskFree dV₂.heap 0x40 := fun _ _ o ho _ => by
  rw [dV₂_heap] at ho
  rcases dH_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem ddec : DecRef 0x40 dV₂ drd₂ (.ok (dV₃, drd₃)) :=
  ⟨dTo (-2), by rw [dV₂_heap]; rfl, by
    rw [show decRef (dTo (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨dTo (-2), by rw [dV₂_heap]; rfl, rfl, fun x hx =>
      writeBytes_writesOnly drd₂ 0x40 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem dt_held : dt.held = resultRefs 0x100 := funext fun q => by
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

theorem dRun {E : RuntimeEnv A} : IRun E (fun _ => False) (CallState.entry dxs dVr drd₁) dEvents dt :=
  .mark (.inr (show 0 < argRefs dxs 0x40 by decide)) (by decide) dPre
    (fun h => by
      rcases h with h | ⟨o, ho, hu⟩
      · exact absurd h (by decide)
      · rw [show (CallState.entry dxs dVr drd₁).view.heap 0x40 = some mT₁ from dVr_T] at ho
        cases ho; exact absurd hu (by decide))
    dRet
    (.own (.drop (show 0 < argRefs dxs 0x40 by decide) dTaskFree ddec) (.nil _))

theorem dLegal {E : RuntimeEnv A} : dSpec.Legal E dxs dVr drd₁ := by
  rintro io out ⟨rfl, rfl⟩
  exact ⟨⟨⟨by decide, rfl, dt, dRun, rfl, rfl, dt_held, rfl, rfl⟩,
    ⟨⟨[0x40], dMarkSet, dWrites⟩, trivial⟩, fun e he => by cases he⟩, Nat.le_refl 0⟩

theorem dLegalI {E : RuntimeEnv A} :
    ∀ fn spec, dSpecs fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd := by
  intro fn spec hS xs V rd hpre
  simp only [dSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) dLegal
  · cases hS

/-! ### The forcing -/

theorem dw₁ : WritesOnly drd drd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly drd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem dz₁ : WordAt drd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem drel : ReleaseClosure 0x80 dV₁ drd₁ dVr drd₁ :=
  ⟨OwnForce.fHdr, 0x1000, 3, [0x40, 0x100], by decide, by
    rw [iteT (show OwnForce.fHdr.rc = 1 from rfl)]
    exact ⟨dF, 40, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem dapp (E : RuntimeEnv A) :
    Apply1 dSpecs E 0x80 (box 0) (ds.g.V.setThunk 0x40 mHdr 24 0 0) drd₁ (.ok (0x100, dV₃, drd₃)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨OwnForce.fHdr, 0x1000, 3, [0x40, 0x100], by decide, ?_⟩
  simp only [show applyCase ([0x40, 0x100] : List Nat).length 3 [box 0].length = .exact by decide]
  exact ⟨dSpec, rfl, dVr, drd₁, drel, ⟨rfl, rfl, rfl⟩, _, rfl, rfl⟩

/-- **The application's domain** at any continuation met at the code's
end view (`dV₃`), through `IRun.iLifts`: the mark of `T` reserving
nothing of `Q` (`T` a leaf), and at **every** end `τ` of its segment the
drop's conditions (`LiftAt`: the call's reads from the discipline at
`τ`, the drop's storage and count ranges at the event's view). -/
theorem dDomP (E : RuntimeEnv A) {Pc : Nat → RunState → Prop}
    (hb : ∀ u : RunState, u.g.V = dV₃ → Pc 0x100 u) :
    ApplyDom A [] Q Q held dSpecs E Pc 2 (ds.thunkClaim 0x40 mHdr 24 0x80 drd₁) 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (ds.thunkClaim 0x40 mHdr 24 0x80 drd₁).g.V.heap 0x80 = some dF from
    (by decide : dV₁.heap 0x80 = some dF)] at ho
  cases ho
  simp only [show applyCase ([0x40, 0x100] : List Nat).length 3 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, dF.extent) ∈ dV₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [dSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  intro hd hl ht hidle hV hrd hm hmt hpre
  refine ⟨dLegalI (E := E) 0x1000 dSpec rfl _ _ _ hpre, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hpre
  obtain ⟨rfl, he⟩ := hx
  cases he
  have hA : (s₁.callee (argRefs ([0x40, 0x100] ++ [box 0]))).At (CallState.entry dxs dVr drd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (dRun (E := E)).iLifts (Ψ := [(Q, held)]) (fun _ h => h) hA hd hl ht (fun _ => hidle)
    (fun _ _ h => by cases h) (fun _ _ h => nomatch h) ⟨.inr fun M hM x hx => ?_, ?_⟩
  · rw [hV] at hM
    have hx' := (hM.mem_iff dMarkSet x).mp hx
    rw [List.mem_singleton] at hx'; subst hx'
    unfold Q; decide
  intro τ hS hVτ _ hdτ _ _ hAτ
  have hτi : τ.g.CallIdle := hS.2.1
  refine ⟨fun _ _ _ => ⟨hdτ.callReads_of_at hAτ (fun _ h => h.elim), fun c _ o ho _ => ?_,
      fun _ h => h.elim, fun c hr hq o ho => ?_, fun c o ho => ?_⟩, fun _ _ _ _ _ => ⟨hτi, hb _ rfl⟩⟩
  · change dV₂.heap c = some o at ho
    rw [dV₂_heap] at ho
    rcases dH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
  · -- the call reads no protected object: nothing refers to `P`, which it does not hold
    exfalso
    have hq' : c = 0x200 := hq
    subst hq'
    cases hr with
    | root h =>
      rcases h with h | h
      · exact absurd h (by decide)
      · exact h
    | edge _ ha hb =>
      change dV₂.heap _ = some _ at ha
      rw [dV₂_heap] at ha
      rcases dH_some ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hb (by decide)
  · change dV₂.heap c = some o at ho
    rw [dV₂_heap] at ho
    rcases dH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)

/-- **The forcing of `T`, made shared by its closure's code, to the
distinct unshared result `K`** (`ThunkForce.ownRunFieldSharedDisjoint`),
its phases checked in order: the claim's step from `ds`, the
application's run to `u₀`, where `K` is unshared (so the marking phase
is not the other threads' steps alone: the result's `lean_mark_mt`
runs), the marking from `u₀` to `v`, and the store's step from `v` to
`u`, at which `K` is shared, `T`'s header the application left (count
`-1`) kept and its value `K`, `P` reached and its edge kept. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u₀ v u : RunState),
    GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c p ds u ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A [] Q held c₁ p₁ ds (ds.thunkClaim 0x40 mHdr 24 0x80 drd₁) ∧
        GRun (OwnStep A [] Q held) (OtherStep A [] Q held) c₂ p₂ (ds.thunkClaim 0x40 mHdr 24 0x80 drd₁) u₀ ∧
        OwnStep A [] Q held c₃ p₃ v u) ∧
      u₀.g.V = dV₃ ∧ u₀.g.V.heap 0x100 = some OwnForce.hK ∧ isUnshared OwnForce.hK.1.rc = true ∧
      ThunkForceShared.MarkPhase A [] Q held 0x100 u₀ v ∧
      ¬ ((∃ c p, GRun (fun _ _ _ _ => False) (OtherStep A [] Q held) c p u₀ v) ∧
        (IsScalar 0x100 ∨ ∃ o, u₀.g.V.heap 0x100 = some o ∧ isUnshared o.1.rc = false)) ∧
      v.g.V.heap 0x40 = some ((dTo (-1)).1, .sealed .thunk 24 [0, 0]) ∧
      u = v.thunkStore 0x40 (dTo (-1)).1 24 0x100 (writeBytes v.g.rd (0x40 + 8) (leBytes 8 0x100)) ∧
      (∃ o, u.g.V.heap 0x100 = some o ∧ isUnshared o.1.rc = false) ∧
      u.g.V.heap 0x40 = some ((dTo (-1)).1, .sealed .thunk 24 [0x100, 0]) ∧
      u.g.OwnsEdge 0x200 0x40 := by
  obtain ⟨c, p, u₀, v, u, hrun, huV, -, hph, hlk, hvt, hu, -, -, -, -, -, -, -, he, hres⟩ :=
    ThunkForce.ownRunFieldSharedDisjoint (Ψ := []) (A := A) (E := E) (hdr₂ := (dTo (-1)).1) ds ddisc
      dwf.laid.laidOff dtoks (GState.callIdle_nil rfl) (.root ⟨rfl, by decide⟩) dedge tQ rfl (by decide)
      (by decide) dw₁ dz₁ (dapp E) (by rw [dV₃_heap]; rfl) (by decide)
      (dDomP E fun u hu _ _ _ M hM x hx => by
        have hK : u.g.V.heap 0x100 = some OwnForce.hK := by rw [hu, dV₃_heap]; rfl
        have hx' := (hM.mem_iff (markSet_leaf hK (by decide) rfl) x).mp hx
        rw [List.mem_singleton] at hx'; subst hx'
        unfold Q; decide)
      (fun h => absurd h (by decide))
  have hK₀ : u₀.g.V.heap 0x100 = some OwnForce.hK := by rw [huV, dV₃_heap]; rfl
  refine ⟨c, p, u₀, v, u, hrun, hlk, huV, hK₀, by decide, hph, ?_, hvt, hu, hres (by decide), ?_, he⟩
  · rintro ⟨-, hs | ⟨o, ho, hsh⟩⟩
    · exact absurd hs (by decide)
    · rw [hK₀] at ho; cases ho; exact absurd hsh (by decide)
  · rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _

end Distinct

end LeanObjectModelTests.OwnForceField
