/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules

/-!
# Forcing a thunk as one caller run, on a small heap

Non-vacuity of `OwnForce.lean`, every premise discharged on a concrete
heap and bytes:
- the forcing of an unforced single-threaded thunk `T` (`0x40`, count 1,
  the caller's frame's reference), lent by the caller (protected, `Q`),
  whose closure `F` (`0x80`, exclusive, the thunk's edge) is of an
  identity-like code: applied to `lean_box(0)` it returns it, while
  another thread releases one of its two references to the unrelated
  multi-threaded `M` (`0x100`, `-2` to `-1`, an `OtherStep` inside the
  code's run, `OtherStep.releaseLive`). `ThunkForce.ownRun`: the claim
  (an own in-place update), `F` freed by `lean_apply_1`'s release, the
  code's run, the store (an own in-place update), ending with `T`
  forced to `box 0`, `F` gone and `M` at `-1`; `ThunkGetOwn.ownRun` on
  the same (the scalar result's `lean_inc`, no step);
- `lean_thunk_get_own` of a forced thunk whose value is a heap object
  (`ThunkGetOwn.ownRun`): no step for the read, then the value's
  `lean_inc_ref`, an own step, its domain derived through the thunk's
  edge, the value's count from 1 to 2 and the call holding its
  reference.
-/

namespace LeanObjectModelTests.OwnForce

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## An unforced thunk -/

def tHdr : ObjHdr := ⟨1, 24, 0, Layout.tagThunk⟩
def T : Obj := (tHdr, .sealed .thunk 24 [0, 0x80])

def fHdr : ObjHdr := ⟨1, 0, 0, Layout.tagClosure⟩
def F : Obj := (fHdr, .closure 0x1000 1 [])

def M : Obj := (⟨-2, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x40, T), (0x80, F), (0x100, M)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 24), (0x100, 8)]⟩

def rd : ByteReader := readerOf l

/-- The thread's references: the caller's frame's to `T`; another
thread's two to `M`. -/
def held : Nat → Nat := heldOf [(0x40, 1), (0x100, 2)]

def caller : Nat → Nat := heldOf [(0x40, 1)]

def Q : Nat → Prop := fun q => q = 0x40

def s : RunState := ⟨⟨V, rd, held, [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False⟩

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

theorem caller_le (q : Nat) : caller q ≤ held q := by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  have h1 : (q == 0x40) = false := beq_false_of_ne e1
  have h2 : (q == 0x100) = false := beq_false_of_ne e2
  simp [caller, held, heldOf, List.lookup, h1, h2]

/-- Nothing refers to `T`: no owning edge reaches it. -/
theorem not_reach_T {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach V.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ l, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem disc : Discipline Q caller s where
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  committed := RunState.committed_of_nil rfl fun q hq _ => by
    subst hq; show 0 + caller 0x40 + 0 ≤ held 0x40; decide
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [show s.g.V.heap 0x40 = some T from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_T ?_, not_reach_T ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show s.g.V.heap 0x40 = some T from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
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
  pendingEdge _ _ h := absurd h (by simp [s])
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)

theorem laid : s.Laid A caller := wf.laid.laidOff

theorem toks : s.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [s, V] at hb

/-- An identity-like code of one argument, a scalar, which it returns,
during which another thread releases a reference to `M`. -/
def mSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ IsScalar r ∧
        DecRefLive 0x100 V rd (.ok (V', rd'))
    | .abort => False

def mSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some mSpec else none

/-! ### The forcing's states -/

/-- The bytes after the claim: `m_closure` (offset 16) null. -/
def rd₁ : ByteReader := writeBytes rd 0x50 (leBytes 8 0)

/-- The thunk claimed, both slots null. -/
def V₁ : AllocView := V.setThunk 0x40 tHdr 24 0 0

/-- After the release: `F` freed. -/
def Vr : AllocView := V₁.freeObj 0x80

/-- After the code: another thread's release of `M`. -/
def V₂ : AllocView := { Vr with heap := Vr.heap.setRc 0x100 (-1) }

def rd₂ : ByteReader := writeBytes rd₁ 0x100 (rcBytes (-1))

/-- After the store: `T` forced to `box 0`. -/
def V' : AllocView := V₂.setThunk 0x40 tHdr 24 (box 0) 0

def rd' : ByteReader := writeBytes rd₂ 0x48 (leBytes 8 (box 0))

theorem hw₁ : WritesOnly rd rd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly rd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hz₁ : WordAt rd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem hrel {rdc : ByteReader} : ReleaseClosure 0x80 V₁ rdc Vr rdc :=
  ⟨fHdr, 0x1000, 1, [], by decide, by
    rw [iteT (show fHdr.rc = 1 from rfl)]
    exact ⟨F, 24, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem hdecM : DecRefLive 0x100 Vr rd₁ (.ok (V₂, rd₂)) :=
  ⟨M, -1, by decide, by decide, M, by decide, rfl,
    fun x hx => writeBytes_writesOnly rd₁ 0x100 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem happ (E : RuntimeEnv A) : Apply1 mSpecs E 0x80 (box 0) V₁ rd₁ (.ok (box 0, V₂, rd₂)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], by decide, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨mSpec, rfl, Vr, rd₁, hrel, trivial, ⟨[], none⟩, rfl, rfl, box_isScalar 0, hdecM⟩

theorem hforce (E : RuntimeEnv A) : ThunkForce mSpecs E 0x40 s.g.V s.g.rd (.ok (box 0, V', rd')) :=
  ⟨tHdr, 24, 0x80, rfl, by decide, rd₁, hw₁, hz₁, V₂, rd₂, tHdr, happ E, by decide, rfl,
    fun x hx => writeBytes_writesOnly rd₂ 0x48 (leBytes 8 (box 0)) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

/-- Of the closure's application, the result is its argument, `box 0`. -/
theorem app_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 mSpecs E 0x80 (box 0) (s.g.V.setThunk 0x40 tHdr 24 0 0) rdc (.ok (r, W, rdw))) :
    r = box 0 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (s.g.V.setThunk 0x40 tHdr 24 0 0).heap 0x80 = some F by decide] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, hpost⟩ := h
  simp only [mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨obs, -, hg, -⟩ := hpost
  have hg' : [box 0] = [r] := hg
  simp only [List.cons.injEq, and_true] at hg'
  exact hg'.symm

/-- **The forcing's domain, met**: the thunk single-threaded and
positive; the claim's rule vacuous (nothing of `Q` but the thunk); the
application's domain at the state the claim leaves, its code's run the
other thread's release of `M` (`OtherStep.releaseLive`, at the entry
`ReleaseEntry` names); the result a scalar word. -/
theorem hdom (E : RuntimeEnv A) : ForceDom A Q caller mSpecs E s 0x40 := by
  intro hdr size c ht
  rw [show s.g.V.heap 0x40 = some T from rfl] at ht
  cases ht
  refine ⟨by decide, fun a _ hq hne => absurd hq hne, fun rdc _ _ => ⟨?_, fun r W rdw h _ => ?_⟩⟩
  rotate_left
  · rw [app_result h]; decide
  simp only [ApplyDom]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (s.thunkClaim 0x40 tHdr 24 0x80 rdc).g.V.heap 0x80 = some F from (by decide : V₁.heap 0x80 = some F)] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨fun q hq h0 _ => absurd h0 (by subst hq; decide),
    ⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, F.extent) ∈ V₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' hrc s₁ hRE => ?_⟩
  simp only [mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  -- the release frees `F`
  have hVc : Vc = Vr := by
    obtain ⟨hdr', fn', ar', fixed', ho', hif⟩ := hrc
    rw [show (s.thunkClaim 0x40 tHdr 24 0x80 rdc).g.V.heap 0x80 = some F from (by decide : V₁.heap 0x80 = some F)] at ho'
    cases ho'
    rw [iteT (show fHdr.rc = 1 from rfl)] at hif
    obtain ⟨-, -, -, -, hV', -⟩ := hif
    exact hV'
  subst hVc
  obtain ⟨⟨L', rfl⟩, -⟩ := hRE
  have ha : ∀ q, argRefs ([] ++ [box 0]) q = 0 := fun q => by
    simp only [List.nil_append, argRefs, List.count_singleton]
    split
    · rfl
    · rename_i hs; simp only [beq_iff_eq]; split
      · rename_i e; subst e; exact absurd (box_isScalar 0) hs
      · rfl
  intro hd hl ht hV hrd hm htok _ g W rdw hpost
  obtain ⟨obs, -, hg, -, hdec⟩ := hpost
  have hg' : [] ++ [box 0] = [g] := hg
  simp only [List.nil_append, List.cons.injEq, and_true] at hg'
  subst hg'
  have hstep := OtherStep.releaseLive (A := A) hd hl ht (a := 0x100) (o := M) (rc' := -1)
    (by simp [RunState.callee, RunState.calleeHf, GState.markHeld_nil, RunState.thunkClaim, s,
          held, caller, heldOf, List.lookup, argRefs, single] <;> decide)
    (GState.not_reserved_nil rfl _) (by rw [hV]; decide) (by decide) (by decide)
    (.inr ⟨by decide, GState.not_marked_nil rfl _⟩) (by rw [hV, hrd]; exact hdec)
    (fun h => absurd h (by unfold Q; decide))
  refine ⟨_, _, _, .env hstep (.done _), rfl, rfl, funext fun q => ?_, htok, trivial⟩
  rw [show _ = argRefs ([] ++ [box 0]) q from congrFun hm q, ha]
  simp [resultRefs, box_isScalar]

/-- **The forcing of `T` as one caller run** (`ThunkForce.ownRun`): the
claim, `F`'s release and the code's run with another thread's release
of `M` inside it, the store; `T` forced to `box 0`, `F` freed, `M` at
`-1`, the call holding what it held. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A (fun a => Q a ∧ a ≠ 0x40) caller) (OtherStep A Q caller) c p s u ∧
      u.g.V = V' ∧ u.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [box 0, 0]) ∧
      u.g.V.heap 0x80 = none ∧ u.g.V.heap 0x100 = some (⟨-1, 8, 0, 0⟩, .ctor [] []) ∧
      u.mine = s.mine := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkForce.ownRun s (hforce E) (hdom E) disc laid toks rfl (by decide)
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hV]; decide, by rw [hV]; decide, hm⟩

/-- **`lean_thunk_get_own` of the unforced `T`** (`ThunkGetOwn.ownRun`):
the forcing, then the scalar result's `lean_inc`, no step. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A (fun a => Q a ∧ a ≠ 0x40) caller) (OtherStep A Q caller) c p s u ∧
      u.g.V = V' ∧ ∀ q, u.mine q = s.mine q + resultRefs (box 0) q := by
  have hget : ThunkGetOwn mSpecs E 0x40 s.g.V s.g.rd (.ok (box 0, V', rd')) :=
    ⟨V', rd', ⟨tHdr, 24, 0, 0x80, rfl, by rw [iteT rfl]; exact hforce E⟩,
      by simp [Inc, box_isScalar]⟩
  have hdomO : ThunkGetOwnDom A Q caller mSpecs E s 0x40 := by
    intro hdr size v c ht
    rw [show s.g.V.heap 0x40 = some T from rfl] at ht
    cases ht
    exact ⟨fun _ => ⟨hdom E, fun _ _ _ r _ _ _ hq hne => absurd hq hne⟩, fun h => absurd rfl h⟩
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ := ThunkGetOwn.ownRun s hget hdomO disc laid toks rfl (by decide)
  exact ⟨c, p, u, hrun, hV, hm⟩

/-! ## A forced thunk whose value is a heap object -/

def gT : Obj := (tHdr, .sealed .thunk 24 [0x80, 0])

/-- The value, its one reference the thunk's edge. -/
def gK : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def gl : List (Nat × Obj) := [(0x40, gT), (0x80, gK)]

def gV : AllocView := ⟨.ofList gl, [], [(0x40, 24), (0x80, 8)]⟩

def grd : ByteReader := readerOf gl

def gheld : Nat → Nat := heldOf [(0x40, 1)]

def gs : RunState := ⟨⟨gV, grd, gheld, [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False⟩

theorem gwf : gV.WF A grd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ gV.blocks, ((LeanHeap.ofList gl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ gl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList gl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [gV] at hq

theorem g_not_reach_T {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach gV.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ gl, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem gdisc : Discipline Q caller gs where
  inv := show GlobalInv gV gheld [] [] from
    ⟨globalCount_of_check (l := gl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ gheld q; simp [caller, gheld]
  committed := RunState.committed_of_nil rfl fun q hq _ => by
    subst hq; show 0 + caller 0x40 + 0 ≤ gheld 0x40; decide
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [show gs.g.V.heap 0x40 = some gT from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨g_not_reach_T ?_, g_not_reach_T ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show gs.g.V.heap 0x40 = some gT from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [gs])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge _ _ h := absurd h (by simp [gs])
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)

/-- After the value's increment. -/
def gV' : AllocView := { gV with heap := gV.heap.setRc 0x80 (incRefN 1 1) }

def grd' : ByteReader := writeBytes grd 0x80 (rcBytes (incRefN 1 1))

/-- **`lean_thunk_get_own` of a forced thunk** (`ThunkGetOwn.ownRun`):
no step for the read, then the value's `lean_inc_ref`, an own step whose
domain is derived through the thunk's edge; the value's count 2, the
call holding its reference. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A (fun a => Q a ∧ a ≠ 0x40) caller) (OtherStep A Q caller) c p gs u ∧
      u.g.V = gV' ∧ u.g.V.heap 0x80 = some (⟨2, 8, 0, 0⟩, .ctor [] []) ∧ u.mine 0x80 = 1 := by
  have hget : ThunkGetOwn mSpecs E 0x40 gs.g.V gs.g.rd (.ok (0x80, gV', grd')) :=
    ⟨gV, grd, ⟨tHdr, 24, 0x80, 0, rfl, by
        rw [iteF (show (0x80 : Nat) ≠ 0 by decide)]; exact ⟨tHdr, 24, 0, rfl, by decide, rfl, rfl⟩⟩,
      by
        simp only [Inc, show ¬ IsScalar 0x80 by decide, ↓reduceIte]
        exact ⟨gK, rfl, rfl, fun x hx => writeBytes_writesOnly grd 0x80 _ x (by simpa [rcBytes] using hx),
          writeBytes_bytesAt _ _ _⟩⟩
  have hdomO : ThunkGetOwnDom A Q caller mSpecs E gs 0x40 := by
    intro hdr size v c ht
    rw [show gs.g.V.heap 0x40 = some gT from rfl] at ht
    cases ht
    exact ⟨fun h => absurd h (by decide), fun _ hq => absurd hq (by unfold Q; decide)⟩
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkGetOwn.ownRun gs hget hdomO gdisc gwf.laid.laidOff
      (by refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [gs, gV] at hb) rfl (by decide)
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hm]; simp [gs, resultRefs]; decide⟩

end LeanObjectModelTests.OwnForce
