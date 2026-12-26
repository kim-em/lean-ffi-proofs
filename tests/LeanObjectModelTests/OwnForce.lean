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
  whose closure `F` (`0x80`, exclusive, the thunk's edge) is of the
  identity code: applied to `lean_box(0)` it returns it, with no step,
  its sequential contract met at the entry (`CodeLiftsAt`,
  `liftsReturn`), beside the unrelated multi-threaded `M` (`0x100`,
  another thread's). `ThunkForce.ownRun`: the claim (an own in-place
  update), `F` freed by `lean_apply_1`'s release, the code's run, the
  store (an own in-place update), ending with `T` forced to `box 0` and
  `F` gone; `ThunkGetOwn.ownRun` on the same (the scalar result's
  `lean_inc`, no step). Another thread's step inside the code's run (a
  release of `M`) is a concurrent contract's case, not a sequential
  code's (`OwnApply`'s `rel_not_legal`);
- the forcing of an unforced thunk whose exclusive closure captures a
  heap object `hK` (`0x100`) and whose code returns it, no step: the
  release frees the closure, moving the capture's reference to the
  callee, which returns it, and the store moves it into the thunk
  (`ThunkForce.ownRun`); `ThunkGetOwn.ownRun` then increments it, the
  value at count 2, one reference the thunk's and one the call's; a
  string the caller holds apart is protected beside the thunk (`Q` less
  the thunk nonempty) and read after the forcing through the run's own
  bytes (`GRun.valueAt_owned_run`);
- the forcing of a thunk at an overflowed single-threaded count
  (`LEAN_RC_STUCK_ST`, unshared), the single-threaded path, the count
  kept through the application;
- the guards with a nonempty protected remainder: the claim's `keepQ`
  admits a closure capturing a protected multi-threaded object (a
  closure slot is not a stable one, HKEEP), which the rule over every
  slot rejected, and the result's increment rejects a protected
  single-threaded value;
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
  noCallLoan _ h := by cases h
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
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
  pendingEdge := .of_nil (by simp [s]) fun _ _ => by simp [s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem laid : s.Laid A caller := wf.laid.laidOff

theorem toks : s.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [s, V] at hb

/-- An identity code of one argument, a scalar, which it returns with
no step. -/
def mSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ IsScalar r ∧ V' = V ∧ rd' = rd
    | .abort => False

/-- **A code returning an argument with no step meets its sequential
contract** at every entry (`CodeLiftsAt`): its execution's observed run
is empty, and its return state is the lifted entry. -/
theorem liftsReturnSeq {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {spec : CodeSpec} {xs : List Nat} {Vc : AllocView} {rdc : ByteReader} {P : Nat → RunState → Prop}
    (x : Nat) (hx : x < addrSpace) (hxs : argRefs xs = resultRefs x)
    (hexec : ∀ obs out, spec.Exec xs Vc rdc obs out → obs = ⟨[], none⟩ ∧ out = .ok (x, Vc, rdc))
    (hbound : (⟨[], none⟩ : CallObs).demand (CallState.entry xs Vc rdc) ≤ spec.bound xs Vc.heap)
    (hP : P x κ) : CodeLiftsAt A Q Q hf E κ spec xs Vc rdc P := by
  intro hd _ _ _ hV hrd hm hmt _
  refine ⟨fun obs out h => ?_, fun obs g V₂ rd₂ h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hexec obs out h
    refine ⟨⟨⟨hx, rfl, _, .nil _, rfl, rfl, hxs, rfl, rfl⟩, trivial, fun _ h => nomatch h⟩, ?_⟩
    rw [show (⟨[], none⟩ : ICallObs) = (⟨[], none⟩ : CallObs).toI from rfl, CallObs.toI_demand]
    exact hbound
  · obtain ⟨rfl, he⟩ := hexec obs _ h
    cases he
    refine ⟨⟨[], none⟩, rfl, fun h => absurd rfl h, fun K hK => ?_⟩
    cases hK
    have e : (⟨Vc, rdc, resultRefs x, [], []⟩ : CallState) = CallState.entry xs κ.g.V κ.g.rd := by
      rw [hV, hrd, CallState.entry, hxs]
    rw [e, RunState.lift_entry hm (fun q => by have := hd.held_ge q; omega) hmt]; exact hP

/-- `liftsReturnSeq` as the contract among other threads, for a code no
other thread interferes with. -/
theorem liftsReturn {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {spec : CodeSpec} {xs : List Nat} {Vc : AllocView} {rdc : ByteReader} {P : Nat → RunState → Prop}
    (x : Nat) (hx : x < addrSpace) (hxs : argRefs xs = resultRefs x)
    (hexec : ∀ obs out, spec.Exec xs Vc rdc obs out → obs = ⟨[], none⟩ ∧ out = .ok (x, Vc, rdc))
    (hbound : (⟨[], none⟩ : CallObs).demand (CallState.entry xs Vc rdc) ≤ spec.bound xs Vc.heap)
    (hP : P x κ) (hS : spec.SeqI := by exact fun _ _ _ _ _ => Iff.rfl) :
    ILiftsAt A Ψ Q Q hf E κ spec xs Vc rdc P :=
  (liftsReturnSeq x hx hxs hexec hbound hP).iLiftsAt hS fun _ h => h


def mSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some mSpec else none

/-! ### The forcing's states -/

/-- The bytes after the claim: `m_closure` (offset 16) null. -/
def rd₁ : ByteReader := writeBytes rd 0x50 (leBytes 8 0)

/-- The thunk claimed, both slots null. -/
def V₁ : AllocView := V.setThunk 0x40 tHdr 24 0 0

/-- After the release: `F` freed. -/
def Vr : AllocView := V₁.freeObj 0x80

/-- After the code: no change. -/
def V₂ : AllocView := Vr

def rd₂ : ByteReader := rd₁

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

theorem happ (E : RuntimeEnv A) : Apply1 mSpecs E 0x80 (box 0) V₁ rd₁ (.ok (box 0, V₂, rd₂)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], by decide, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨mSpec, rfl, Vr, rd₁, hrel, trivial, ⟨[], none⟩, rfl, rfl, box_isScalar 0, rfl, rfl⟩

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
positive; the
application's domain at the state the claim leaves, its code's
sequential contract met (`liftsReturn`: no step); the result a scalar
word. -/
theorem hdom (E : RuntimeEnv A) : ForceDom A [] Q caller mSpecs E s 0x40 := by
  intro hdr size c ht
  rw [show s.g.V.heap 0x40 = some T from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h _ => ?_⟩⟩
  rotate_left
  · rw [app_result h]; decide
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (s.thunkClaim 0x40 tHdr 24 0x80 rdc).g.V.heap 0x80 = some F from (by decide : V₁.heap 0x80 = some F)] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, F.extent) ∈ V₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' hrc s₁ hRE => ?_⟩
  simp only [mSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have ha : argRefs ([] ++ [box 0]) = resultRefs (box 0) := funext fun q => by
    simp only [List.nil_append, argRefs, resultRefs, List.count_singleton]
    by_cases hs : IsScalar q
    · simp [hs, box_isScalar]
    · have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      simp [hs, box_isScalar, Ne.symm hb]
  refine liftsReturn (box 0) (by decide) ha (fun obs out h => ?_) (Nat.le_refl 0) trivial
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, _, h1, h2⟩ =>
    have hg' : [] ++ [box 0] = [r] := hg
    simp only [List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-- **The forcing of `T` as one caller run** (`ThunkForce.ownRun`): the
claim, `F`'s release, the code's run (no step), the store; `T` forced
to `box 0`, `F` freed, `M` untouched, the call holding what it held. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p s u ∧
      u.g.V = V' ∧ u.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [box 0, 0]) ∧
      u.g.V.heap 0x80 = none ∧ u.g.V.heap 0x100 = some M ∧
      u.mine = s.mine := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkForce.ownRun s (hforce E) (hdom E) disc laid toks (GState.callIdle_nil rfl) rfl (by decide)
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hV]; decide, by rw [hV]; decide, hm⟩

/-- **`lean_thunk_get_own` of the unforced `T`** (`ThunkGetOwn.ownRun`):
the forcing, then the scalar result's `lean_inc`, no step. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p s u ∧
      u.g.V = V' ∧ ∀ q, u.mine q = s.mine q + resultRefs (box 0) q := by
  have hget : ThunkGetOwn mSpecs E 0x40 s.g.V s.g.rd (.ok (box 0, V', rd')) :=
    ⟨V', rd', ⟨tHdr, 24, 0, 0x80, rfl, by rw [iteT rfl]; exact hforce E⟩,
      by simp [Inc, box_isScalar]⟩
  have hdomO : ThunkGetOwnDom A [] Q caller mSpecs E s 0x40 := by
    intro hdr size v c ht
    rw [show s.g.V.heap 0x40 = some T from rfl] at ht
    cases ht
    exact ⟨fun _ => ⟨hdom E, fun _ _ _ r _ _ _ hq hne => absurd hq hne⟩, fun h => absurd rfl h⟩
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ := ThunkGetOwn.ownRun s hget hdomO disc laid toks (GState.callIdle_nil rfl)
    rfl (by decide)
  exact ⟨c, p, u, hrun, hV, hm⟩

/-! ## A forced thunk whose value is a heap object -/

def gT : Obj := (tHdr, .sealed .thunk 24 [0x80, 0])

/-- The value, its one reference the thunk's edge. -/
def gK : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def gl : List (Nat × Obj) := [(0x40, gT), (0x80, gK)]

def gV : AllocView := ⟨.ofList gl, [], [(0x40, 24), (0x80, 8)]⟩

def grd : ByteReader := readerOf gl

def gheld : Nat → Nat := heldOf [(0x40, 1)]

def gs : RunState := ⟨⟨gV, grd, gheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
  noCallLoan _ h := by cases h
  inv := show GlobalInv gV gheld [] [] from
    ⟨globalCount_of_check (l := gl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ gheld q; simp [caller, gheld]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ gheld q; simp [caller, gheld]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList gl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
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
  pendingEdge := .of_nil (by simp [gs]) fun _ _ => by simp [gs]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- After the value's increment. -/
def gV' : AllocView := { gV with heap := gV.heap.setRc 0x80 (incRefN 1 1) }

def grd' : ByteReader := writeBytes grd 0x80 (rcBytes (incRefN 1 1))

/-- **`lean_thunk_get_own` of a forced thunk** (`ThunkGetOwn.ownRun`):
no step for the read, then the value's `lean_inc_ref`, an own step whose
domain is derived through the thunk's edge; the value's count 2, the
call holding its reference. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p gs u ∧
      u.g.V = gV' ∧ u.g.V.heap 0x80 = some (⟨2, 8, 0, 0⟩, .ctor [] []) ∧ u.mine 0x80 = 1 := by
  have hget : ThunkGetOwn mSpecs E 0x40 gs.g.V gs.g.rd (.ok (0x80, gV', grd')) :=
    ⟨gV, grd, ⟨tHdr, 24, 0x80, 0, rfl, by
        rw [iteF (show (0x80 : Nat) ≠ 0 by decide)]; exact ⟨tHdr, 24, 0, rfl, by decide, rfl, rfl⟩⟩,
      by
        simp only [Inc, show ¬ IsScalar 0x80 by decide, ↓reduceIte]
        exact ⟨gK, rfl, rfl, fun x hx => writeBytes_writesOnly grd 0x80 _ x (by simpa [rcBytes] using hx),
          writeBytes_bytesAt _ _ _⟩⟩
  have hdomO : ThunkGetOwnDom A [] Q caller mSpecs E gs 0x40 := by
    intro hdr size v c ht
    rw [show gs.g.V.heap 0x40 = some gT from rfl] at ht
    cases ht
    exact ⟨fun h => absurd h (by decide), fun _ hq => absurd hq (by unfold Q; decide)⟩
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkGetOwn.ownRun gs hget hdomO gdisc gwf.laid.laidOff
      (by refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [gs, gV] at hb)
      (GState.callIdle_nil rfl) rfl (by decide)
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hm]; simp [gs, resultRefs]; decide⟩

/-! ## An unforced thunk whose value is a heap object -/

/-- The closure, exclusive, of arity 2, capturing `hK`: its one
reference is the thunk's edge. -/
def hF : Obj := (fHdr, .closure 0x2000 2 [0x100])

/-- The captured object, its one reference the closure's edge. -/
def hK : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

/-- A string the caller holds apart, protected beside the thunk, read
after the forcing. -/
def hS : Obj := strObj 1

def hl : List (Nat × Obj) := [(0x40, T), (0x80, hF), (0x100, hK), (0x200, hS)]

def hV : AllocView := ⟨.ofList hl, [], [(0x40, 24), (0x80, 32), (0x100, 8), (0x200, 40)]⟩

def hrd : ByteReader := readerOf hl

def hheld : Nat → Nat := heldOf [(0x40, 1), (0x200, 1)]

/-- The caller's frame: the thunk and the string. -/
def hcaller : Nat → Nat := heldOf [(0x40, 1), (0x200, 1)]

/-- The protected objects: the thunk and the string, so the call's own
steps protect the string (`Q` less the thunk nonempty). -/
def hQ : Nat → Prop := fun q => q = 0x40 ∨ q = 0x200

def hs : RunState := ⟨⟨hV, hrd, hheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem hwf : hV.WF A hrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ hV.blocks, ((LeanHeap.ofList hl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ hl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList hl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [hV] at hq

theorem h_not_reach {roots : Nat → Prop} {x : Nat} (key : ∀ p ∈ hl, p.2.2.refs.count x = 0)
    (hr : ¬ roots x) : ¬ OwnedReach hV.heap [] (fun _ => True) roots x := by
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem hdisc : Discipline hQ hcaller hs where
  noCallLoan _ h := by cases h
  inv := show GlobalInv hV hheld [] [] from
    ⟨globalCount_of_check (l := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hcaller q ≤ hheld q; simp [hcaller, hheld]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hcaller q ≤ hheld q; simp [hcaller, hheld]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList hl
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl <;> simp only [show hs.g.V.heap 0x40 = some T from rfl,
      show hs.g.V.heap 0x200 = some hS from rfl, Option.some.injEq] at hx <;> subst hx <;>
      exact absurd hrc (by decide)
  owned a o ha ho h := by
    have key : ∀ p ∈ hl, p.2.2.refs.count a = 0 := by rcases ha with rfl | rfl <;> decide
    refine ⟨h_not_reach key ?_, h_not_reach key ?_⟩
    · rintro (h' | ⟨⟨o', ho', h0⟩, -⟩)
      · rcases ha with rfl | rfl <;> exact absurd h' (by decide)
      · rw [ho] at ho'; cases ho'; rw [h0] at h; exact absurd h (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [hs])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [hs]) fun _ _ => by simp [hs]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- A code of two arguments returning its first, the capture, with no
step: the capture's reference, the callee's after the release, is its
result's. -/
def kSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r, box 0] ∧ V' = V ∧ rd' = rd
    | .abort => False

def kSpecs : CodeSpecs := fun fn => if fn = 0x2000 then some kSpec else none

def hrd₁ : ByteReader := writeBytes hrd 0x50 (leBytes 8 0)

def hV₁ : AllocView := hV.setThunk 0x40 tHdr 24 0 0

/-- After the release: the closure freed, its capture's reference the
callee's. -/
def hVr : AllocView := hV₁.freeObj 0x80

/-- After the store: the thunk holding the capture. -/
def hV' : AllocView := hVr.setThunk 0x40 tHdr 24 0x100 0

def hrd' : ByteReader := writeBytes hrd₁ 0x48 (leBytes 8 0x100)

theorem hhw₁ : WritesOnly hrd hrd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly hrd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hhz₁ : WordAt hrd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

theorem hhrel {rdc : ByteReader} : ReleaseClosure 0x80 hV₁ rdc hVr rdc :=
  ⟨fHdr, 0x2000, 2, [0x100], by decide, by
    rw [iteT (show fHdr.rc = 1 from rfl)]
    exact ⟨hF, 32, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem hhapp (E : RuntimeEnv A) : Apply1 kSpecs E 0x80 (box 0) hV₁ hrd₁ (.ok (0x100, hVr, hrd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x2000, 2, [0x100], by decide, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨kSpec, rfl, hVr, hrd₁, hhrel, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩

theorem hhforce (E : RuntimeEnv A) : ThunkForce kSpecs E 0x40 hs.g.V hs.g.rd (.ok (0x100, hV', hrd')) :=
  ⟨tHdr, 24, 0x80, rfl, by decide, hrd₁, hhw₁, hhz₁, hVr, hrd₁, tHdr, hhapp E, by decide, rfl,
    fun x hx => writeBytes_writesOnly hrd₁ 0x48 (leBytes 8 0x100) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

/-- Of the closure's application, the result is the capture. -/
theorem happ_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 kSpecs E 0x80 (box 0) (hs.g.V.setThunk 0x40 tHdr 24 0 0) rdc (.ok (r, W, rdw))) :
    r = 0x100 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (hs.g.V.setThunk 0x40 tHdr 24 0 0).heap 0x80 = some hF by decide] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, hpost⟩ := h
  simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨obs, -, hg, -⟩ := hpost
  have hg' : [0x100, box 0] = [r, box 0] := hg
  simp only [List.cons.injEq, and_true] at hg'
  exact hg'.symm

theorem hargs (q : Nat) : argRefs ([0x100] ++ [box 0]) q = resultRefs 0x100 q := by
  unfold argRefs resultRefs
  by_cases hq : q = 0x100
  · subst hq; decide
  · by_cases hsq : IsScalar q
    · simp [hsq, hq]
    · have hb : q ≠ box 0 := fun e => hsq (e ▸ box_isScalar 0)
      simp [hsq, hq, List.count_cons]
      exact ⟨Ne.symm hb, Ne.symm hq⟩

/-- **The forcing's domain, met** for a heap result: the application's domain at the claim state (the code's run
the empty one, the capture's reference, the callee's after the
release, its result's), the scalar bound vacuous. -/
theorem hhdom (E : RuntimeEnv A) : ForceDom A [] hQ hcaller kSpecs E hs 0x40 := by
  intro hdr size c ht
  rw [show hs.g.V.heap 0x40 = some T from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h hsc => ?_⟩⟩
  rotate_left
  · rw [happ_result h] at hsc; exact absurd hsc (by decide)
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (hs.thunkClaim 0x40 tHdr 24 0x80 rdc).g.V.heap 0x80 = some hF from
    (by decide : hV₁.heap 0x80 = some hF)] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, hF.extent) ∈ hV₁.blocks by decide),
      fun h => absurd h (by unfold hQ; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine liftsReturn 0x100 (by decide) (funext hargs) (fun obs out h => ?_) (Nat.le_refl 0) trivial
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [0x100] ++ [box 0] = [r, box 0] := hg
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-- **The forcing of a thunk to a heap value as one caller run**
(`ThunkForce.ownRun`): the closure freed by `lean_apply_1`'s release,
its capture's reference moved into the thunk, the call holding what it
held. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => hQ a ∧ a ≠ 0x40) hQ hcaller) (OtherStep A [] hQ hcaller) c p hs u ∧
      u.g.V = hV' ∧ u.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [0x100, 0]) ∧
      u.g.V.heap 0x80 = none ∧ u.g.V.heap 0x100 = some hK ∧ u.mine = hs.mine := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkForce.ownRun hs (hhforce E) (hhdom E) hdisc hwf.laid.laidOff
      (by refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [hs, hV] at hb)
      (GState.callIdle_nil rfl) (.inl rfl) (by decide)
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hV]; decide, by rw [hV]; decide, hm⟩

def hV'' : AllocView := { hV' with heap := hV'.heap.setRc 0x100 (incRefN 1 1) }

def hrd'' : ByteReader := writeBytes hrd' 0x100 (rcBytes (incRefN 1 1))

/-- **`lean_thunk_get_own` of the same thunk** (`ThunkGetOwn.ownRun`):
the forcing, then the value's `lean_inc_ref`; the value at count 2, one
reference the thunk's edge and one the call's. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => hQ a ∧ a ≠ 0x40) hQ hcaller) (OtherStep A [] hQ hcaller) c p hs u ∧
      u.g.V = hV'' ∧ u.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [0x100, 0]) ∧
      u.g.V.heap 0x100 = some (⟨2, 8, 0, 0⟩, .ctor [] []) ∧ u.mine 0x100 = 1 := by
  have hget : ThunkGetOwn kSpecs E 0x40 hs.g.V hs.g.rd (.ok (0x100, hV'', hrd'')) :=
    ⟨hV', hrd', ⟨tHdr, 24, 0, 0x80, rfl, by rw [iteT rfl]; exact hhforce E⟩,
      by
        simp only [Inc, show ¬ IsScalar 0x100 by decide, ↓reduceIte]
        exact ⟨hK, by decide, rfl, fun x hx => writeBytes_writesOnly hrd' 0x100 _ x (by simpa [rcBytes] using hx),
          writeBytes_bytesAt _ _ _⟩⟩
  have hdomO : ThunkGetOwnDom A [] hQ hcaller kSpecs E hs 0x40 := by
    intro hdr size v c ht
    rw [show hs.g.V.heap 0x40 = some T from rfl] at ht
    cases ht
    exact ⟨fun _ => ⟨hhdom E, fun _ _ _ r _ _ h hq _ => by
      rw [happ_result h] at hq; exact absurd hq (by unfold hQ; decide)⟩, fun h => absurd rfl h⟩
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkGetOwn.ownRun hs hget hdomO hdisc hwf.laid.laidOff
      (by refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [hs, hV] at hb)
      (GState.callIdle_nil rfl) (.inl rfl) (by decide)
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hV]; decide,
    by rw [hm]; simp [hs, resultRefs]; decide⟩

theorem hS_footprint {y : Nat} (h : Footprint hV.heap 0x200 y) : y = 0x200 := by
  induction h with
  | root h => exact h.1
  | edge _ ho hm ih =>
    subst ih
    rw [show hV.heap 0x200 = some hS from rfl] at ho
    cases ho
    simp [hS, strObj, ObjBody.refs, ObjBody.fields] at hm

theorem hS_boxed : LeanRepr.boxed hV.heap "" 0x200 :=
  ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 1, by decide, rfl⟩

/-- **The string the caller protects, read after the forcing through
the run's own bytes** (`GRun.valueAt_owned_run` on `ThunkForce.ownRun`'s
run): the call's own steps protect `Q` less the thunk, the string; the
read asks nothing of the other threads or of the reader. -/
example (E : RuntimeEnv A) : ∃ u : RunState, u.g.V = hV' ∧ ValueAt A u.g.rd 0x200 "" := by
  obtain ⟨c, p, u, hrun, hVu, -⟩ :=
    ThunkForce.ownRun (Ψ := []) hs (hhforce E) (hhdom E) hdisc hwf.laid.laidOff
      (by refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [hs, hV] at hb)
      (GState.callIdle_nil rfl) (.inl rfl) (by decide)
  refine ⟨u, hVu, (hrun.valueAt_owned_run (Ψ := []) hdisc (fun _ h => h.1) (fun a hq hn => ?_) hwf.laid.laidOff
    (fun _ => by decide) (fun a ha => ?_) hS_boxed).1⟩
  · have : a = 0x40 := Classical.byContradiction fun h => hn ⟨hq, h⟩
    subst this; decide
  · rw [hS_footprint ha]; exact ⟨.inr rfl, by decide⟩

/-! ## A thunk at an overflowed single-threaded count -/

/-- The thunk, its count overflowed from a single-threaded one, at
`LEAN_RC_STUCK_ST`: unshared (`is_unshared`), so the forcing takes the
single-threaded path, no `mark_mt`. -/
def sHdr : ObjHdr := ⟨Layout.rcStuckSt, 24, 0, Layout.tagThunk⟩
def sT : Obj := (sHdr, .sealed .thunk 24 [0, 0x80])

def sl : List (Nat × Obj) := [(0x40, sT), (0x80, F)]

def sV : AllocView := ⟨.ofList sl, [], [(0x40, 24), (0x80, 24)]⟩

def srd : ByteReader := readerOf sl

def sheld : Nat → Nat := heldOf [(0x40, 1)]

def ss : RunState := ⟨⟨sV, srd, sheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem swf : sV.WF A srd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ sV.blocks, ((LeanHeap.ofList sl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ sl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList sl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [sV] at hq

theorem s_not_reach_T {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach sV.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ sl, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem sdisc : Discipline Q caller ss where
  noCallLoan _ h := by cases h
  inv := show GlobalInv sV sheld [] [] from
    ⟨globalCount_of_check (l := sl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ sheld q; simp [caller, sheld]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ sheld q; simp [caller, sheld]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList sl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨s_not_reach_T ?_, s_not_reach_T ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show ss.g.V.heap 0x40 = some sT from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [ss])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [ss]) fun _ _ => by simp [ss]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- An identity code of one argument, with no step. -/
def iSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ V' = V ∧ rd' = rd
    | .abort => False

def iSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some iSpec else none

def srd₁ : ByteReader := writeBytes srd 0x50 (leBytes 8 0)

def sV₁ : AllocView := sV.setThunk 0x40 sHdr 24 0 0

def sVr : AllocView := sV₁.freeObj 0x80

def sV' : AllocView := sVr.setThunk 0x40 sHdr 24 (box 0) 0

def srd' : ByteReader := writeBytes srd₁ 0x48 (leBytes 8 (box 0))

theorem shrel {rdc : ByteReader} : ReleaseClosure 0x80 sV₁ rdc sVr rdc :=
  ⟨fHdr, 0x1000, 1, [], by decide, by
    rw [iteT (show fHdr.rc = 1 from rfl)]
    exact ⟨F, 24, by decide, by decide, rfl, fun _ _ => rfl⟩⟩

theorem shapp (E : RuntimeEnv A) : Apply1 iSpecs E 0x80 (box 0) sV₁ srd₁ (.ok (box 0, sVr, srd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], by decide, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨iSpec, rfl, sVr, srd₁, shrel, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩

theorem shforce (E : RuntimeEnv A) : ThunkForce iSpecs E 0x40 ss.g.V ss.g.rd (.ok (box 0, sV', srd')) :=
  ⟨sHdr, 24, 0x80, rfl, by decide, srd₁,
    fun x hx => writeBytes_writesOnly srd 0x50 (leBytes 8 0) x (by simpa using hx),
    writeBytes_bytesAt _ _ _, sVr, srd₁, sHdr, shapp E, by decide, rfl,
    fun x hx => writeBytes_writesOnly srd₁ 0x48 (leBytes 8 (box 0)) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

theorem sapp_result {E : RuntimeEnv A} {rdc : ByteReader} {r : Nat} {W : AllocView} {rdw : ByteReader}
    (h : Apply1 iSpecs E 0x80 (box 0) (ss.g.V.setThunk 0x40 sHdr 24 0 0) rdc (.ok (r, W, rdw))) :
    r = box 0 := by
  obtain ⟨-, h⟩ := h
  simp only [ApplyAux] at h
  rw [iteF (show ¬ IsScalar 0x80 by decide)] at h
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show (ss.g.V.setThunk 0x40 sHdr 24 0 0).heap 0x80 = some F by decide] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide] at h
  obtain ⟨spec, hS, V₁', rd₁', -, -, hpost⟩ := h
  simp only [iSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨obs, -, hg, -⟩ := hpost
  have hg' : [box 0] = [r] := hg
  simp only [List.cons.injEq, and_true] at hg'
  exact hg'.symm

theorem shdom (E : RuntimeEnv A) : ForceDom A [] Q caller iSpecs E ss 0x40 := by
  intro hdr size c ht
  rw [show ss.g.V.heap 0x40 = some sT from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ⟨?_, fun r W rdw h _ => ?_⟩⟩
  rotate_left
  · rw [sapp_result h]; decide
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (ss.thunkClaim 0x40 sHdr 24 0x80 rdc).g.V.heap 0x80 = some F from
    (by decide : sV₁.heap 0x80 = some F)] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, F.extent) ∈ sV₁.blocks by decide),
      fun h => absurd h (by unfold Q; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  simp only [iSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have ha : argRefs ([] ++ [box 0]) = resultRefs (box 0) := funext fun q => by
    simp only [List.nil_append, argRefs, resultRefs, List.count_singleton]
    by_cases hs : IsScalar q
    · simp [hs, box_isScalar]
    · have hb : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      simp [hs, box_isScalar, Ne.symm hb]
  refine liftsReturn (box 0) (by decide) ha (fun obs out h => ?_) (Nat.le_refl 0) trivial
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [] ++ [box 0] = [r] := hg
    simp only [List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-- **The forcing of a thunk at an overflowed single-threaded count as
one caller run** (`ThunkForce.ownRun`): the single-threaded path, the
claim and the store in-place updates (`Obj.UpdateGuard` at an unshared
count), the thunk's count, `LEAN_RC_STUCK_ST`, kept through the
application (`GRun.unshared_kept`). Through `GRun.callMut`, the thunk
before and after is related by a `LentRun` at the caller's one
reference: the claim and the store are `InPlaceStep`'s in-place updates
at the stuck count, where the caller's floor is not asked. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p ss u ∧
      u.g.V = sV' ∧ u.g.V.heap 0x40 = some (sHdr, .sealed .thunk 24 [box 0, 0]) ∧
      u.g.V.heap 0x80 = none ∧ u.mine = ss.mine ∧
      LentRun (caller 0x40) sT (sHdr, .sealed .thunk 24 [box 0, 0]) := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkForce.ownRun ss (shforce E) (shdom E) sdisc swf.laid.laidOff
      (by refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ss, sV] at hb)
      (GState.callIdle_nil rfl) rfl (by decide)
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ 0x40) → 0 < caller a := fun a hq _ => by
    unfold Q at hq; subst hq; decide
  obtain ⟨o, o', ho, ho', hip⟩ :=
    (hrun.callMut sdisc (fun _ h => h.1) hM).2.2.2.2.2 0x40 rfl (fun h => h.2 rfl)
  have e1 : o = sT := by
    have : ss.g.V.heap 0x40 = some sT := by decide
    rw [this] at ho; cases ho; rfl
  have e2 : o' = (sHdr, .sealed .thunk 24 [box 0, 0]) := by
    have : u.g.V.heap 0x40 = some (sHdr, .sealed .thunk 24 [box 0, 0]) := by rw [hV]; decide
    rw [this] at ho'; cases ho'; rfl
  subst e1; subst e2
  exact ⟨c, p, u, hrun, hV, by rw [hV]; decide, by rw [hV]; decide, hm, hip⟩

/-! ## The guards with a nonempty protected remainder -/

/-- A closure capturing a protected multi-threaded object `rM`, which
the caller also holds directly. -/
def rF : Obj := (fHdr, .closure 0x1000 2 [0x100])

def rM : Obj := (⟨-2, 8, 0, 0⟩, .ctor [] [])

def rl : List (Nat × Obj) := [(0x40, T), (0x80, rF), (0x100, rM)]

def rs : RunState :=
  ⟨⟨⟨.ofList rl, [], [(0x40, 24), (0x80, 32), (0x100, 8)]⟩, readerOf rl, heldOf [(0x40, 1), (0x100, 1)],
    [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- **The claim admits a closure capturing a protected shared object**
(HKEEP): the claim takes the closure's reference `0x80` out of the
thunk, and `rF` reaches the protected multi-threaded `rM` through its
capture, so the rule over every slot (`UpdateAct.keepQ_of_refs`'s
premise, the claim's rule before HKEEP) rejects it; `UpdateKeepQ`
asks only of the targets of stable slots the update empties, and a
thunk's closure slot is not one (`ObjBody.stable`), so the claim's
obligation holds whatever is protected. -/
example :
    (¬ ∀ u, 0 < argRefs [0x80] u → (ObjBody.sealed .thunk 24 [0, 0]).refs.count u = 0 →
        ∀ a oa, (a = 0x40 ∨ a = 0x100) → rs.g.V.heap a = some oa → oa.1.rc < 0 →
        ¬ OwnedReach rs.g.logHeap rs.g.L (fun _ => True) (· = u) a) ∧
      ∀ (Q : Nat → Prop) u, 0 < T.2.stable.refs.count u →
        (ObjBody.sealed .thunk 24 [0, 0]).stable.refs.count u = 0 →
        ∀ a oa, Q a → rs.g.V.heap a = some oa → oa.1.rc < 0 →
        ¬ OwnedReach rs.g.logHeap.stable rs.g.L (fun _ => True) (· = u) a := by
  refine ⟨fun hk => hk 0x80 (by decide) (by decide) 0x100 rM (.inr rfl) (by decide) (by decide)
    (.edge (.root rfl) (o := rF) (by decide) (by decide) trivial), fun _ u hu => ?_⟩
  simp [T, ObjBody.stable, ObjBody.refs] at hu

def rQ : Nat → Prop := fun q => q = 0x40 ∨ q = 0x100

def rcaller : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

def rV : AllocView := ⟨.ofList rl, [], [(0x40, 24), (0x80, 32), (0x100, 8)]⟩

theorem rwf : rV.WF A (readerOf rl) := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ rV.blocks, ((LeanHeap.ofList rl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ rl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList rl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [rV] at hq

/-- Nothing in `rl` refers to `T`. -/
theorem r_not_reach_T {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach rs.g.V.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ rl, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

/-- The caller protects `T` and the multi-threaded `rM` and holds both
directly; `rF` captures `rM`. -/
theorem rdisc : Discipline rQ rcaller rs where
  noCallLoan _ h := by cases h
  inv := show GlobalInv rs.g.V rs.g.held [] [] from
    ⟨globalCount_of_check (l := rl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.le_of_eq (Nat.zero_add _)
  committed := RunState.committed_of_nil rfl fun q => Nat.le_of_eq (Nat.zero_add _)
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList rl
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl
    · rw [show rs.g.V.heap 0x40 = some T from rfl] at hx; cases hx; exact absurd hrc (by decide)
    · exact .root (by decide)
  owned a o ha ho h := by
    rcases ha with rfl | rfl
    · refine ⟨r_not_reach_T ?_, r_not_reach_T ?_⟩
      · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
        · exact absurd h (by decide)
        · rw [show rs.g.V.heap 0x40 = some T from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
      · intro h; cases h
    · rw [show rs.g.V.heap 0x100 = some rM from rfl] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [rs])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [rs]) fun _ _ => by simp [rs]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The claim itself, on the closure capturing the protected `rM`**
(`OwnStepM.thunkClaim`, no premise on the closure since HKEEP): an own
step of the call protecting `rQ` but the thunk, after which the
discipline for `rQ` holds again, `rM` still retained through the
caller's direct reference. -/
example (rd₁ : ByteReader) (hw : WritesOnly rs.g.rd rd₁ (0x40 + 16) 8) (hz : WordAt rd₁ (0x40 + 16) 0) :
    OwnStepM A [] (fun a => rQ a ∧ a ≠ 0x40) rQ rcaller (fun _ => 0) (argRefs [0x80]) rs
        (rs.thunkClaim 0x40 tHdr 24 0x80 rd₁) ∧
      Discipline rQ rcaller (rs.thunkClaim 0x40 tHdr 24 0x80 rd₁) := by
  have h := OwnStepM.thunkClaim (A := A) (Ψ := []) (Qm := rQ) rs rdisc rwf.laid.laidOff (.inl rfl)
    (by decide) rfl (by decide) (by decide) hw hz (GState.callIdle_nil rfl)
  refine ⟨h, (h.discipline_mut (fun _ h => h.1) (fun a hq hn => ?_) rdisc).2.1⟩
  have e : a = 0x40 := Classical.byContradiction fun e => hn ⟨hq, e⟩
  subst e; decide

/-- **The result's increment rejects a protected single-threaded
value**: `lean_inc` of the forced thunk's value `gK` (count 1), were it
protected beside the thunk, would change a protected object's count,
which the call's own steps may not. -/
example (S : CodeSpecs) (E : RuntimeEnv A) :
    ¬ ThunkGetOwnDom A [] (fun q => q = 0x40 ∨ q = 0x80) caller S E gs 0x40 := by
  intro h
  obtain ⟨-, hv⟩ := h tHdr 24 0x80 0 rfl
  exact absurd (hv (by decide) (.inr rfl) (by decide) gK rfl) (by decide)

/-! ## A thunk borrowed from a field (REFST-BORROW-THUNK)

`T` (`0x40`, unforced, count 1) is held by no thread: its one reference
is the field of a single-threaded constructor `P` (`0x200`) that the
caller's frame holds. `lean_thunk_get` of the projected field
(`b_lean_obj_arg`) claims `m_closure` in place on its single-threaded
path (object.cpp:550-584), with no authority the merged rule asked
(`c T < mine T`, `0 < hf T`). `P`'s owning edge is the authority:
- `claimField`: the claim as the call's own step
  (`OwnStepM.thunkClaimField`, `OwnStepM.update`'s third `own` disjunct);
- `noEdge_own_fails`, `noEdge_priv`, `noEdge_rule`: with `P`'s field
  dropped (`s₀`), `OwnStepM.update`'s `own` fails at `T` while its
  `priv` holds;
- `envUpdate`, `old_recv_fails` and `envWrite`: the same claim as
  another thread's step, an `UpdateStep` only through `recv`'s widened
  disjunct, which the rely admitted before as a slot write
  (`EnvStepP.write`, `SlotWrite.thunkClaim`): a completeness fix of the
  call's lift, as for a ref (`MarkEvent`'s `SwapLiftField`).
The run-level forcing of such a thunk is REFST-BORROW-FORCE's. -/

namespace Field

def P : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def l : List (Nat × Obj) := [(0x40, T), (0x80, F), (0x200, P)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 24), (0x200, 16)]⟩

def rd : ByteReader := readerOf l

def held : Nat → Nat := heldOf [(0x200, 1)]

def caller : Nat → Nat := heldOf [(0x200, 1)]

def Q : Nat → Prop := fun _ => False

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

theorem disc : Discipline Q caller s where
  noCallLoan _ h := by cases h
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; simp [caller, held]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; simp [caller, held]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ ha := ha.elim
  notDeleting _ _ h := by cases h
  retained _ _ ha := ha.elim
  owned _ _ ha := ha.elim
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

def rd₁ : ByteReader := writeBytes rd 0x50 (leBytes 8 0)

theorem hw₁ : WritesOnly rd rd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly rd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hz₁ : WordAt rd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

/-- `P`'s owning edge to `T`, from an object the call reaches. -/
theorem edge : CallAccessible caller s 0x200 ∧ s.g.OwnsEdge 0x200 0x40 :=
  ⟨.root (.inl (by decide)), P, rfl, by decide⟩

/-- **The claim on the borrowed thunk as the call's own step**. -/
theorem claimField : OwnStepM A [] (fun _ => False) (fun _ => False) caller (fun _ => 0) (argRefs [0x80]) s
    (s.thunkClaim 0x40 tHdr 24 0x80 rd₁) :=
  OwnStepM.thunkClaimField s disc wf.laid.laidOff id (by decide) edge.1 edge.2 rfl (by decide)
    (by decide) hw₁ hz₁ (GState.callIdle_nil rfl)

/-- **The authority before REFST-BORROW-THUNK fails here**: neither the
call nor its caller's frame holds `T`. -/
theorem old_own_fails (c : Nat → Nat) :
    ¬ (c 0x40 < s.mine 0x40 ∨ (∃ size w, (T.2 = .sealed .ref size w ∨ T.2 = .sealed .thunk size w) ∧
      0 < caller 0x40)) := by
  rintro (h | ⟨_, _, -, h⟩)
  · exact absurd h (Nat.not_lt_zero _)
  · exact absurd h (by decide)

/-! ### With no owning edge, the rule refuses

`s₀` is `s` with `P`'s field dropped: nothing refers to `T`, no thread
holds it, and the caller's frame holds only `P`. Every premise of
`OwnStepM.update` at `T` that concerns authority but `own` holds
(`noEdge_priv`: `T` is not another thread's, nor a deletion's);
`own` fails (`noEdge_own_fails`), stated against the rule itself: the
theorem `noEdge_rule` elaborates only if the negated disjunction is
`OwnStepM.update`'s `own` premise at this state. -/

def P₀ : Obj := (⟨1, 16, 1, 0⟩, .ctor [] [])

def l₀ : List (Nat × Obj) := [(0x40, T), (0x80, F), (0x200, P₀)]

def s₀ : RunState := ⟨⟨⟨.ofList l₀, [], [(0x40, 24), (0x80, 24), (0x200, 16)]⟩, readerOf l₀, held,
  [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- `OwnStepM.update`'s `own` premise at `T` in `s₀`, for a call
consuming `c`. -/
abbrev NoEdgeOwn (c : Nat → Nat) : Prop :=
  c 0x40 < s₀.mine 0x40 ∨
    (∃ size w, (T.2 = .sealed .ref size w ∨ T.2 = .sealed .thunk size w) ∧ 0 < caller 0x40) ∨
    (∃ size w, T.2 = .sealed .ref size w ∨ T.2 = .sealed .thunk size w) ∧
      ∃ z, z ≠ 0x40 ∧ CallAccessible caller s₀ z ∧ s₀.g.OwnsEdge z 0x40

/-- `NoEdgeOwn` is the rule's premise: `OwnStepM.update` at `T` takes it
as its `own`. -/
theorem noEdge_rule {c p : Nat → Nat} {s' : RunState} {o' : Obj}
    (step : UpdateStep A (fun _ => False) c p s₀.g s'.g 0x40 T o') (own : NoEdgeOwn c) : True :=
  have _ := @OwnStepM.update A [] (fun _ => False) (fun _ => False) caller c p s₀ s' 0x40 T o' step own
  trivial

/-- The other authority premise holds at `T`: no thread but the call's
holds a reference reaching it, and no deletion does. -/
theorem noEdge_priv : ¬ Accessible caller s₀ 0x40 ∧ ¬ DelAccess s₀ 0x40 := by
  have rc : ∀ p ∈ l₀, p.2.1.rc ≠ 0 := by decide
  suffices ∀ x, ¬ Accessible caller s₀ x ∧ ¬ DelAccess s₀ x from this 0x40
  intro x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | @root r h =>
      rcases h with h | ⟨⟨o, ho, h0⟩, -⟩
      · exact absurd h (by show ¬ 0 + caller r < held r; simp [caller, held])
      · exact rc _ (mem_of_lookup ho) h0
    | edge _ _ _ _ ih => exact ih
  · induction h with
    | root h => exact nomatch h
    | edge _ _ _ _ ih => exact ih

/-- **With no owning edge to the thunk, `own` fails**: neither the call
nor its caller's frame holds `T`, and no object refers to it. -/
theorem noEdge_own_fails (c : Nat → Nat) : ¬ NoEdgeOwn c := by
  rintro (h | ⟨_, _, -, h⟩ | ⟨-, z, -, -, oz, hoz, hlt⟩)
  · exact absurd h (Nat.not_lt_zero _)
  · exact absurd h (by decide)
  · have key : ∀ p ∈ l₀, p.2.2.refs.count 0x40 = 0 := by decide
    rw [key _ (mem_of_lookup hoz)] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-! ### The same claim as another thread's step -/

def gE : GState := s.g

def gE' : GState := (s.thunkClaim 0x40 tHdr 24 0x80 rd₁).g

/-- The claimed thunk's layout after the byte write, from the fixture's
layout (`AllocView.LaidOff.clearThunkSlot`): no step rule involved. -/
theorem objAt₁ : ObjAt A gE'.rd 0x40 (tHdr, .sealed .thunk 24 [0, 0]) := by
  have hX : ¬ (0x40 ∈ s.g.D ∨ ¬ Visible caller s 0x40) := fun h =>
    h.elim (fun h => nomatch h) fun h =>
      h (CallAccessible.visible (OwnedReach.edge (y := 0x200) (o := P) edge.1 rfl (by decide) trivial))
  have hlaid := AllocView.LaidOff.clearThunkSlot (show s.Laid A caller from wf.laid.laidOff) hX (show s.g.V.heap 0x40 = some T from rfl)
    hw₁ hz₁
  exact hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX

/-- **The borrowed thunk's claim as another thread's in-place update**:
the thread holds `P`, forces `T` through `P`'s field; an `UpdateStep`
through `recv`'s second disjunct (a thunk, `P`'s owning edge). -/
theorem envUpdate : UpdateStep A (fun _ => False) (fun _ => 0) (argRefs [0x80]) gE gE' 0x40 T
    (tHdr, .sealed .thunk 24 [0, 0]) := by
  have hact := UpdateAct.store (o := (tHdr, .sealed .thunk 24 [0, 0x80]))
    (SlotStore.thunkClaim (size := 24) (show (0x80 : Nat) ≠ 0 by decide))
  simp only [thunk_refWord_zero, thunk_refWord (show (0x80 : Nat) ≠ 0 by decide)] at hact
  exact {
    obj := rfl
    act := hact
    guard := show isUnshared tHdr.rc = true by decide
    notQ := id
    notD := List.not_mem_nil
    noStale := fun _ => rfl
    consumed_le := fun _ => Nat.zero_le _
    recv := .inr ⟨⟨24, [0, 0x80], .inr rfl⟩, 0x200, by decide, edge.2⟩
    view := rfl
    held := by funext q; simp [gE, gE', RunState.thunkClaim, s]
    ledger := rfl
    D := rfl
    dels := rfl
    raw := rfl
    resv := rfl
    marks := rfl
    pend := rfl
    writes := fun x hx => hw₁ x (by have : T.extent = 24 := rfl; omega)
    objAt := fun _ => objAt₁
    padded := fun _ objs sc h => by cases h }

/-- `UpdateStep.recv`'s first disjunct, its whole before, fails for every
consumption: no thread holds `T`. -/
theorem old_recv_fails : ∀ c : Nat → Nat, (∀ q, c q ≤ gE.held q) → ¬ c 0x40 < gE.held 0x40 :=
  fun c _ h => by
    have : gE.held 0x40 = 0 := by decide
    omega

theorem not_lRetained (x : Nat) : ¬ LRetained (fun _ => 0) gE x := fun h => by
  induction h with
  | root h => exact absurd h (Nat.not_succ_le_zero 0)
  | edge _ _ _ _ ih => exact ih

/-- **The rely before REFST-BORROW-THUNK admitted the claim, as a slot
write** (`EnvStepP.write`, `SlotWrite.thunkClaim`): no frame of the
observing call's retains `T`. -/
theorem envWrite : EnvStepP A [] (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => 0)
    (argRefs [0x80]) gE gE' :=
  .write (x := 0x40) (o := T) (b := .sealed .thunk 24 [0, 0]) rfl (.thunkClaim (by decide))
    List.not_mem_nil id (.inl (not_lRetained 0x40)) rfl
    (fun y => by simp [ObjBody.refs])
    (fun y => by
      rw [show T.2.refs = [0x80] by decide, argRefs_singleton]
      by_cases h : y = 0x80
      · subst h; decide
      · simp [resultRefs, h, Ne.symm h, show ¬ IsScalar 0x80 by decide])
    (fun _ => Nat.zero_le _) (by funext q; simp [gE, gE', RunState.thunkClaim, s]) (fun _ => rfl)
    rfl rfl rfl (fun h => absurd h (by decide)) (fun x hx => hw₁ x (by have : T.extent = 24 := rfl; omega))
    (fun _ => objAt₁) rfl rfl (.inr (by decide)) rfl rfl
    (fun ⟨_, _, e⟩ => nomatch e)

end Field

end LeanObjectModelTests.OwnForce
