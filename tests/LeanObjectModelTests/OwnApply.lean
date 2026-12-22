/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.Closure
import LeanObjectModelTests.OwnNest

/-!
# `lean_apply_n` as one caller run, on a small heap

Non-vacuity of `OwnApply.lean`:
- `ApplyAux.nestRun` over two rounds, on `OwnNest`'s fixture: the
  exclusive identity closure `eC` applied to two scalars, through
  `apply_oversat` (`eC` retired, the identity's run tied to its
  contract's outcome, `CodeRunsAt`, the block freed), then the result,
  a scalar, applied to the rest (the scalar arm, nothing dropped), with
  every domain of `ApplyDom` discharged, the second round's at the
  state `OverExit` names;
- a resumed drop that frees (`OverCall.composeRun`): a capture-free
  multi-threaded closure outside the protected objects, at count `-2`,
  one reference the call's and one another thread's; `apply_oversat`
  keeps it over the identity's call, during which the other thread
  releases its reference (an `OtherStep`, the count to `-1`), so that
  the drop after the call frees it, its domain at the code's end
  (`ResumeDropOK`) met and the entry-decided rest derived;
- `ApplyAux.nestRun` of a shared captured closure end to end: `sC`
  applied to a scalar and the multi-threaded protected `B`, its code
  dropping the fixed argument it is passed (an own step, its run tied to
  its contract at the entry `OverEntry` names), `sC` dropped to 1 after
  the call, and the scalar result applied to `B`, which the scalar arm
  drops (an own step of an object argument, its domain met at the state
  `OverExit` names). Its `ResumeDropOK` holds because the drop exhausts
  nothing; a nontrivial one (a drop that frees) is the previous
  fixture's, through `OverCall.composeRun`, not through
  `ApplyAux.nestRun`;
- two drops in turn, the second freeing (`DecEach.ownRun`), the second's
  domain at the state the first leaves, its ledger that drop's skips;
- another thread's release beside a marking's parked reference
  (`OtherStep.releaseLive`, `markHeld` 1), keeping the discipline;
- `ApplyAux.nestRun` of a protected closure at `-3` whose code's
  contract is another thread's release of it: `CodeRunsAt` met at the
  entry `OverEntry` names (the callee's frame holding two of the three
  references), where an entry of the same view and bytes with the
  frame holding all three, reached from the same state by a retain and
  that release, admits no such run (`r_no_release`);
- from a laid-out state of the discipline, the composed run of
  `apply_oversat` (`OverCall.composeRun`) to the state `OverExit` names,
  where the next round's commitment over a protected object with a
  pending increment holds (`kDom₂`), and another thread's marking start
  there (`MarkSplit.start` as an `OtherStep`, `kStartStep`) parking a
  reference to it, after which the commitment fails (`kParked_not_dom`);
  and the exclusive closure's retired-block token pinned at every state
  `OverEntry` and `OverExit` name;
- the entries' ledgers exact: an exclusive closure's release or
  retirement leaves the caller's ledger (`ReleaseEntry`, `OverEntry`), so
  an alternative own-step run adding a skipped increment and drop reaches
  no entry state, a shared one's increments record `incEachList`, in
  order (distinct objects, one crossing into the frozen band), a shared
  release freeing a closure that captures a frozen object appends
  exactly its skipped increment then its skipped drop, and an entry at a
  view the phase's transition cannot leave is none.
-/

namespace LeanObjectModelTests.OwnApply

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv LeanObjectModelTests.OwnNest

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Two rounds of `lean_apply_n` -/

/-- The view after `apply_oversat` of `eC`: retired, then freed. -/
def V₃ : AllocView := { V.retire 0x40 24 with pending := (V.retire 0x40 24).pending.erase (0x40, 24) }

theorem eOverReturn :
    OverReturn false 0x40 eHdr 24 rd (V.retire 0x40 24) rd V₃ rd := by
  unfold OverReturn
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteT (show eHdr.rc = 1 from rfl)]
  exact ⟨by simp [AllocView.retire, V], fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- `lean_apply_2(eC, box 0, box 3)`: `apply_oversat` calls the identity
with `box 0`, frees `eC`'s block, and applies the result, a scalar, to
`box 3`, which drops nothing. -/
theorem eApply (E : RuntimeEnv A) :
    ApplyAux idSpecs E 3 0x40 [box 0, box 3] V rd (.ok (box 0, V₃, rd)) := by
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  refine ⟨eHdr, 0x1000, 1, [], rfl, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨idSpec, rfl, 24, V.retire 0x40 24, rd, eOverCall, trivial,
    .inr ⟨box 0, V.retire 0x40 24, rd, V₃, rd, ⟨⟨[], none⟩, rfl, rfl, rfl, rfl⟩, eOverReturn, ?_⟩⟩
  rw [iteT (box_isScalar 0)]
  refine ⟨rfl, ?_⟩
  first | trivial | (simp [DecEach, box_isScalar]) | exact ⟨rfl, rfl⟩

/-- The identity's run, from any entry: no step, holding nothing (its
argument a scalar) at its end. -/
theorem idRuns {hf : Nat → Nat} {κ : RunState} {P : Nat → RunState → Prop} (hP : P (box 0) κ)
    (V₀ : AllocView) (rd₀ : ByteReader) : CodeRunsAt A Q hf κ idSpec [box 0] V₀ rd₀ P := by
  intro _ _ _ hidle hV hrd hm htok _ g V₂ rd₂ hpost
  obtain ⟨obs, -, hg, rfl, rfl⟩ := hpost
  simp only [List.cons.injEq, and_true] at hg
  subst hg
  refine ⟨_, _, κ, .done _, hV, hrd, ?_, htok, hidle, hP⟩
  rw [hm]; funext q
  show argRefs [box 0] q = resultRefs (box 0) q
  simp only [argRefs, resultRefs]
  by_cases e : q = box 0
  · subst e; simp [box_isScalar]
  · by_cases hs : IsScalar q
    · simp [hs, e]
    · simp only [hs, ↓reduceIte, e, false_and]
      exact List.count_eq_zero.mpr (by simp [e])

/-- **Two rounds of `lean_apply_n` as one caller run**
(`ApplyAux.nestRun`), every domain discharged. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A Q caller) (OtherStep A Q caller) c p s u ∧ u.g.V = V₃ ∧ u.g.rd = rd ∧
      (∀ q, u.mine q + argRefs [0x40, box 0, box 3] q = s.mine q + resultRefs (box 0) q) ∧
      u.g.V.heap 0x40 = none ∧ u.mine 0x40 = 0 ∧ u.mine 0x300 = 1 := by
  have hdom : ApplyDom A Q caller idSpecs E 3 s 0x40 [box 0, box 3] := by
    simp only [ApplyDom]
    rw [iteF (show ¬ IsScalar 0x40 by decide)]
    intro hdr fn ar fixed ho
    rw [show s.g.V.heap 0x40 = some eC from rfl] at ho
    cases ho
    simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
    refine ⟨fun q hq h0 _ => hcom_C q hq h0, fun _ => notQ (by decide) (by decide),
      fun _ => ⟨StaleOnly.nil _, fun h => nomatch h⟩, fun h => absurd rfl h, ?_⟩
    refine ⟨fun h => (nomatch h), fun _ h => absurd rfl h, fun spec hS n V₀ rd₀ _ s₁ _ => ?_⟩
    simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    refine idRuns ⟨fun _ h => absurd rfl h, fun V₃' rd₃' _ τ _ => ?_⟩ V₀ rd₀
    rw [iteT (box_isScalar 0)]
    show DecEachDom A Q caller τ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial
  obtain ⟨c, p, u, hrun, hV, hrd, hm, -⟩ := ApplyAux.nestRun 3 s (eApply E) hdom disc laid toks (GState.callIdle_nil rfl)
    (fun q => by
      refine cases4 (P := fun q => argRefs [0x40, box 0, box 3] q ≤ s.mine q) (by decide)
        (by decide) (by decide) (by decide) (fun q h => ?_) q
      obtain ⟨h1, -, -, -⟩ := h
      rw [argRefs_cons_obj (by decide), argRefs_scalars]; simp [single, h1])
  have h40 := hm 0x40
  have h300 := hm 0x300
  refine ⟨c, p, u, hrun, hV, hrd, hm, by rw [hV]; simp [V₃, AllocView.retire, LeanHeap.erase], ?_, ?_⟩
  · rw [argRefs_cons_obj (by decide), argRefs_scalars] at h40
    have : resultRefs (box 0) 0x40 = 0 := by simp [resultRefs, box_isScalar]
    have : s.mine 0x40 = 1 := by decide
    simp [single] at h40; omega
  · rw [argRefs_cons_obj (by decide), argRefs_scalars] at h300
    have : resultRefs (box 0) 0x300 = 0 := by simp [resultRefs, box_isScalar]
    have : s.mine 0x300 = 1 := by decide
    simp [single] at h300; omega

/-! ## A resumed drop that frees

`mC`, a capture-free closure of the identity, multi-threaded at count
`-2`, outside the protected objects (none here): the call holds one
reference, another thread the other. `apply_oversat` of `mC` to two
scalars keeps it over the identity's call; during the call the other
thread releases its reference (`OtherStep.releaseLive`, the count to
`-1`, on the bytes), so the drop after the call frees `mC` and its
block. -/

def mHdr : ObjHdr := ⟨-2, 0, 0, Layout.tagClosure⟩
def mC : Obj := (mHdr, .closure 0x1000 1 [])

def ml : List (Nat × Obj) := [(0x40, mC)]

def mV : AllocView := ⟨.ofList ml, [], [(0x40, 24)]⟩

def mrd : ByteReader := readerOf ml

def mheld : Nat → Nat := heldOf [(0x40, 2)]

def mmine : Nat → Nat := heldOf [(0x40, 1)]

def mQ : Nat → Prop := fun _ => False

def mhf : Nat → Nat := fun _ => 0

def ms : RunState := ⟨⟨mV, mrd, mheld, [], [], [], [], [], []⟩, mmine, fun _ => False, fun _ => False⟩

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

/-- `mV`'s only object is `mC`. -/
theorem mV_only {c : Nat} {o : Obj} (h : mV.heap c = some o) : c = 0x40 ∧ o = mC := by
  have := mem_of_lookup h
  simp only [ml, List.mem_singleton, Prod.mk.injEq] at this
  exact this

theorem mdisc : Discipline mQ mhf ms where
  inv := show GlobalInv mV mheld [] [] from
    ⟨globalCount_of_check (l := ml) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mmine q + 0 ≤ mheld q
    simp only [mmine, mheld, heldOf, List.lookup]
    by_cases e : q = 0x40
    · subst e; decide
    · have e' : (q == 0x40) = false := beq_false_of_ne e
      simp [e']
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [ms])
  pendingEdge _ _ h := absurd h (by simp [ms])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem mlaid : ms.Laid A mhf := mwf.laid.laidOff

theorem mtoks : ms.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ms, mV] at hb

theorem nil_view (V : AllocView) : V = { V with heap := fun c => (V.heap c).map fun o =>
    ({ o.1 with rc := incIter o.1.rc (([] : List Nat).count c) }, o.2) } := by
  cases V with
  | mk heap pending blocks =>
    congr 1; funext c; cases h : heap c <;> simp [h, incIter]

/-- `apply_oversat`'s increments of no fixed argument change nothing. -/
theorem mOverCall : OverCall false 0x40 mHdr 0x1000 1 [] 24 ms.g.V ms.g.rd mV mrd := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show mHdr.rc ≠ 1 by decide)]
  have e : (ObjBody.closure 0x1000 1 []).refs = [] := by decide
  rw [e]
  exact ⟨nil_view mV, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩

/-- After the other thread's release: `mC` at `-1`, on the bytes. -/
def mV₁ : AllocView := { mV with heap := mV.heap.setRc 0x40 (-1) }

def mrd₁ : ByteReader := writeBytes mrd 0x40 (rcBytes (-1))

def mC₁ : Obj := (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

theorem mV₁_at : mV₁.heap 0x40 = some mC₁ := by decide

theorem mV₁_only {c : Nat} {o : Obj} (h : mV₁.heap c = some o) : c = 0x40 := by
  by_cases e : c = 0x40
  · exact e
  · simp only [mV₁, LeanHeap.setRc, e, ↓reduceIte] at h; exact (mV_only h).1

theorem mrel : DecRefLive 0x40 mV mrd (.ok (mV₁, mrd₁)) :=
  ⟨mC, -1, rfl, by decide, mC, rfl, rfl,
    fun x hx => writeBytes_writesOnly mrd 0x40 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

/-- After the drop: nothing; `mC`'s block gone. -/
def mV₃ : AllocView := { mV₁ with heap := fun _ => none, blocks := mV₁.blocks.filter fun b => b.1 ∉ [0x40] }

theorem mdel : Deletion mV₁.heap 0x40 [0x40] (fun _ => none) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨mC₁, mV₁_at, ?_⟩
    simp [edgesFrom, mC₁]; decide
  freed _ _ := rfl
  survivors c o hc hcF := absurd (mV₁_only hc) (by simpa using hcF)
  absent _ _ := rfl

theorem mdrop : DecRef 0x40 mV₁ mrd₁ (.ok (mV₃, mrd₁)) :=
  ⟨mC₁, mV₁_at, by
    show ∃ F H', Deletion mV₁.heap 0x40 F H' ∧ _ ∧ _
    exact ⟨[0x40], fun _ => none, mdel, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩⟩

/-- **A resumed drop that frees** (`OverCall.composeRun`):
`apply_oversat` of `mC` to two scalars, the identity's run nested,
during which another thread releases its reference to `mC`
(`OtherStep.releaseLive`, the callee's frame holding the caller's kept
one); the drop after the call then frees `mC` and its block, its domain
at the code's end (`ResumeDropOK`) met, the entry-decided rest derived.
The caller ends holding nothing. -/
example : ∃ (c p : Nat → Nat) (σ₃ : RunState),
    GRun (OwnStep A mQ mhf) (OtherStep A mQ mhf) c p ms σ₃ ∧ σ₃.g.V = mV₃ ∧
      σ₃.g.V.heap 0x40 = none ∧ σ₃.g.V.blocks = [] ∧ σ₃.mine 0x40 = 0 := by
  obtain ⟨s₁, -, hV, hrd, hm, hheld, hL, hmk₁, -, -, -, -, ht₁, -, hdc, hlc, hk⟩ :=
    OverCall.composeRun (A := A) (Q := mQ) (hf := mhf) (k := 1) (args := [box 0, box 3]) ms
      mOverCall rfl mdisc mlaid mtoks (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_scalars]
        simp only [ms, mmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e])
      (fun _ h => h.elim) (fun _ h => h) (fun h => absurd h (by decide)) (fun _ _ _ h => h.elim)
      (fun h => nomatch h) (fun _ _ h => h.elim)
  obtain ⟨K, hLK, hK⟩ := hL rfl
  let a : Nat → Nat := argRefs ([] ++ [box 0, box 3].take 1)
  have ha : ∀ q, a q = 0 := fun q => by simp only [a, List.nil_append]; exact argRefs_take q
  have hm40 : s₁.mine 0x40 = 1 := by rw [hm]; decide
  have hh40 : s₁.g.held 0x40 = 2 := by rw [hheld]; decide
  have hκV : (s₁.callee a).g.V = mV := hV
  have hκrd : (s₁.callee a).g.rd = mrd := hrd
  have hstep := OtherStep.releaseLive (A := A) (s := s₁.callee a) hdc hlc ht₁ (a := 0x40) (o := mC) (rc' := -1)
    (by show a 0x40 + (mhf 0x40 + (s₁.mine 0x40 - a 0x40)) + s₁.g.markHeld 0x40 < s₁.g.held 0x40
        rw [GState.markHeld_nil (by rw [hmk₁]; rfl), ha, hm40, hh40]; decide)
    (GState.not_reserved_nil (by show s₁.g.marks = []; rw [hmk₁]; rfl) _)
    (by rw [hκV]; rfl) (by decide) (by decide)
    (.inl (by show 0 < a 0x40 + (mhf 0x40 + (s₁.mine 0x40 - a 0x40)); rw [ha, hm40]; decide))
    (by rw [hκV, hκrd]; exact mrel) (fun h => h.elim)
  have hite : (if (rawCount mC.1.rc).isSome ∧ (-1 : Int) = mC.1.rc then [InFlight.skippedDrop 0x40]
      else []) = [] := by decide
  rw [hite, List.append_nil] at hstep
  obtain ⟨σ₃, -, hV₃, -, -, -, hm₃, hrun⟩ := hk (GRun.env hstep (.done _))
    (GState.callIdle_nil (show s₁.g.marks = [] by rw [hmk₁]; rfl))
    (by
      show OverReturn false 0x40 mHdr 24 mrd mV₁ mrd₁ mV₃ mrd₁
      unfold OverReturn
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [iteF (show mHdr.rc ≠ 1 by decide)]
      exact mdrop)
    (fun _ _ => by
      refine ⟨fun x hx c _ _ => ?_, fun c _ oc hoc => ?_, fun b ob hb _ hob => ?_⟩
      · -- the ledger is `apply_oversat`'s skips, of untracked counts: there are none
        have hx' : x ∈ K := by
          have : x ∈ s₁.g.L := hx
          rw [hLK] at this; simpa [ms] using this
        obtain ⟨-, o, ho, hu, -⟩ := hK x hx'
        obtain ⟨-, rfl⟩ := mV_only ho
        exact absurd hu (by decide)
      · obtain rfl := mV₁_only hoc
        rw [mV₁_at] at hoc; cases hoc
        exact ⟨by simp [AllocBacked, mC₁, mV₁, mV, Obj.extent]; decide, fun h => absurd rfl h⟩
      · exact absurd (mV₁_only hob) hb)
  refine ⟨_, _, σ₃, hrun, hV₃, by rw [hV₃]; rfl, by rw [hV₃]; decide, ?_⟩
  rw [hm₃]
  show a 0x40 + (s₁.mine 0x40 - a 0x40) - _ = 0
  rw [ha, hm40]; decide

/-! ## `lean_apply_2` of a shared captured closure, end to end

`sC` (count 2, its fixed argument `K`) applied to `box 0` and `B`
(`ApplyAux.nestRun`): `apply_oversat` increments `K` and calls a code
that drops its first argument and returns its second, a scalar (`dSpec`,
its run tied to its outcome at the entry `OverEntry` names,
`CodeRunsAt`, the drop's domain derived there); `sC` is dropped from 2 to 1 after
the call (`ResumeDropOK` met at the code's end: the drop exhausts
nothing); the result, a scalar, is applied to `B`, which the scalar arm
drops from `-2` to `-1` (`DecEachDom` met at the state `OverExit`
names). -/

/-- A code of two arguments that drops the first and returns the second,
a scalar. -/
def dSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ ∃ w, args = [w, r] ∧ IsScalar r ∧
        DecRef w V rd (.ok (V', rd'))
    | .abort => False

def dSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some dSpec else none

/-- A drop of a count it does not exhaust exhausts nothing. -/
theorem no_exhaust {H : LeanHeap} {a : Nat} {o : Obj} (ho : H a = some o)
    (hn : (rcKind o.1.rc).logical ≠ some 1) (c : Nat) : ¬ DropExhausts H a c := fun hc => by
  obtain ⟨o', ho', h1⟩ := hc.root
  rw [ho] at ho'; cases ho'; exact hn h1

/-- Such a drop changes no other object. -/
theorem dec_keep {a x : Nat} {V V' : AllocView} {rd rd' : ByteReader} {o : Obj}
    (h : DecRef a V rd (.ok (V', rd'))) (ho : V.heap a = some o)
    (hn : (rcKind o.1.rc).logical ≠ some 1) (hx : x ≠ a) : V'.heap x = V.heap x :=
  DecRef.heap_eq_of_not_touches h fun
    | .inl e => hx e
    | .inr ⟨b, _, hb, _, _⟩ => no_exhaust ho hn b hb

theorem sInc_B : sInc.heap 0x300 = some B := by decide

theorem sInc_C : sInc.heap 0x380 = some C := by decide

/-- `dSpec`'s run from any entry at `sInc` holding `K` and a scalar:
the drop of `K`, its domain derived at the entry; `P` is asked at the
drop's end. -/
theorem dRuns {hf : Nat → Nat} {κ : RunState} {P : Nat → RunState → Prop} (rd₀ : ByteReader)
    (hP : ∀ V₂ rd₂ t, DecRef 0x200 sInc rd₀ (.ok (V₂, rd₂)) → t.g.V = V₂ → t.g.rd = rd₂ →
      P (box 0) t) :
    CodeRunsAt A Q hf κ dSpec ([0x200] ++ [box 0, 0x300].take 1) sInc rd₀ P := by
  intro hdC hlC _ hidle hV hrd hm htok _ g V₂ rd₂ hpost
  obtain ⟨obs, -, w, hw, -, hdec⟩ := hpost
  have hw' : [0x200, box 0] = [w, g] := hw
  simp only [List.cons.injEq, and_true] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hxs : ∀ q, argRefs ([0x200] ++ [box 0, 0x300].take 1) q = single 0x200 q := fun q => by
    show argRefs [0x200, box 0] q = _
    rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
    simp [argRefs]
  have hnK := no_exhaust (H := sInc.heap) sInc_K (by decide)
  have h1 : 1 ≤ κ.mine 0x200 := by rw [hm, hxs]; simp [single]
  have hdom := hdC.dropPreGlobal hlC (a := 0x200) h1
    (fun _ _ c hc => absurd hc (by rw [hV]; exact hnK c))
    (fun c hc => absurd hc (by rw [hV]; exact hnK c))
  have hdec' : DecRef 0x200 κ.g.V κ.g.rd (.ok (V₂, rd₂)) := by rw [hV, hrd]; exact hdec
  have hkeep : ∀ x, x ≠ 0x200 → V₂.heap x = sInc.heap x := fun x hx =>
    dec_keep hdec sInc_K (by decide) hx
  obtain ⟨L', hcal⟩ := OwnStep.decRefRun (A := A) (Q := Q) (hf := hf) (env := OtherStep A Q hf)
    _ hdom hdec' h1 (fun x _ hq _ _ => by
      rw [hV]; exact hkeep x (by rcases hq with rfl | rfl <;> decide)) hidle
  refine ⟨_, _, _, hcal, rfl, rfl, funext fun q => ?_, htok, hidle, hP V₂ rd₂ _ hdec rfl rfl⟩
  show κ.mine q - single 0x200 q = resultRefs (box 0) q
  rw [hm, hxs]; simp [resultRefs, box_isScalar]

/-- The views and bytes after `sC`'s drop and after `B`'s. -/
def sV₃ : AllocView := { VK with heap := VK.heap.setRc 0x100 1 }

def srd₃ : ByteReader := writeBytes rdK 0x100 (rcBytes 1)

def sV₄ : AllocView := { sV₃ with heap := sV₃.heap.setRc 0x300 (-1) }

def srd₄ : ByteReader := writeBytes srd₃ 0x300 (rcBytes (-1))

theorem sDecK : DecRef 0x200 sInc rdInc (.ok (VK, rdK)) := by
  refine ⟨_, sInc_K, ?_⟩
  simp only [K2, decRef_st (show (1 : Int) < 2 by decide)]
  simp only [show ¬ ((2 : Int) - 1 = 2) by decide, ↓reduceIte]
  exact ⟨_, sInc_K, rfl, fun x hx => writeBytes_writesOnly _ 0x200 (rcBytes 1) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem sOverReturn : OverReturn false 0x100 sHdr 32 rdInc VK rdK sV₃ srd₃ := by
  unfold OverReturn
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show sHdr.rc ≠ 1 by decide)]
  refine ⟨_, VK_f, ?_⟩
  simp only [sC, sHdr, decRef_st (show (1 : Int) < 2 by decide)]
  simp only [show ¬ ((2 : Int) - 1 = 2) by decide, ↓reduceIte]
  exact ⟨_, VK_f, rfl, fun x hx => writeBytes_writesOnly _ 0x100 (rcBytes 1) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem sV₃_B : sV₃.heap 0x300 = some B := by decide

theorem sDecB : DecRef 0x300 sV₃ srd₃ (.ok (sV₄, srd₄)) := by
  refine ⟨_, sV₃_B, ?_⟩
  simp only [B, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, sV₃_B, rfl, fun x hx => writeBytes_writesOnly _ 0x300 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- `lean_apply_2(sC, box 0, B)`. -/
theorem sApply (E : RuntimeEnv A) :
    ApplyAux dSpecs E 3 0x100 [box 0, 0x300] V rd (.ok (box 0, sV₄, srd₄)) := by
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  refine ⟨sHdr, 0x1000, 2, [0x200], rfl, ?_⟩
  simp only [show applyCase [0x200].length 2 [box 0, 0x300].length = .over false by decide]
  refine ⟨dSpec, rfl, 32, sInc, rdInc, sOverCall, trivial,
    .inr ⟨box 0, VK, rdK, sV₃, srd₃, ⟨⟨[], none⟩, rfl, 0x200, rfl, box_isScalar 0, sDecK⟩,
      sOverReturn, ?_⟩⟩
  rw [iteT (box_isScalar 0)]
  refine ⟨rfl, ?_⟩
  show DecEach [0x300] sV₃ srd₃ sV₄ srd₄
  simp only [DecEach]
  rw [iteF (show ¬ IsScalar 0x300 by decide)]
  exact ⟨sV₄, srd₄, sDecB, rfl, rfl⟩

/-- Its domain, every arm's met. -/
theorem sDom (E : RuntimeEnv A) : ApplyDom A Q caller dSpecs E 3 s 0x100 [box 0, 0x300] := by
  simp only [ApplyDom]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  intro hdr fn ar fixed ho
  rw [show s.g.V.heap 0x100 = some sC from rfl] at ho
  cases ho
  simp only [show applyCase [0x200].length 2 [box 0, 0x300].length = .over false by decide]
  refine ⟨fun q hq h0 _ => hcom_C q hq h0, fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ w hw hq => ?_, fun h => (nomatch h),
    fun _ _ h => absurd h (notQ (by decide) (by decide)), fun spec hS n V₀ rd₀ hoc s₁ _ => ?_⟩
  · rw [sRefs, List.mem_singleton] at hw; subst hw
    exact absurd hq (notQ (by decide) (by decide))
  simp only [dSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have hV₀ : V₀ = sInc := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show sHdr.rc ≠ 1 by decide), sRefs] at hoc
    exact hoc.1
  subst hV₀
  refine dRuns rd₀ fun V₂ rd₂ t hdecK htV htrd => ?_
  have hf₂ : V₂.heap 0x100 = some sC := by
    rw [dec_keep hdecK sInc_K (by decide) (by decide)]; exact sInc_f
  -- the drop of `sC` after the call exhausts nothing
  have hnoF := no_exhaust hf₂ (by decide)
  refine ⟨fun _ _ => ?_, fun V₃ rd₃ hret τ hOX => ?_⟩
  · have hno : ∀ c, ¬ DropExhausts t.g.V.heap 256 c := by rw [htV]; exact hnoF
    exact ⟨fun _ _ c hc => absurd hc (hno c), fun c hc => absurd hc (hno c),
      fun b _ _ hb => absurd hb (hno b)⟩
  have hτV : τ.g.V = V₃ := by obtain ⟨_, _, _, _, -, -, -, rfl⟩ := hOX; rfl
  have hdecF : DecRef 0x100 V₂ rd₂ (.ok (V₃, rd₃)) := by
    unfold OverReturn at hret
    simp only [Bool.false_eq_true, ↓reduceIte] at hret
    rw [iteF (show sHdr.rc ≠ 1 by decide), htV, htrd] at hret
    exact hret
  have hk : ∀ x, x ≠ 0x100 → x ≠ 0x200 → τ.g.V.heap x = sInc.heap x := fun x h1 h2 => by
    rw [hτV, dec_keep hdecF hf₂ (by decide) h1, dec_keep hdecK sInc_K (by decide) h2]
  have hB : τ.g.V.heap 0x300 = some B := by rw [hk _ (by decide) (by decide)]; exact sInc_B
  have hC : τ.g.V.heap 0x380 = some C := by rw [hk _ (by decide) (by decide)]; exact sInc_C
  have hno := no_exhaust hB (by decide)
  rw [iteT (box_isScalar 0)]
  show DecEachDom A Q caller τ [0x300]
  simp only [DecEachDom]
  rw [iteF (show ¬ IsScalar 0x300 by decide)]
  refine ⟨⟨fun _ _ c hc => absurd hc (hno c), fun c hc => absurd hc (hno c),
    fun x ox hq hx hpos => ?_⟩, fun _ _ _ _ _ => trivial⟩
  rcases hq with rfl | rfl
  · rw [hB] at hx; cases hx; exact absurd hpos (by decide)
  · rintro (e | ⟨b, -, hb, -, -⟩)
    · exact absurd e (by decide)
    · exact hno b hb

/-- **`lean_apply_2` of the shared captured closure as one caller run**
(`ApplyAux.nestRun`): the code's run (an own drop of `K`) and the scalar
arm's drop of `B` (an own drop of an object argument) in one run, `sC`
left at count 1 and the call holding none of the three. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A Q caller) (OtherStep A Q caller) c p s u ∧ u.g.V = sV₄ ∧ u.g.rd = srd₄ ∧
      u.mine 0x100 = 0 ∧ u.mine 0x300 = 0 ∧ u.mine 0x380 = 1 := by
  obtain ⟨c, p, u, hrun, hV, hrd, hm, -⟩ := ApplyAux.nestRun 3 s (sApply E) (sDom E) disc laid toks (GState.callIdle_nil rfl)
    (fun q => by
      refine cases4 (P := fun q => argRefs [0x100, box 0, 0x300] q ≤ s.mine q) (by decide)
        (by decide) (by decide) (by decide) (fun q h => ?_) q
      obtain ⟨-, h2, h3, -⟩ := h
      rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0),
        argRefs_cons_obj (by decide)]
      simp [argRefs, single, h2, h3])
  have hr : ∀ q, resultRefs (box 0) q = 0 := fun q => by simp [resultRefs, box_isScalar]
  refine ⟨c, p, u, hrun, hV, hrd, ?_, ?_, ?_⟩
  · have := hm 0x100; rw [hr] at this
    have : argRefs [0x100, box 0, 0x300] 0x100 = 1 := by decide
    have : s.mine 0x100 = 1 := by decide
    omega
  · have := hm 0x300; rw [hr] at this
    have : argRefs [0x100, box 0, 0x300] 0x300 = 1 := by decide
    have : s.mine 0x300 = 1 := by decide
    omega
  · have := hm 0x380; rw [hr] at this
    have : argRefs [0x100, box 0, 0x300] 0x380 = 0 := by decide
    have : s.mine 0x380 = 1 := by decide
    omega

/-! ## Two successive drops, the second freeing

`DecEach.ownRun` of `[mC, mC]`, the call holding both references to
`mC` (count `-2`): the first drop takes it to `-1`, the second frees it.
The second drop's domain (`DecEachDom`) is asked at the state the first
leaves, its ledger the entry's and that drop's skips (`DropSkips`):
none, the count having changed. -/

def qs : RunState :=
  ⟨⟨mV, mrd, mheld, [], [], [], [], [], []⟩, mheld, fun _ => False, fun _ => False⟩

theorem qdisc : Discipline mQ mhf qs where
  inv := show GlobalInv mV mheld [] [] from
    ⟨globalCount_of_check (l := ml) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mheld q + 0 ≤ mheld q
    omega
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [qs])
  pendingEdge _ _ h := absurd h (by simp [qs])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem qlaid : qs.Laid A mhf := mwf.laid.laidOff

theorem qdec : DecRef 0x40 mV mrd (.ok (mV₁, mrd₁)) := by
  refine ⟨mC, rfl, ?_⟩
  simp only [mC, mHdr, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, rfl, rfl, fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- `qdec`'s view is the only one a drop of `mC` there leaves. -/
theorem qdec_view {V₁ : AllocView} {rd₁ : ByteReader} (h : DecRef 0x40 mV mrd (.ok (V₁, rd₁))) :
    V₁ = mV₁ := by
  obtain ⟨o, ho, h⟩ := h
  rw [show mV.heap 0x40 = some mC from rfl] at ho; cases ho
  simp only [mC, mHdr, show decRef (-2) = some (-1) by decide] at h
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte] at h
  obtain ⟨o', ho', hV, -⟩ := h
  rw [show mV.heap 0x40 = some mC from rfl] at ho'; cases ho'
  exact hV

theorem qdom : DecEachDom A mQ mhf qs [0x40, 0x40] := by
  have hno := no_exhaust (H := mV.heap) (a := 0x40) (o := mC) rfl (by decide)
  simp only [DecEachDom]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  refine ⟨⟨fun _ _ c hc => absurd hc (hno c), fun c hc => absurd hc (hno c), fun _ _ h => h.elim⟩,
    fun V₁ rd₁ L₂ hdec hS => ?_⟩
  obtain rfl := qdec_view hdec
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  have hex : ∀ c, DropExhausts mV₁.heap 0x40 c → c = 0x40 := fun c hc =>
    DropExhausts.eq_of_refs_nil mV₁_at rfl hc
  refine ⟨⟨fun x hx c hc ht => ?_, fun c hc oc hoc => ?_, fun _ _ h => h.elim⟩, fun _ _ _ _ _ => trivial⟩
  · -- the first drop's skips: none, its count changed and nothing deleted
    obtain rfl := hex c hc
    have hx' : x ∈ L₂ := by simpa [qs] using hx
    rcases hS with ⟨o, o', ho, ho', hL⟩ | ⟨F, hF, -, -⟩
    · rw [show qs.g.V.heap 0x40 = some mC from rfl] at ho; cases ho
      rw [mV₁_at] at ho'; cases ho'
      rw [hL] at hx'; simp [mC, mHdr, mC₁] at hx'
    · have h0 : (0x40 : Nat) ∈ F := List.mem_of_mem_head? hF.head
      have := hF.freed _ h0
      rw [mV₁_at] at this; cases this
  · obtain rfl := hex c hc
    rw [mV₁_at] at hoc; cases hoc
    exact ⟨by simp [AllocBacked, mC₁, mV₁, mV, Obj.extent]; decide, fun h => absurd rfl h,
      fun _ _ h => by cases h⟩

/-- **Two drops in turn, the second freeing** (`DecEach.ownRun`). -/
example : ∃ (c : Nat → Nat) (u : RunState),
    GRun (OwnStep A mQ mhf) (OtherStep A mQ mhf) c (fun _ => 0) qs u ∧ u.g.V = mV₃ ∧
      u.g.V.heap 0x40 = none ∧ u.mine 0x40 = 0 := by
  obtain ⟨c, u, hrun, hV, -, hm, -, -⟩ := DecEach.ownRun (A := A) qs
    (show DecEach [0x40, 0x40] mV mrd mV₃ mrd₁ from ⟨mV₁, mrd₁, qdec, mV₃, mrd₁, mdrop, rfl, rfl⟩)
    qdom qdisc qlaid (GState.callIdle_nil rfl) (fun q => by
      show argRefs [0x40, 0x40] q ≤ mheld q
      by_cases e : q = 0x40
      · subst e; decide
      · have e' : (0x40 : Nat) ≠ q := fun h => e h.symm
        simp [argRefs, e'])
  refine ⟨c, u, hrun, hV, by rw [hV]; rfl, ?_⟩
  have := hm 0x40
  have : argRefs [0x40, 0x40] 0x40 = 2 := by decide
  have : qs.mine 0x40 = 2 := by decide
  omega

/-! ## A release beside a marking's parked reference

`mC` at count `-2` again, its two references now a marking's parked one
(a marking in progress, reserving nothing yet) and another thread's;
the call holds none. The other thread's release (`OtherStep.releaseLive`)
is beside the parked reference (`markHeld` is 1, `held` 2), and leaves
it parked: the step keeps the discipline. -/

/-- A marking that parks one reference to `mC`. -/
def pk : Marking where
  root := 0x40
  res := []
  todo := []
  cap := 0
  reqs := []
  done := []
  parked := heldOf [(0x40, 1)]

def ps : RunState :=
  ⟨⟨mV, mrd, mheld, [], [], [], [], [], [pk]⟩, fun _ => 0, fun _ => False, fun _ => False⟩

theorem ps_markHeld (q : Nat) : ps.g.markHeld q = heldOf [(0x40, 1)] q := by
  simp [GState.markHeld, Marking.foreign, ps, pk]

theorem ps_not_reserved (x : Nat) : ¬ ps.g.Reserved x := fun ⟨r, hr, hx⟩ => by
  simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx

theorem ps_not_marked (x : Nat) : ¬ ps.g.Marked x := fun ⟨r, hr, hx⟩ => by
  simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx

theorem ps_idle : ps.g.CallIdle := fun r hr => by
  simp only [ps, List.mem_singleton] at hr; subst hr; rfl

theorem pdisc : Discipline mQ mhf ps where
  inv := show GlobalInv mV mheld [] [] from
    ⟨globalCount_of_check (l := ml) (by decide), fun _ h => by cases h⟩
  markHeld_le q := by
    rw [ps_markHeld]
    show 0 + 0 + heldOf [(0x40, 1)] q ≤ mheld q
    simp only [mheld, heldOf, List.lookup]
    by_cases e : q = 0x40
    · subst e; decide
    · have e' : (q == 0x40) = false := beq_false_of_ne e
      simp [e']
  committed _ h := h.elim
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [ps])
  pendingEdge _ _ h := absurd h (by simp [ps])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (ps_not_reserved _)
  marked r hr _ x hx := by
    simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx
  reservedLive _ h := absurd h (ps_not_reserved _)
  disjoint := by simp [ps, pk]
  reservedPrivate _ h := absurd h (ps_not_reserved _)
  markedShared _ h := absurd h (ps_not_marked _)
  markedHidden _ h := absurd h (ps_not_marked _)
  callParked := ps_idle.callParked_le _
  callMark := ps_idle.callMark
  callOne := ps_idle.callOne

theorem plaid : ps.Laid A mhf := mwf.laid.laidOff

theorem ptoks : ps.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ps, mV] at hb

/-- **Another thread's release beside a parked reference**: an
`OtherStep` (`OtherStep.releaseLive`, `markHeld` 1), keeping the
discipline, the marking and its parked reference. -/
example : ∃ t : RunState, OtherStep A mQ mhf (single 0x40) (fun _ => 0) ps t ∧
    Discipline mQ mhf t ∧ t.g.V = mV₁ ∧ t.g.held 0x40 = 1 ∧ t.g.markHeld 0x40 = 1 := by
  have hstep := OtherStep.releaseLive (A := A) (s := ps) pdisc plaid ptoks (a := 0x40) (o := mC)
    (rc' := -1) (by rw [ps_markHeld]; decide) (ps_not_reserved _) rfl (by decide) (by decide)
    (.inr ⟨by decide, ps_not_marked _⟩) mrel (fun h => h.elim)
  refine ⟨_, hstep, (hstep.discipline pdisc).2.1, rfl, by decide, ?_⟩
  exact ps_markHeld 0x40

/-! ## A release during the code, at the entry `apply_oversat` builds

`rC`, a capture-free protected closure of a code, multi-threaded at
`-3`: one reference each the caller's frame's, the call's and another
thread's. `apply_oversat` of `rC` to two scalars keeps it over the call;
the code's contract (`relSpec`) returns its scalar argument with the
other thread's reference released (`-2`), and `rC` is dropped to `-1`
after the call. At the entry `OverEntry` names, the callee's frame holds
two references to `rC` (the caller's frame's and the call's kept one),
so the release is another thread's step (`OtherStep.releaseLive`) and
`CodeRunsAt` holds there. An entry of the same view and bytes reached
another way (the caller retains `rC`, then the other thread releases its
own reference, `rRetainRelease`) has the callee's frame holding all
three, and from it no run of the callee leaves `rC` at `-2`
(`r_no_release`): a `CodeRunsAt` asked at every entry of that view and
bytes reached from `rs` could not be met. -/

def rHdr : ObjHdr := ⟨-3, 0, 0, Layout.tagClosure⟩
def rC : Obj := (rHdr, .closure 0x1000 1 [])

def rl : List (Nat × Obj) := [(0x40, rC)]

def rV : AllocView := ⟨.ofList rl, [], [(0x40, 24)]⟩

def rrd : ByteReader := readerOf rl

def rheld : Nat → Nat := heldOf [(0x40, 3)]

def rmine : Nat → Nat := heldOf [(0x40, 1)]

def rhf : Nat → Nat := heldOf [(0x40, 1)]

def rQ : Nat → Prop := fun q => q = 0x40

def rs : RunState := ⟨⟨rV, rrd, rheld, [], [], [], [], [], []⟩, rmine, fun _ => False, fun _ => False⟩

/-- A code of one argument, a scalar, which it returns, during which
another thread releases a reference to `rC`. -/
def relSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r] ∧ IsScalar r ∧
        DecRefLive 0x40 V rd (.ok (V', rd'))
    | .abort => False

def relSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some relSpec else none

theorem rwf : rV.WF A rrd := by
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

theorem rV_at : rV.heap 0x40 = some rC := rfl

/-- A count of one address: `n` at `0x40`, none elsewhere. -/
theorem heldOf_one (n : Nat) {q : Nat} (e : q ≠ 0x40) : heldOf [(0x40, n)] q = 0 := by
  have e' : (q == 0x40) = false := beq_false_of_ne e
  simp [heldOf, List.lookup, e']

/-- The discipline at a state of `rV` and `rrd`, holding `mine` and
whose caller's frame holds `hf` of `rC`'s three references. -/
theorem rdisc_of {mine hf : Nat} (h : mine + hf ≤ 3) (hf1 : 0 < hf) :
    Discipline rQ (heldOf [(0x40, hf)])
      ⟨⟨rV, rrd, rheld, [], [], [], [], [], []⟩, heldOf [(0x40, mine)], fun _ => False, fun _ => False⟩ where
  inv := show GlobalInv rV rheld [] [] from
    ⟨globalCount_of_check (l := rl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    by_cases e : q = 0x40
    · subst e; simp [heldOf, List.lookup, rheld]; omega
    · simp only [heldOf_one _ e, rheld]; simp
  committed := RunState.committed_of_nil rfl fun q hq _ => by
    subst hq; simp [heldOf, List.lookup, rheld]; omega
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha; exact .root (by simp [heldOf, List.lookup]; omega)
  owned a o ha ho h := by
    subst ha; rw [show rV.heap 0x40 = some rC from rfl] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp)
  pendingEdge _ _ h := absurd h (by simp)
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem rdisc : Discipline rQ rhf rs := rdisc_of (mine := 1) (hf := 1) (by decide) (by decide)

theorem rlaid : rs.Laid A rhf := rwf.laid.laidOff

theorem rtoks : rs.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [rs, rV] at hb

theorem rRefs : (ObjBody.closure 0x1000 1 []).refs = [] := by decide

theorem rOverCall : OverCall false 0x40 rHdr 0x1000 1 [] 24 rV rrd rV rrd := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs]
  exact ⟨nil_view rV, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩

/-- After the other thread's release, and after the drop. -/
def rV₁ : AllocView := { rV with heap := rV.heap.setRc 0x40 (-2) }

def rrd₁ : ByteReader := writeBytes rrd 0x40 (rcBytes (-2))

def rV₃ : AllocView := { rV₁ with heap := rV₁.heap.setRc 0x40 (-1) }

def rrd₃ : ByteReader := writeBytes rrd₁ 0x40 (rcBytes (-1))

def rC₁ : Obj := (⟨-2, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

theorem rV₁_at : rV₁.heap 0x40 = some rC₁ := by decide

theorem rrel : DecRefLive 0x40 rV rrd (.ok (rV₁, rrd₁)) :=
  ⟨rC, -2, rfl, by decide, rC, rfl, rfl,
    fun x hx => writeBytes_writesOnly rrd 0x40 (rcBytes (-2)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem rdrop : DecRef 0x40 rV₁ rrd₁ (.ok (rV₃, rrd₃)) := by
  refine ⟨_, rV₁_at, ?_⟩
  simp only [rC₁, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, rV₁_at, rfl, fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem rOverReturn : OverReturn false 0x40 rHdr 24 rrd rV₁ rrd₁ rV₃ rrd₃ := by
  unfold OverReturn
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show rHdr.rc ≠ 1 by decide)]
  exact rdrop

/-- `lean_apply_2(rC, box 0, box 3)`. -/
theorem rApply (E : RuntimeEnv A) :
    ApplyAux relSpecs E 3 0x40 [box 0, box 3] rV rrd (.ok (box 0, rV₃, rrd₃)) := by
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  refine ⟨rHdr, 0x1000, 1, [], rfl, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨relSpec, rfl, 24, rV, rrd, rOverCall, trivial,
    .inr ⟨box 0, rV₁, rrd₁, rV₃, rrd₃, ⟨⟨[], none⟩, rfl, rfl, box_isScalar 0, rrel⟩, rOverReturn, ?_⟩⟩
  rw [iteT (box_isScalar 0)]
  refine ⟨rfl, ?_⟩
  first | trivial | (simp [DecEach, box_isScalar]) | exact ⟨rfl, rfl⟩

/-- Its domain, every arm's met: the code's run is the other thread's
release, at the entry `OverEntry` names. -/
theorem rDom (E : RuntimeEnv A) : ApplyDom A rQ rhf relSpecs E 3 rs 0x40 [box 0, box 3] := by
  simp only [ApplyDom]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [rs, rV_at] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨fun q hq h0 _ => absurd h0 (by subst hq; decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ w hw => (by rw [rRefs] at hw; cases hw), fun h => (nomatch h),
    fun _ _ _ => (by decide), fun spec hS n V₀ rd₀ hoc s₁ hOE => ?_⟩
  simp only [relSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have hV₀ : V₀ = rV := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteF (show rHdr.rc ≠ 1 by decide), rRefs] at hoc
    exact hoc.1.trans (nil_view rV).symm
  subst hV₀
  -- the entry `OverEntry` names: `rs`'s counts, the ledger `apply_oversat`'s skips, none (no
  -- fixed argument to increment)
  obtain ⟨-, K, raw', mt, hK, -, rfl⟩ := hOE
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, hK⟩ := hK
  rw [rs, rV_at] at ho; cases ho
  obtain rfl : K = [] := by rw [hK]; decide
  have ha : ∀ q, argRefs [box 0] q = 0 := argRefs_take
  have h0 : ∀ q, argRefs ([] : List Nat) q = 0 := fun q => by simp [argRefs]
  intro hd hl ht hidle hV hrd hm htok _ g V₂ rd₂ hpost
  obtain ⟨obs, -, hg, -, hrel⟩ := hpost
  have hg' : [box 0] = [g] := hg
  simp only [List.cons.injEq, and_true] at hg'
  subst hg'
  have hV₂ : V₂ = rV₁ := by
    obtain ⟨o, rc', ho, hdec, o', ho', hV', -⟩ := hrel
    rw [rV_at] at ho ho'; cases ho; cases ho'
    rw [show decRef rC.1.rc = some (-2) by decide] at hdec; cases hdec
    exact hV'
  have hstep := OtherStep.releaseLive (A := A) hd hl ht (a := 0x40) (o := rC) (rc' := -2)
    (by simp [RunState.callee, RunState.calleeHf, GState.markHeld_nil, ha, h0, rs, rheld, rmine, rhf,
          heldOf, List.lookup, rHdr])
    (GState.not_reserved_nil rfl _) (by rw [hV]; rfl) (by decide) (by decide)
    (.inl (by simp [RunState.callee, RunState.calleeHf, ha, h0, rs, rmine, rhf, heldOf, List.lookup, rHdr]))
    (by rw [hV, hrd]; exact hrel)
    (fun _ _ => by
      simp [RunState.callee, RunState.calleeHf, GState.markHeld_nil, ha, h0, rs, rheld, rmine, rhf,
        heldOf, List.lookup, rHdr])
  refine ⟨_, _, _, .env hstep (.done _), rfl, rfl, funext fun q => ?_, htok, hidle, ?_, ?_⟩
  · rw [show _ = argRefs [box 0] q from congrFun hm q, ha]
    simp [resultRefs, box_isScalar]
  · -- the drop after the call, from `-2`, exhausts nothing
    intro _ _
    have hno : ∀ c, ¬ DropExhausts V₂.heap 0x40 c := by
      rw [hV₂]; exact no_exhaust rV₁_at (by decide)
    exact ⟨fun _ _ c hc => absurd hc (hno c), fun c hc => absurd hc (hno c),
      fun b _ _ hb => absurd hb (hno b)⟩
  · intro V₃ rd₃ _ τ _
    rw [iteT (box_isScalar 0)]
    show DecEachDom A rQ rhf τ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial

/-- **A release during the code, at the entry `apply_oversat` builds**
(`ApplyAux.nestRun`): the code's run another thread's release, `rC`
dropped to `-1` after the call, the call holding none of it. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A rQ rhf) (OtherStep A rQ rhf) c p rs u ∧ u.g.V = rV₃ ∧
      u.g.V.heap 0x40 = some (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 []) ∧
      u.mine 0x40 = 0 := by
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ := ApplyAux.nestRun 3 rs (rApply E) (rDom E) rdisc rlaid rtoks (GState.callIdle_nil rfl)
    (fun q => by
      rw [argRefs_cons_obj (by decide), argRefs_scalars]
      by_cases e : q = 0x40
      · subst e; decide
      · simp [single, e])
  refine ⟨c, p, u, hrun, hV, by rw [hV]; decide, ?_⟩
  have h40 := hm 0x40
  rw [argRefs_cons_obj (by decide), argRefs_scalars] at h40
  have : resultRefs (box 0) 0x40 = 0 := by simp [resultRefs, box_isScalar]
  have : rs.mine 0x40 = 1 := by decide
  simp [single] at h40; omega

/-- `rC` after the call's retain: at `-4`, on the bytes. -/
def rVi : AllocView := { rV with heap := fun c => (rV.heap c).map fun o =>
    ({ o.1 with rc := incIter o.1.rc ([0x40].count c) }, o.2) }

def rrdi : ByteReader := writeBytes rrd 0x40 (rcBytes (-4))

def rCi : Obj := (⟨-4, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

theorem rVi_at : rVi.heap 0x40 = some rCi := by decide

theorem rV_none {c : Nat} (h : c ≠ 0x40) : rV.heap c = none := by
  cases e : rV.heap c with
  | none => rfl
  | some o =>
    have := mem_of_lookup e
    simp only [rl, List.mem_singleton, Prod.mk.injEq] at this
    exact absurd this.1 h

/-- The call's retain, `lean_inc` of `rC`. -/
theorem rInc : IncEach [0x40] rs.g.V rs.g.rd rVi rrdi := by
  refine ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩
  · exact writeBytes_writesOnly rrd 0x40 (rcBytes (-4)) x
      (by have := hx 0x40 rC rfl (by decide); simpa [rcBytes] using this)
  · by_cases h : c = 0x40
    · subst h
      rw [show rs.g.V.heap 0x40 = some rC from rfl] at hc
      cases hc
      rw [show incIter rC.1.rc ([0x40].count 0x40) = -4 by decide]
      exact writeBytes_bytesAt _ _ _
    · have h0 : [0x40].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      rw [h0] at hne; exact absurd rfl hne

/-- Then the other thread's release of its own reference: back to `rV`
and `rrd`. -/
theorem rRelBack : DecRefLive 0x40 rVi rrdi (.ok (rV, rrd)) := by
  have hH : rV.heap = rVi.heap.setRc 0x40 (-3) := funext fun c => by
    by_cases h : c = 0x40
    · subst h; decide
    · simp only [LeanHeap.setRc, h, ↓reduceIte, rVi, rV_none h, Option.map_none]
  refine ⟨rCi, -3, rVi_at, by decide, rCi, rVi_at, ?_, fun x hx => ?_, by decide⟩
  · show (⟨rV.heap, rV.pending, rV.blocks⟩ : AllocView) = _
    rw [hH]; rfl
  · exact (writeBytes_writesOnly rrd 0x40 (rcBytes (-4)) x (by simpa [rcBytes] using hx)).symm

/-- **The same view and bytes, reached another way**: from `rs`, the
call retains `rC` (an own step) and the other thread releases its own
reference (`OtherStep.releaseLive`): the view and bytes are `rs`'s, the
call holds two references to `rC`, and the callee's frame at an entry
there, its argument a scalar, holds all three. -/
theorem rRetainRelease : ∃ (c p : Nat → Nat) (t : RunState),
    GRun (OwnStep A rQ rhf) (OtherStep A rQ rhf) c p rs t ∧ t.g.V = rV ∧ t.g.rd = rrd ∧
      t.mine 0x40 = 2 ∧ Discipline rQ rhf t ∧ t.g.CallIdle := by
  have hX : ¬ (0x40 ∈ rs.g.D ∨ ¬ Visible rhf rs 0x40) := fun h =>
    h.elim (fun h => by cases h) fun hn => hn (.root (.inl (by decide)))
  obtain ⟨K₁, -, hK₁, -, hrun₁⟩ := OwnStep.incEachRun (A := A) (Q := rQ) (hf := rhf)
    (env := OtherStep A rQ rhf) [0x40] rs rInc rdisc.inv (GState.callIdle_nil rfl) fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw
      refine ⟨fun h => (by cases h), AllocView.LaidOff.countWordAt rlaid rfl hX,
        AllocView.LaidOff.countApart rlaid (rfl : rs.g.V.heap 0x40 = some rC),
        OwnedReach.root (Or.inl (by decide)), fun _ o ho => ?_⟩
      rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho; cases ho; decide
  have hd₁ := (hrun₁.call rdisc).1
  have hl₁ := hrun₁.laid rdisc rlaid
  have ht₁ := hrun₁.tokens rdisc rlaid rtoks
  have hK0 : K₁.count (.incPending 0x40) = 0 := List.count_eq_zero.mpr fun hx => by
    obtain ⟨⟨c, e | e⟩, -⟩ := hK₁ _ hx <;> cases e
  have hstep := OtherStep.releaseLive (A := A) hd₁ hl₁ ht₁ (a := 0x40) (o := rCi) (rc' := -3)
    (by rw [GState.markHeld_nil rfl]; simp [rs, rmine, rhf, rheld, heldOf, List.lookup])
    (GState.not_reserved_nil rfl _) rVi_at
    (by decide) (by decide) (.inl (by simp [rs, rmine, rhf, heldOf, List.lookup])) rRelBack
    (fun _ _ => by
      rw [GState.markHeld_nil rfl]
      simp [hK0, rs, rmine, rhf, rheld, heldOf, List.lookup])
  have hrun := hrun₁.append (.env hstep (.done _))
  refine ⟨_, _, _, hrun, rfl, rfl, by simp [rs, rmine, heldOf, List.lookup], (hrun.call rdisc).1,
    GState.callIdle_nil rfl⟩

/-- From an entry at `rV` whose callee's frame holds all three of `rC`'s
references, no run of the callee leaves `rC` at `-2`: no other thread
holds one to release (`GRun.call`'s `Rely`). -/
theorem r_no_release {hf c p : Nat → Nat} {κ t : RunState} (hd : Discipline rQ hf κ)
    (h3 : hf 0x40 = 3) (hκ : κ.g.V = rV)
    (hrun : GRun (OwnStep A rQ hf) (OtherStep A rQ hf) c p κ t)
    {o : Obj} (ht : t.g.V.heap 0x40 = some o) : o.1.rc ≠ -2 := by
  obtain ⟨-, -, -, -, hR⟩ := hrun.call hd
  obtain ⟨-, hc⟩ := hR 0x40 rfl
  obtain ⟨-, hrc⟩ := hc _ _ (by rw [hκ]; rfl) ht
  have h := (hrc.of_neg (by rw [show rC.1.rc = -3 from rfl]; decide)).2
  rw [h3, show rC.1.rc = -3 from rfl] at h
  have := h (by decide)
  omega

/-- **The entry `CodeRunsAt` is no longer asked at**: a caller run from
`rs` reaches `rs`'s view and bytes with the callee's entry there, its
argument a scalar, in the discipline, its frame holding all three of
`rC`'s references; from it no run of the callee reaches `relSpec`'s
outcome, `rC` at `-2`. A `CodeRunsAt` asked at every entry of the
call's view and bytes reached from `rs` would ask it there. -/
example : ∃ (c p : Nat → Nat) (t : RunState),
    GRun (OwnStep A rQ rhf) (OtherStep A rQ rhf) c p rs t ∧ t.g.V = rV ∧ t.g.rd = rrd ∧
      Discipline rQ (t.calleeHf rhf (argRefs [box 0])) (t.callee (argRefs [box 0])) ∧
      ∀ (c' p' : Nat → Nat) (u : RunState),
        GRun (OwnStep A rQ (t.calleeHf rhf (argRefs [box 0])))
          (OtherStep A rQ (t.calleeHf rhf (argRefs [box 0]))) c' p' (t.callee (argRefs [box 0])) u →
        ∀ o, u.g.V.heap 0x40 = some o → o.1.rc ≠ -2 := by
  obtain ⟨c, p, t, hrun, hV, hrd, hm, hd, hti⟩ := rRetainRelease
  have ha : ∀ q, argRefs [box 0] q = 0 := argRefs_take
  have hdc := hd.callee (a := argRefs [box 0]) (fun q => by rw [ha]; exact Nat.zero_le _) hti
    (fun q hq h0 _ => absurd h0 (by subst hq; decide))
  refine ⟨c, p, t, hrun, hV, hrd, hdc, fun c' p' u hu o ho => r_no_release hdc ?_ hV hu ho⟩
  show rhf 0x40 + (t.mine 0x40 - argRefs [box 0] 0x40) = 3
  rw [hm, ha]; decide

/-! ## A parked reference after the composition, outside its states

Codex's round-3 example (P2). `B` at `0x300`, protected, the caller's
frame holding none of its references but retaining it through `kP`,
an object the frame holds: the call holds one reference to `B`, another
thread the other, and one increment of it is pending, so the call
keeping it over a call is committed (`1 + 0 + 1 ≤ 2`).
`lean_apply_2(eC, gC, box 3)`: `apply_oversat` of the exclusive identity
closure `eC` returns `gC`, a shared closure of the identity, which is
then applied to `box 3`, keeping `B`. `ApplyDom` asks the second round's
commitment at the state `OverExit` names, where it holds (`kDom₂`,
`kDom`). From that state, reached by the composed run
(`OverCall.composeRun`) from a laid-out state of the discipline,
another thread's split marking can start (`MarkSplit.start`) on a
private object of its own (`kW`), parking its reference to `B` and
changing none of the view, the bytes, the call's references, the
thread's counts and the ledger (`kStartStep`, an `OtherStep`); there the
second round's commitment fails (`1 + 1 + 1 ≤ 2`, `kParked_not_dom`), so
a continuation asked at every state a caller run reaches with the
return's view and counts could not be met. -/

def gHdr : ObjHdr := ⟨2, 0, 0, Layout.tagClosure⟩
def gC : Obj := (gHdr, .closure 0x1000 1 [])

/-- The marking thread's private object. -/
def kW : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

/-- The object the caller's frame holds, which retains `B`. -/
def kP : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x300] [])

def kl : List (Nat × Obj) := [(0x40, eC), (0x100, gC), (0x300, B), (0x380, kW), (0x500, kP)]

def kV : AllocView := ⟨.ofList kl, [], [(0x40, 24), (0x100, 24), (0x300, 8), (0x380, 8), (0x500, 16)]⟩

def krd : ByteReader := readerOf kl

def kQ : Nat → Prop := fun q => q = 0x300

def kheldL : List (Nat × Nat) := [(0x40, 1), (0x100, 2), (0x300, 2), (0x380, 1), (0x500, 1)]

def kmineL : List (Nat × Nat) := [(0x40, 1), (0x100, 1), (0x300, 1)]

def khfL : List (Nat × Nat) := [(0x100, 1), (0x500, 1)]

def khf : Nat → Nat := heldOf khfL

def ks : RunState :=
  ⟨⟨kV, krd, heldOf kheldL, [.incPending 0x300], [], [], [], [], []⟩, heldOf kmineL,
    fun _ => False, fun _ => False⟩

theorem kV_f : kV.heap 0x40 = some eC := rfl

theorem gRefs : (ObjBody.closure 0x1000 1 []).refs = [] := by decide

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

/-- The counts of the fixture's addresses alone. -/
theorem heldOf_keys {l : List (Nat × Nat)} {q : Nat}
    (hl : ∀ p ∈ l, p.1 ∈ [0x40, 0x100, 0x300, 0x380, 0x500])
    (hq : q ∉ [0x40, 0x100, 0x300, 0x380, 0x500]) : heldOf l q = 0 := by
  unfold heldOf
  cases e : l.lookup q with
  | none => rfl
  | some v => exact absurd (hl _ (mem_of_lookup e)) hq

theorem kle (q : Nat) : heldOf kmineL q + khf q ≤ heldOf kheldL q := by
  by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [khf, heldOf_keys (by decide) h, heldOf_keys (by decide) h]; exact Nat.zero_le _

theorem kB : kV.heap 0x300 = some B := by decide

theorem kdisc : Discipline kQ khf ks where
  inv := show GlobalInv kV (heldOf kheldL) [.incPending 0x300] [] from
    ⟨globalCount_of_check (l := kl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl kle
  committed := RunState.committed_of_nil rfl fun q hq h => by
    subst hq; exact absurd h (by decide)
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := absurd h (by simp [ks])
  undercount _ _ _ _ _ h := by simp [ks] at h
  retained a o ha _ _ := by
    subst ha
    exact .edge (y := 0x500) (o := kP) (.root (by decide)) (by decide) (by decide) trivial
  owned a o ha ho h := by
    subst ha; rw [show ks.g.V.heap 0x300 = some B from kB] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [ks])
  pendingEdge _ _ h := absurd h (by simp [ks])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem klaid : ks.Laid A khf := kwf.laid.laidOff

theorem ktoks : ks.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ks, kV] at hb

theorem kOverCall : OverCall false 0x40 eHdr 0x1000 1 [] 24 ks.g.V ks.g.rd (kV.retire 0x40 24) krd := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteT (show eHdr.rc = 1 from rfl)]
  exact ⟨by decide, by decide, rfl, rfl⟩

/-- The view after `apply_oversat`: `eC` retired, then freed. -/
def kV₃ : AllocView := { kV.retire 0x40 24 with pending := (kV.retire 0x40 24).pending.erase (0x40, 24) }

/-- The identity's run on one argument, from any entry: no step. -/
theorem idRuns_one {hf : Nat → Nat} {Q : Nat → Prop} {κ : RunState} {P : Nat → RunState → Prop}
    {x : Nat} (hP : P x κ) (V₀ : AllocView) (rd₀ : ByteReader) : CodeRunsAt A Q hf κ idSpec [x] V₀ rd₀ P := by
  intro _ _ _ hidle hV hrd hm htok _ g V₂ rd₂ hpost
  obtain ⟨obs, -, hg, rfl, rfl⟩ := hpost
  simp only [List.cons.injEq, and_true] at hg
  subst hg
  refine ⟨_, _, κ, .done _, hV, hrd, ?_, htok, hidle, hP⟩
  rw [hm]; funext q
  rw [argRefs_cons_result]; simp [argRefs]

/-- The second round's domain at a state of `gC` with `B`'s counts as
at the return and no reference to it parked. -/
theorem kDom₂ (E : RuntimeEnv A) {τ : RunState} (hV : τ.g.V.heap 0x100 = some gC)
    (hm : τ.mine 0x300 = 1) (hh : τ.g.held 0x300 = 2) (hL : τ.g.L.count (.incPending 0x300) = 1)
    (hp : τ.g.markHeld 0x300 = 0) : ApplyDom A kQ khf idSpecs E 1 τ 0x100 [box 3] := by
  simp only [ApplyDom]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  intro hdr fn ar fixed ho
  have e := ho.symm.trans hV
  cases e
  simp only [show applyCase ([] : List Nat).length 1 [box 3].length = .exact by decide]
  refine ⟨fun q hq _ _ => ?_, ⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw => ?_,
    fun h => absurd (show (0x100 : Nat) = 0x300 from h) (by decide), fun hx => ?_⟩⟩,
    fun spec hS V₁ rd₁ _ s₁' _ => ?_⟩
  · subst hq; omega
  · rw [gRefs] at hw; cases hw
  · have hI : (τ.g.V.heap.incEach []) 0x100 = some gC := by simp [LeanHeap.incEach, hV, incIter]
    exact absurd hx (no_exhaust hI (by decide) _)
  · simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    exact idRuns_one trivial V₁ rd₁

/-- The second round's commitment fails at a state of `gC` where a
marking parks a reference to `B`. -/
theorem kParked_not_dom (E : RuntimeEnv A) {τ : RunState} (hV : τ.g.V.heap 0x100 = some gC)
    (hm : τ.mine 0x300 = 1) (hh : τ.g.held 0x300 = 2) (hL : τ.g.L.count (.incPending 0x300) = 1)
    (hp : τ.g.markHeld 0x300 = 1) : ¬ ApplyDom A kQ khf idSpecs E 1 τ 0x100 [box 3] := by
  intro h
  simp only [ApplyDom] at h
  rw [iteF (show ¬ IsScalar 0x100 by decide)] at h
  have h1 := h _ _ _ _ hV
  simp only [show applyCase ([] : List Nat).length 1 [box 3].length = .exact by decide] at h1
  have := h1.1 0x300 rfl rfl (by rw [hm]; decide)
  omega

/-- The domain of `lean_apply_2(eC, gC, box 3)`, the second round's
at the state `OverExit` names. -/
theorem kDom (E : RuntimeEnv A) : ApplyDom A kQ khf idSpecs E 2 ks 0x40 [0x100, box 3] := by
  simp only [ApplyDom]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [ks, kV_f] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [0x100, box 3].length = .over false by decide]
  refine ⟨fun q hq _ _ => ?_, fun _ h => absurd (show (0x40 : Nat) = 0x300 from h) (by decide),
    fun _ => ⟨fun x hx ht => ?_, fun h => (nomatch h)⟩, fun h => absurd rfl h, fun h => (nomatch h),
    fun _ h => absurd rfl h, fun spec hS n V₀ rd₀ hoc s₁ hOE => ?_⟩
  · subst hq; rw [GState.markHeld_nil rfl]; decide
  · simp only [ks, List.mem_singleton] at hx; subst hx; exact absurd ht (by decide)
  simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  have hV₀ : V₀ = kV.retire 0x40 n := by
    unfold OverCall at hoc
    simp only [Bool.false_eq_true, ↓reduceIte] at hoc
    rw [iteT (show eHdr.rc = 1 from rfl)] at hoc
    exact hoc.2.2.1
  subst hV₀
  -- the entry `OverEntry` names: `ks`'s counts less `eC`, the ledger `ks`'s (an exclusive
  -- closure's retirement records no skip)
  obtain ⟨-, K, raw', mt, hK, -, rfl⟩ := hOE
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho, hK⟩ := hK
  rw [ks, kV_f] at ho; cases ho
  obtain rfl : K = [] := by rw [hK]; decide
  have hK0 : (ks.g.L ++ []).count (InFlight.incPending 0x300) = 1 := by decide
  refine idRuns_one ⟨fun _ h => absurd rfl h, fun V₃ rd₃ hret σ₃ hOX => ?_⟩ _ rd₀
  have hV₃ : V₃.heap = (kV.retire 0x40 n).heap := by
    unfold OverReturn at hret
    simp only [Bool.false_eq_true, ↓reduceIte] at hret
    rw [iteT (show eHdr.rc = 1 from rfl)] at hret
    rw [hret.2.2.1]; rfl
  -- the state `OverExit` names: the ledger the code's end's, no marking
  obtain ⟨L'', raw'', resv'', mt'', -, -, hL'', rfl⟩ := hOX
  have hL₃ := hL'' (by decide)
  subst hL₃
  refine kDom₂ E ?_ ?_ ?_ hK0 (GState.markHeld_nil rfl _)
  · rw [hV₃]; simp [AllocView.retire, LeanHeap.erase]; rfl
  · simp [RunState.resume, RunState.callee, ks, kmineL, heldOf, List.lookup, single, argRefs, eHdr]
  · simp [RunState.resume, RunState.callee, ks, kheldL, heldOf, List.lookup, single, argRefs, eHdr]

/-- What owning edges reach stays within a set holding the roots and
closed under them. -/
theorem kreach_sub {H : LeanHeap} {L : List InFlight} {P roots S : Nat → Prop}
    (hr : ∀ r, roots r → S r)
    (he : ∀ y o x, S y → H y = some o → L.count (.stale y x) < o.2.refs.count x → S x) {x : Nat}
    (h : OwnedReach H L P roots x) : S x := by
  induction h with
  | root h => exact hr _ h
  | edge _ ho hlt _ ih => exact he _ _ _ ih ho hlt

/-- The marking another thread starts at `kW`, parking its references to
`kW` and to `B`. -/
def kmark : Marking :=
  ⟨0x380, [0x380], [0x380], markWorklistInline, [], [], false, heldOf [(0x380, 1), (0x300, 1)], false⟩

theorem kV₃_heap (c : Nat) : kV₃.heap c = if c = 0x40 then none else kV.heap c := rfl

/-- Nothing refers to `kW`. -/
theorem kW_unref {y : Nat} {o : Obj} (h : kV₃.heap y = some o) : o.2.refs.count 0x380 = 0 := by
  rw [kV₃_heap] at h
  split at h
  · cases h
  · have key : ∀ p ∈ kl, p.2.2.refs.count 0x380 = 0 := by decide
    exact key _ (mem_of_lookup h)

theorem kMS : MarkSet isUnshared kV₃.heap 0x380 [0x380] where
  nodup := by decide
  sound := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    exact .root (show kV₃.heap 0x380 = some kW by decide) rfl
  root := fun _ _ _ => by simp
  closed := fun c hc o ho b hb => by
    simp only [List.mem_singleton] at hc; subst hc
    rw [show kV₃.heap 0x380 = some kW by decide] at ho; cases ho
    simp [kW, ObjBody.refs, ObjBody.fields] at hb

/-- **Another thread's marking starts after the return** (`MarkSplit.start`):
from a global state at `kV₃`, `krd`, `B` at its return counts and no
marking, the marking of `kW` parking a reference to `B`. -/
theorem kStart {g : GState} (hV : g.V = kV₃) (hrd : g.rd = krd) (hheld : g.held 0x380 = 1)
    (hD : g.D = []) (hmk : g.marks = []) :
    MarkSplit A kQ g { g with marks := g.marks ++ [kmark] } := by
  have hw : g.V.heap 0x380 = some kW := by rw [hV]; decide
  have hMS : MarkSet isUnshared g.V.heap 0x380 [0x380] := by rw [hV]; exact kMS
  -- `kW`'s count word, from `kV`'s layout: `kV₃` has fewer objects, blocks and pending blocks
  have hcw : CountWordAt A g.V g.rd 0x380 := by
    obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := kwf.countWordAt (show kV.heap 0x380 = some kW by decide)
    rw [hV, hrd]
    refine ⟨o, by rw [kV₃_heap]; exact ho, h1, h2, h3, h4, fun hne => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h5 hne
    refine ⟨fun d od hd hne' => a1 d od ?_ hne', fun q hq => ?_, fun b hb hne' => a3 b ?_ hne'⟩
    · rw [kV₃_heap] at hd; split at hd; · cases hd
      exact hd
    · simp [kV₃, AllocView.retire, kV] at hq
    · simp only [kV₃, AllocView.retire, List.mem_filter] at hb; exact hb.1
  refine .start (parked := heldOf [(0x380, 1), (0x300, 1)]) hw rfl (by decide) hMS
    ⟨.inr (by simp [LeanHeap.Live, hw]), fun M _ c _ o ho sz fs => ?_⟩
    (fun x hx => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl hcw
  · rw [hV, kV₃_heap] at ho
    split at ho
    · cases ho
    · have key : ∀ p ∈ kl, ∀ sz fs, p.2.2 ≠ .sealed .external sz fs := by
        intro p hp sz fs; simp only [kl, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [eC, gC, B, kW, kP]
      exact key _ (mem_of_lookup ho) sz fs
  simp only [List.mem_singleton] at hx; subst hx
  refine ⟨show ¬ (0x380 : Nat) = 0x300 by decide, by rw [hD]; exact List.not_mem_nil,
    GState.not_reserved_nil hmk _, ?_,
    fun h => kreach_sub (S := fun _ => False) (fun r h => by rw [hD] at h; cases h)
      (fun _ _ _ h _ _ => h) h⟩
  -- unparked, `kW` is reached by nothing: its one reference is parked, and nothing refers to it
  intro h
  have := kreach_sub (S := fun x => x ≠ 0x380) (fun r hr e => ?_) (fun y o x _ hy hlt e => ?_) h
  · exact this rfl
  · subst e
    rcases hr with h | ⟨⟨o, ho, h0⟩, -⟩
    · simp only [GState.allParked, hmk, List.nil_append, List.map_singleton] at h
      rw [hheld] at h; simp [kmark, heldOf, List.lookup] at h
    · simp only at ho; rw [hw] at ho; cases ho; exact absurd h0 (by decide)
  · subst e
    simp only at hy; rw [hV] at hy
    rw [kW_unref hy] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- **The marking's start, another thread's step** (`OtherStep`,
`EnvStep.walk` of `kStart`): from a run state at `kV₃` and `krd`, no
marking, `kW` neither the call's nor its caller's, and the parked
references beside the call's and its caller's, the start changes nothing
but the markings, so every obligation of another thread's step is met. -/
theorem kStartStep {σ : RunState} (hV : σ.g.V = kV₃) (hrd : σ.g.rd = krd)
    (hD : σ.g.D = []) (hmk : σ.g.marks = []) (hW : σ.mine 0x380 = 0) (hW1 : σ.g.held 0x380 = 1)
    (hle : ∀ q, σ.mine q + khf q + heldOf [(0x380, 1), (0x300, 1)] q ≤ σ.g.held q)
    (hE : ∀ r b, σ.g.L.count (.edgeInc r b) = 0) :
    OtherStep A kQ khf (fun _ => 0) (fun _ => 0) σ
      ⟨{ σ.g with marks := σ.g.marks ++ [kmark] }, σ.mine, σ.mineTok, σ.hfTok⟩ := by
  have hpk : ∀ q, ({ σ.g with marks := σ.g.marks ++ [kmark] } : GState).markHeld q =
      heldOf [(0x380, 1), (0x300, 1)] q := fun q => by simp [GState.markHeld, Marking.foreign, hmk, kmark]
  have hw : σ.g.V.heap 0x380 = some kW := by rw [hV]; decide
  refine ⟨.walk (kStart hV hrd hW1 hD hmk), fun q => ?_, fun q hq h0 => ?_, rfl, fun x hx => ?_, fun x o' y hx hlt => ?_,
    fun x o _ _ hne => absurd rfl hne, fun x o o' y hx hx' hlt => ?_, rfl, rfl,
    fun _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩, fun y z _ _ hne => absurd rfl hne,
    fun x hx => absurd hx (GState.not_reserved_nil hmk x), fun x hx _ => ?_,
    fun r b hr => absurd hr (by rw [hE]; exact Nat.lt_irrefl 0), by rw [hmk]; rfl⟩
  · show 0 + σ.mine q + khf q + GState.markHeld { σ.g with marks := σ.g.marks ++ [kmark] } q ≤ _
    rw [hpk]; have := hle q; omega
  · subst hq; exact absurd h0 (by decide)
  · rcases hx with hx | hx
    · exact absurd rfl hx
    · exact absurd hx (Nat.lt_irrefl 0)
  · simp only at hx; rw [hx] at hlt; simp at hlt
  · simp only at hx'; rw [hx] at hx'; cases hx'; exact absurd hlt (Nat.lt_irrefl _)
  -- what the marking reserves, `kW`, the call does not see
  obtain ⟨r, hr, hxr⟩ := hx
  simp only [hmk, List.nil_append, List.mem_singleton] at hr; subst hr
  simp only [kmark, List.mem_singleton] at hxr; subst hxr
  intro h
  have := kreach_sub (S := fun x => x ≠ 0x380) (fun r hr e => ?_) (fun y o x _ hy hlt e => ?_) h
  · exact this rfl
  · subst e
    rcases hr with h | ⟨⟨o, ho, h0, -⟩, -⟩
    · rw [hW] at h; simp [khf, khfL, heldOf, List.lookup] at h
    · rw [hw] at ho; cases ho; exact absurd h0 (by decide)
  · subst e
    rw [hV] at hy
    rw [kW_unref hy] at hlt; exact absurd hlt (Nat.not_lt_zero _)

/-- **The parked state is reached, and `ApplyDom` fails there**: from
`ks` (laid out, in the discipline), the composed run of `apply_oversat`
(`OverCall.composeRun`, the identity's run nested) reaches the state
`OverExit` names, where the second round's domain holds; another
thread's marking then starts there (`kStartStep`, an `OtherStep`), and
at the end of that longer caller run (the same view, bytes, references,
counts and ledger, a reference to `B` parked) the second round's
commitment fails. -/
example (E : RuntimeEnv A) : ∃ (c p c' p' : Nat → Nat) (σ₃ τ : RunState),
    GRun (OwnStep A kQ khf) (OtherStep A kQ khf) c p ks σ₃ ∧
      ApplyDom A kQ khf idSpecs E 1 σ₃ 0x100 [box 3] ∧
      GRun (OwnStep A kQ khf) (OtherStep A kQ khf) c' p' ks τ ∧
      τ.g.V = σ₃.g.V ∧ τ.g.rd = σ₃.g.rd ∧ τ.mine = σ₃.mine ∧ τ.g.held = σ₃.g.held ∧
      τ.g.L = σ₃.g.L ∧ ¬ ApplyDom A kQ khf idSpecs E 1 τ 0x100 [box 3] := by
  obtain ⟨s₁, hOE, hV, hrd, -, -, hL, hmk₁, -, -, -, -, -, -, -, -, hk⟩ :=
    OverCall.composeRun (A := A) (Q := kQ) (hf := khf) (k := 1) (args := [0x100, box 3]) ks
      kOverCall rfl kdisc klaid ktoks (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 3)]
        by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
        · have h1 : q ≠ 0x100 := fun e => h (by simp [e])
          have h2 : q ≠ 0x40 := fun e => h (by simp [e])
          simp [argRefs, single, h1, h2])
      (fun q hq _ _ => by subst hq; rw [GState.markHeld_nil rfl]; decide)
      (fun _ h => absurd (show (0x40 : Nat) = 0x300 from h) (by decide))
      (fun _ => ⟨fun x hx ht => by
        simp only [ks, List.mem_singleton] at hx; subst hx; exact absurd ht (by decide),
        fun h => (nomatch h)⟩)
      (fun h => absurd rfl h) (fun h => nomatch h) (fun _ h => absurd rfl h)
  have hidle₁ : s₁.g.CallIdle := GState.callIdle_nil (by rw [hmk₁]; rfl)
  obtain ⟨K, hLK, hK⟩ := hL rfl
  obtain ⟨-, K₁, raw₁, mt₁, -, -, rfl⟩ := hOE
  have hret : OverReturn false 0x40 eHdr 24 krd (kV.retire 0x40 24) krd kV₃ krd := by
    unfold OverReturn
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [iteT (show eHdr.rc = 1 from rfl)]
    exact ⟨by simp [AllocView.retire, kV], fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨σ₃, hOX, hV₃, hrd₃, -, -, hm₃, hrun⟩ := hk (GRun.done _) hidle₁ hret
    (fun _ h => absurd rfl h)
  obtain ⟨L₃, raw₃, resv₃, mt₃, -, -, hL₃, hσ₃⟩ := hOX
  have hL₃' : L₃ = ks.g.L ++ K₁ := hL₃ (by decide)
  have hK0 : σ₃.g.L.count (.incPending 0x300) = 1 := by
    rw [hσ₃]
    show L₃.count _ = 1
    have hLK' : ks.g.L ++ K₁ = ks.g.L ++ K := hLK
    rw [hL₃', hLK', List.count_append]
    have : K.count (.incPending 0x300) = 0 := List.count_eq_zero.mpr fun hx => by
      obtain ⟨⟨c, e | e⟩, -⟩ := hK _ hx <;> cases e
    rw [this]; decide
  have hmk₃ : σ₃.g.marks = [] := by rw [hσ₃]; rfl
  have hD₃ : σ₃.g.D = [] := by rw [hσ₃]; rfl
  have hg : σ₃.g.V.heap 0x100 = some gC := by rw [hV₃]; decide
  -- the call's references and the thread's counts at the return
  have hmine : ∀ q, σ₃.mine q = heldOf kmineL q - single 0x40 q := fun q => by
    rw [hm₃]
    simp only [RunState.resume, RunState.callee]
    by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    · have e1 : q ≠ 0x40 := fun e => h (by simp [e])
      have e2 : q ≠ 0x100 := fun e => h (by simp [e])
      have z : heldOf kmineL q = 0 := heldOf_keys (by decide) h
      simp only [z, ks, single_ne e1]
      simp [argRefs, Ne.symm e2]
  have hheld : ∀ q, σ₃.g.held q = heldOf kheldL q - single 0x40 q := fun q => by
    rw [hσ₃]
    simp only [RunState.resume, RunState.callee]
    by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    · have e1 : q ≠ 0x40 := fun e => h (by simp [e])
      have z : heldOf kheldL q = 0 := heldOf_keys (by decide) h
      simp only [z, ks, single_ne e1]
      simp [argRefs]
  have hle : ∀ q, σ₃.mine q + khf q + heldOf [(0x380, 1), (0x300, 1)] q ≤ σ₃.g.held q := fun q => by
    rw [hmine, hheld]
    by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [khf, heldOf_keys (by decide) h, heldOf_keys (by decide) h, heldOf_keys (by decide) h]
      omega
  have hm₃' : σ₃.mine 0x300 = 1 := by rw [hmine]; decide
  have hh₃ : σ₃.g.held 0x300 = 2 := by rw [hheld]; decide
  have hE : ∀ r b, σ₃.g.L.count (.edgeInc r b) = 0 := fun r b => by
    rw [hσ₃]
    show L₃.count _ = 0
    have hLK' : ks.g.L ++ K₁ = ks.g.L ++ K := hLK
    rw [hL₃', hLK', List.count_append]
    have : K.count (.edgeInc r b) = 0 := List.count_eq_zero.mpr fun hx => by
      obtain ⟨⟨c, e | e⟩, -⟩ := hK _ hx <;> cases e
    rw [this]; simp [ks]
  have hstep := kStartStep hV₃ hrd₃ hD₃ hmk₃ (by rw [hmine]; decide) (by rw [hheld]; decide) hle hE
  refine ⟨_, _, _, _, σ₃, _, hrun, kDom₂ E hg hm₃' hh₃ hK0 (GState.markHeld_nil hmk₃ _),
    hrun.append (.env hstep (.done _)), rfl, rfl, rfl, rfl, rfl,
    kParked_not_dom E hg hm₃' hh₃ hK0 ?_⟩
  simp [GState.markHeld, Marking.foreign, hmk₃, kmark, heldOf, List.lookup]

/-- **The exclusive closure's token, pinned**: at every state
`OverEntry` names for `apply_oversat` of `eC` from `ks`, the retired
block is the call's token; at every state `OverExit` names after it,
from any state whose tokens are each recorded once and which holds the
block's, the block is no longer a token, nor the call's (spent). -/
example {V₀ : AllocView} {rd₀ : ByteReader} {s₁ : RunState}
    (h : OverEntry ks false 0x40 eHdr [] 24 V₀ rd₀ s₁) :
    s₁.g.raw = [(0x40, 24)] ∧ s₁.mineTok (0x40, 24) := by
  obtain ⟨-, K, raw', mt, -, hraw, rfl⟩ := h
  rcases hraw with ⟨hn, -⟩ | ⟨-, -, rfl, rfl⟩
  · exact absurd ⟨rfl, rfl⟩ hn
  · exact ⟨rfl, .inr (by simp [ks]), by simp⟩

example {s : RunState} {V₃ : AllocView} {rd₃ : ByteReader} {σ₃ : RunState}
    (hnd : (s.g.raw ++ s.g.resv).Nodup) (hb : (0x40, 24) ∈ s.g.raw)
    (h : OverExit false 0x40 eHdr 24 s V₃ rd₃ σ₃) :
    (0x40, 24) ∉ σ₃.g.raw ++ σ₃.g.resv ∧ ¬ σ₃.mineTok (0x40, 24) := by
  obtain ⟨L', raw', resv', mt, hraw, -, -, rfl⟩ := h
  rcases hraw with ⟨hn, -⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · exact absurd ⟨rfl, rfl⟩ hn
  have h1 : (0x40, 24) ∉ s.g.raw.erase (0x40, 24) := (List.nodup_append.mp hnd).1.not_mem_erase
  have h2 : (0x40, 24) ∉ s.g.resv.erase (0x40, 24) := fun h =>
    (List.nodup_append.mp hnd).2.2 _ hb _ (List.mem_of_mem_erase h) rfl
  have h3 : (0x40, 24) ∉ s.g.raw.erase (0x40, 24) ++ s.g.resv.erase (0x40, 24) := fun h =>
    (List.mem_append.mp h).elim h1 h2
  exact ⟨h3, fun h => h3 h.2⟩

/-- **The entries' ledgers, exact** (Codex round 6 of #110): at the state
`ReleaseEntry` names for an exclusive closure, freed, the ledger is the
caller's, so an alternative run of the same view, bytes and references
(a frozen capture retained, then the closure dropped, adding a
`skippedInc` and a `skippedDrop`) reaches no such state. -/
example {σ s₁ : RunState} {f : Nat} {fixed : List Nat} {V₁ : AllocView} {rd₁ : ByteReader} {o : Obj}
    (ho : σ.g.V.heap f = some o) (h1 : o.1.rc = 1) (h : ReleaseEntry σ f fixed V₁ rd₁ s₁) :
    s₁.g.L = σ.g.L := by
  obtain ⟨-, -, K, ⟨o', ho', hx, -⟩, rfl⟩ := h
  rw [ho] at ho'; cases ho'
  rw [hx h1, List.append_nil]

/-- The same through `apply_oversat` of an exclusive closure, retired: the
ledger is the caller's, so the extra pair's state (the frozen capture
`c`'s skipped increment and skipped drop) is not the entry. -/
example {σ s₁ : RunState} {f n : Nat} {hdr : ObjHdr} {fixed : List Nat} {V₀ : AllocView}
    {rd₀ : ByteReader} {o : Obj} (ho : σ.g.V.heap f = some o) (h1 : o.1.rc = 1)
    (h : OverEntry σ false f hdr fixed n V₀ rd₀ s₁) (c : Nat) :
    s₁.g.L = σ.g.L ∧ ¬ s₁.g.L = σ.g.L ++ [.skippedInc c, .skippedDrop c] := by
  obtain ⟨-, K, raw', mt, hK, -, rfl⟩ := h
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o', ho', rfl⟩ := hK
  rw [ho] at ho'; cases ho'
  simp [h1]

/-- **A shared release's skips, exact**: the release of a shared closure
capturing an object `c` at `LEAN_RC_STICKY`, the drop freeing the
closure, appends exactly `c`'s skipped increment (`lean_inc` of the
frozen count) then its skipped drop (the deletion's decrement of it), in
that order (`ReleaseSkips`: the increments' `incEachList`, then the
drop's `DropSkips`, here a single entry, so its order is fixed too). -/
example {σ s₁ : RunState} {f c fn ar : Nat} {hdr : ObjHdr} {oc : Obj} {V₁ : AllocView}
    {rd₁ : ByteReader} (ho : σ.g.V.heap f = some (hdr, .closure fn ar [c])) (h1 : hdr.rc ≠ 1)
    (hcs : ¬ IsScalar c) (hcf : c ≠ f) (hc : σ.g.V.heap c = some oc)
    (hrc : oc.1.rc = Layout.rcSticky) (hfree : V₁.heap f = none)
    (h : ReleaseEntry σ f [c] V₁ rd₁ s₁) :
    s₁.g.L = σ.g.L ++ [.skippedInc c, .skippedDrop c] := by
  obtain ⟨-, -, K, ⟨o, ho', -, hsh⟩, rfl⟩ := h
  rw [ho] at ho'; cases ho'
  obtain ⟨L₂, rfl, hS⟩ := hsh h1
  have hr : (ObjBody.closure fn ar [c]).refs = [c] := by simp [ObjBody.refs, ObjBody.fields, hcs]
  have hinc : incEachList σ.g.V.heap [c] = [.skippedInc c] := by
    simp only [incEachList, hc, hrc]
    rw [show incSkipped Layout.rcSticky 1 = 1 by decide]; rfl
  simp only [hr, hinc] at hS ⊢
  rcases hS with ⟨-, o₂, -, h₂, -⟩ | ⟨F, hD, hall, hcnt⟩
  · rw [hfree] at h₂; cases h₂
  have hF : ∀ x ∈ F, x = f := fun x hx => by
    refine DropExhausts.eq_of_incEach_refs (oa := (hdr, .closure fn ar [c])) ho (fun c' hc' oc' h' => ?_)
      (by rw [hr]; exact hD.dropExhausts hx)
    rw [hr, List.mem_singleton] at hc'; subst hc'; rw [hc] at h'; cases h'; rw [hrc]
    exact ⟨by decide, by decide⟩
  have hF1 : F = [f] := by
    obtain ⟨hn, hh⟩ := And.intro hD.nodup hD.head
    match F, hn, hh, hF with
    | [_], _, rfl, _ => rfl
    | x :: y :: _, hn, _, hF =>
      have hxy : x = y := (hF x (by simp)).trans (hF y (by simp)).symm
      exact absurd (hxy ▸ List.mem_cons_self) (List.nodup_cons.mp hn).1
  subst hF1
  have hH₁f : (σ.g.V.heap.incEach [c]) f = some ({ hdr with rc := incIter hdr.rc ([c].count f) },
      .closure fn ar [c]) := by simp [LeanHeap.incEach, ho]
  have hskip : ∀ x, deletionSkipped (σ.g.V.heap.incEach [c]) [f] x = if x = c then 1 else 0 := by
    intro x
    simp only [deletionSkipped, edgesFrom, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hH₁f, Option.map_some, Option.getD_some, hr]
    by_cases e : x = c
    · subst e
      simp [LeanHeap.incEach, hc, hrc, hcf, incIter]
      decide
    · cases (σ.g.V.heap.incEach [c]) x <;> simp [Ne.symm e, e]
  have hall' : ∀ b ∈ L₂, b = .skippedDrop c := fun b hb => by
    obtain ⟨x, rfl⟩ := hall b hb
    by_cases e : x = c
    · rw [e]
    · have := hcnt x; rw [hskip, iteF e] at this
      exact absurd (List.count_pos_iff.mpr hb) (by omega)
  have hlen : L₂.length = 1 := by
    rw [← List.count_eq_length.mpr fun b hb => (hall' b hb).symm, hcnt, hskip, iteT rfl]
  rw [List.eq_replicate_iff.mpr ⟨hlen, hall'⟩]
  rfl

/-- **The entries' transitions, checked**: `apply_oversat` of the
exclusive `eC` from `ks` retires it, so no entry has `ks`'s own view
(the closure still an object); its release, a free, leaves no object
at `0x40`, so no release entry has it either. -/
example {n : Nat} {rd₀ : ByteReader} {s₁ : RunState} :
    ¬ OverEntry ks false 0x40 eHdr [] n kV rd₀ s₁ := by
  rintro ⟨⟨fn, ar, ho, hoc⟩, -⟩
  rw [ks, kV_f] at ho; cases ho
  unfold OverCall at hoc
  simp only [Bool.false_eq_true, ↓reduceIte] at hoc
  rw [iteT (show eHdr.rc = 1 from rfl)] at hoc
  have := congrArg (fun V : AllocView => V.heap 0x40) hoc.2.2.1
  simp [AllocView.retire, LeanHeap.erase, kV_f] at this

example {rd₁ : ByteReader} {s₁ : RunState} : ¬ ReleaseEntry ks 0x40 [] kV rd₁ s₁ := by
  rintro ⟨-, ⟨hdr, fn, ar, fixed, ho, hrel⟩, -⟩
  rw [ks, kV_f] at ho; cases ho
  rw [iteT (show eHdr.rc = 1 from rfl)] at hrel
  obtain ⟨-, -, -, -, hV, -⟩ := hrel
  have := congrArg (fun V : AllocView => V.heap 0x40) hV
  simp [AllocView.freeObj, LeanHeap.erase, kV_f] at this

/-- Two objects by the frozen band: `0x100` one increment above
`LEAN_RC_STICKY` (its first increment takes the count there, recording
nothing; later ones are skipped), `0x200` at it. -/
def ordH : LeanHeap := fun c =>
  if c = 0x100 then some ({ B.1 with rc := Layout.rcSticky + 1 }, B.2)
  else if c = 0x200 then some ({ B.1 with rc := Layout.rcSticky }, B.2) else none

/-- **The increments' skips, in order**: `lean_inc` of `0x100`, `0x200`,
`0x100` records the skipped increment of `0x200`, then the second of
`0x100` (its first crosses into the frozen band), in that order, not
`[0x100, 0x200]`'s. -/
example : incEachList ordH [0x100, 0x200, 0x100] = [.skippedInc 0x200, .skippedInc 0x100] ∧
    incEachList ordH [0x100, 0x200, 0x100] ≠ [.skippedInc 0x100, .skippedInc 0x200] := by
  decide

/-- At a shared closure's entry through `apply_oversat`, the ledger is the
caller's followed by exactly those skips: a closure capturing
`[0x100, 0x200, 0x100]` from a state at `ordH`. -/
example {σ s₁ : RunState} {f n : Nat} {hdr : ObjHdr} {V₀ : AllocView} {rd₀ : ByteReader}
    (hH : ∀ c, c ≠ f → σ.g.V.heap c = ordH c) (hf0 : f ≠ 0x100 ∧ f ≠ 0x200) (h1 : hdr.rc ≠ 1)
    (h : OverEntry σ false f hdr [0x100, 0x200, 0x100] n V₀ rd₀ s₁) :
    s₁.g.L = σ.g.L ++ [.skippedInc 0x200, .skippedInc 0x100] := by
  obtain ⟨⟨fn, ar, ho, -⟩, K, raw', mt, hK, -, rfl⟩ := h
  simp only [OverSkips, Bool.false_eq_true, ↓reduceIte] at hK
  obtain ⟨o, ho', rfl⟩ := hK
  rw [ho] at ho'; cases ho'
  have hr : (ObjBody.closure fn ar [0x100, 0x200, 0x100]).refs = [0x100, 0x200, 0x100] := rfl
  have hl : ∀ H : LeanHeap, (∀ c, c ≠ f → H c = ordH c) →
      incEachList H [0x100, 0x200, 0x100] = incEachList ordH [0x100, 0x200, 0x100] := by
    intro H hH'
    have e1 := hH' _ (Ne.symm hf0.1)
    have e2 := hH' _ (Ne.symm hf0.2)
    simp only [incEachList, e1, ordH, ↓reduceIte]
    simp [LeanHeap.setRc, e1, e2, ordH]
  have e : incEachList ordH [0x100, 0x200, 0x100] = [.skippedInc 0x200, .skippedInc 0x100] := by
    decide
  simp only [h1, ↓reduceIte, hr, hl _ hH, e]

end LeanObjectModelTests.OwnApply
