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
  every domain of `ApplyDom` discharged, the second round's at every
  state reached;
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
  its contract at every entry), `sC` dropped to 1 after the call, and
  the scalar result applied to `B`, which the scalar arm drops (an own
  step of an object argument, its domain met at every state reached).
  Its `ResumeDropOK` holds because the drop exhausts nothing; a
  nontrivial one (a drop that frees) is the previous fixture's, through
  `OverCall.composeRun`, not through `ApplyAux.nestRun`;
- two drops in turn, the second freeing (`DecEach.ownRun`), the second's
  domain at the state the first leaves, its ledger that drop's skips;
- another thread's release beside a marking's parked reference
  (`OtherStep.releaseLive`, `markHeld` 1), keeping the discipline.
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
theorem idRuns {P : RunState → Prop} (hP : ∀ t, P t) (V₀ : AllocView) (rd₀ : ByteReader) :
    CodeRunsAt A Q caller s idSpec [box 0] V₀ rd₀ P := by
  intro c p τ _ hV hrd _ _ _ _ g V₂ rd₂ hpost
  obtain ⟨obs, -, hg, rfl, rfl⟩ := hpost
  simp only [List.cons.injEq, and_true] at hg
  subst hg
  refine ⟨_, _, τ.callee (argRefs [box 0]), .done _, hV, hrd, funext fun q => ?_, fun _ h => h, hP _⟩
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
    refine ⟨fun h => (nomatch h), fun _ h => absurd rfl h, fun spec hS n V₀ rd₀ _ => ?_⟩
    simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    refine ⟨idRuns (fun _ _ h => absurd rfl h) V₀ rd₀, fun g V₂ rd₂ V₃' rd₃' _ hpost _ c p τ _ _ _ _ _ => ?_⟩
    obtain ⟨obs, -, hg, -, -⟩ := hpost
    have hg' : [box 0] = [g] := hg
    simp only [List.cons.injEq, and_true] at hg'
    subst hg'
    rw [iteT (box_isScalar 0)]
    show DecEachDom A Q caller τ [box 3]
    simp only [DecEachDom]
    rw [iteT (box_isScalar 3)]
    trivial
  obtain ⟨c, p, u, hrun, hV, hrd, hm, -⟩ := ApplyAux.nestRun 3 s (eApply E) hdom disc laid toks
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
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)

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
  obtain ⟨s₁, hV, hrd, hm, hheld, hL, hmk₁, -, -, -, -, ht₁, -, hdc, hlc, hk⟩ :=
    OverCall.composeRun (A := A) (Q := mQ) (hf := mhf) (k := 1) (args := [box 0, box 3]) ms
      mOverCall rfl mdisc mlaid mtoks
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
  obtain ⟨σ₃, hV₃, -, -, hm₃, hrun⟩ := hk (GRun.env hstep (.done _))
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
its run tied to its outcome at every entry, `CodeRunsAt`, the drop's
domain derived at the callee's entry); `sC` is dropped from 2 to 1 after
the call (`ResumeDropOK` met at the code's end: the drop exhausts
nothing); the result, a scalar, is applied to `B`, which the scalar arm
drops from `-2` to `-1` (`DecEachDom` met at every state reached). -/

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

/-- `dSpec`'s run from every entry at `sInc`: the drop of `K`. -/
theorem dRuns (rd₀ : ByteReader) :
    CodeRunsAt A Q caller s dSpec ([0x200] ++ [box 0, 0x300].take 1) sInc rd₀
      (fun t => True → sHdr.rc ≠ 1 → ResumeDropOK Q t.g 0x100) := by
  intro c p τ _ hV hrd _ hdC hlC _ g V₂ rd₂ hpost
  obtain ⟨obs, -, w, hw, -, hdec⟩ := hpost
  have hw' : [0x200, box 0] = [w, g] := hw
  simp only [List.cons.injEq, and_true] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hxs : ∀ q, argRefs ([0x200] ++ [box 0, 0x300].take 1) q = single 0x200 q := fun q => by
    show argRefs [0x200, box 0] q = _
    rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
    simp [argRefs]
  have hVc : (τ.callee (argRefs ([0x200] ++ [box 0, 0x300].take 1))).g.V = sInc := hV
  have hnK := no_exhaust (H := sInc.heap) sInc_K (by decide)
  have h1 : 1 ≤ argRefs ([0x200] ++ [box 0, 0x300].take 1) 0x200 := by rw [hxs]; simp [single]
  have hdom := hdC.dropPreGlobal hlC (a := 0x200) h1
    (fun _ _ c hc => absurd hc (by rw [hVc]; exact hnK c))
    (fun c hc => absurd hc (by rw [hVc]; exact hnK c))
  have hdec' : DecRef 0x200 (τ.callee (argRefs ([0x200] ++ [box 0, 0x300].take 1))).g.V
      (τ.callee (argRefs ([0x200] ++ [box 0, 0x300].take 1))).g.rd (.ok (V₂, rd₂)) := by
    rw [hVc, show (τ.callee (argRefs ([0x200] ++ [box 0, 0x300].take 1))).g.rd = rd₀ from hrd]
    exact hdec
  have hkeep : ∀ x, x ≠ 0x200 → V₂.heap x = sInc.heap x := fun x hx =>
    dec_keep hdec sInc_K (by decide) hx
  obtain ⟨L', hcal⟩ := OwnStep.decRefRun (A := A) (Q := Q)
    (hf := τ.calleeHf caller (argRefs ([0x200] ++ [box 0, 0x300].take 1)))
    (env := OtherStep A Q (τ.calleeHf caller (argRefs ([0x200] ++ [box 0, 0x300].take 1))))
    _ hdom hdec' h1 fun x _ hq _ _ => by
      rw [hVc]; exact hkeep x (by rcases hq with rfl | rfl <;> decide)
  refine ⟨_, _, _, hcal, rfl, rfl, funext fun q => ?_, fun _ h => h, fun _ _ => ?_⟩
  · show argRefs ([0x200] ++ [box 0, 0x300].take 1) q - single 0x200 q = resultRefs (box 0) q
    rw [hxs]; simp [resultRefs, box_isScalar]
  · have hf : V₂.heap 0x100 = some sC := by rw [hkeep 0x100 (by decide)]; exact sInc_f
    have hno := no_exhaust hf (by decide)
    exact ⟨fun _ _ c hc => absurd hc (hno c), fun c hc => absurd hc (hno c),
      fun b _ _ hb => absurd hb (hno b)⟩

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
    fun _ _ h => absurd h (notQ (by decide) (by decide)), fun spec hS n V₀ rd₀ hoc => ?_⟩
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
  refine ⟨dRuns rd₀, fun g V₂ rd₂ V₃ rd₃ _ hpost hret c p τ _ hτV _ _ _ => ?_⟩
  obtain ⟨obs, -, w, hw, -, hdecK⟩ := hpost
  have hw' : [0x200, box 0] = [w, g] := hw
  simp only [List.cons.injEq, and_true] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hdecF : DecRef 0x100 V₂ rd₂ (.ok (V₃, rd₃)) := by
    unfold OverReturn at hret
    simp only [Bool.false_eq_true, ↓reduceIte] at hret
    rwa [iteF (show sHdr.rc ≠ 1 by decide)] at hret
  have hf₂ : V₂.heap 0x100 = some sC := by
    rw [dec_keep hdecK sInc_K (by decide) (by decide)]; exact sInc_f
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
  obtain ⟨c, p, u, hrun, hV, hrd, hm, -⟩ := ApplyAux.nestRun 3 s (sApply E) (sDom E) disc laid toks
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
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)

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
    qdom qdisc qlaid (fun q => by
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
  simp [GState.markHeld, ps, pk]

theorem ps_not_reserved (x : Nat) : ¬ ps.g.Reserved x := fun ⟨r, hr, hx⟩ => by
  simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx

theorem ps_not_marked (x : Nat) : ¬ ps.g.Marked x := fun ⟨r, hr, hx⟩ => by
  simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx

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
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (ps_not_reserved _)
  marked r hr x hx := by
    simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx
  reservedLive _ h := absurd h (ps_not_reserved _)
  disjoint := by simp [ps, pk]
  reservedPrivate _ h := absurd h (ps_not_reserved _)
  markedShared _ h := absurd h (ps_not_marked _)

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

end LeanObjectModelTests.OwnApply
