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
  contract's outcome, `CodeLiftsAt`, the block freed), then the result,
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
- a protected closure at `-3` whose code's contract is another thread's
  release of it: no legal sequential run (`rel_not_legal`: its
  observation is empty while the view changes), so `CodeLiftsAt` fails
  there, the case of its contract among other threads (met in
  `CallLiftI.lean`, `relSpecI`); and an entry of the same view
  and bytes with the callee's frame holding all three references,
  reached from the same state by a retain and that release, from which
  no run of the callee reaches the release's end (`r_no_release`);
- from a laid-out state of the discipline, the composed run of
  `apply_oversat` (`OverCall.composeRun`) to the state `OverExit` names,
  where the next round's domain holds (`kDom₂`), and another thread's
  marking start there (`MarkSplit.start`, `kStart`) parking the reference
  to a protected object whose increment is pending, which is no other
  thread's step (`OtherStep.notPending`, `kStart_not_other`); and the exclusive closure's retired-block token pinned at every state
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

/-- The identity's contract at any entry, on a word argument: legal
(`CallPost.returnArg`), its one execution's run empty, so its end the
entry (`RunState.lift_entry`), where `P` is asked. -/
theorem idLiftsSeq {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {P : Nat → RunState → Prop} {x : Nat} (hx : x < addrSpace) (hP : P x κ) (V₀ : AllocView)
    (rd₀ : ByteReader) : CodeLiftsAt A Q Q hf E κ idSpec [x] V₀ rd₀ P := by
  intro hd _ _ _ hV hrd hm hmt _
  refine ⟨fun obs out hx' => ?_, fun obs g V₂ rd₂ hex => ?_⟩
  · match out, hx' with
    | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ =>
      simp only [List.cons.injEq, and_true] at h1
      subst h0 h1 h2 h3
      exact ⟨(CallPost.returnArg (l := []) (by simp) hx).sCallPost (obs := ⟨[], none⟩),
        Nat.le_refl 0⟩
  · obtain ⟨rfl, hg, rfl, rfl⟩ := hex
    simp only [List.cons.injEq, and_true] at hg
    subst hg
    refine ⟨⟨[], none⟩, rfl, fun h => absurd rfl h, fun K hK => ?_⟩
    cases hK
    have e : (⟨V₂, rd₂, resultRefs x, [], []⟩ : CallState) = CallState.entry [x] κ.g.V κ.g.rd := by
      rw [hV, hrd]
      simp only [CallState.entry, CallState.mk.injEq, and_true, true_and]
      funext q; rw [argRefs_cons_result]; simp [argRefs]
    rw [e, RunState.lift_entry hm (fun q => by have := hd.held_ge q; omega) hmt]; exact hP

/-- `idLiftsSeq` as the contract among other threads. -/
theorem idLifts {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {P : Nat → RunState → Prop} {x : Nat} (hx : x < addrSpace) (hP : P x κ) (V₀ : AllocView)
    (rd₀ : ByteReader) : ILiftsAt A Ψ Q Q hf E κ idSpec [x] V₀ rd₀ P :=
  (idLiftsSeq hx hP V₀ rd₀).iLiftsAt (fun _ _ _ _ _ => Iff.rfl) fun _ h => h


/-- Every domain of the two rounds, the caller lending nothing for
in-place updates (`ApplyDom A [] Q Q`). -/
theorem eDom (E : RuntimeEnv A) : ApplyDom A [] Q Q caller idSpecs E (fun _ _ => True) 3 s 0x40 [box 0, box 3] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [show s.g.V.heap 0x40 = some eC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false by decide]
  refine ⟨fun _ => notQ (by decide) (by decide),
    fun _ => ⟨StaleOnly.nil _, fun h => nomatch h⟩, fun h => absurd rfl h, ?_⟩
  refine ⟨fun h => (nomatch h), fun _ h => absurd rfl h, fun spec hS n V₀ rd₀ _ s₁ _ => ?_⟩
  simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine idLifts (by decide) ⟨fun _ h => absurd rfl h, fun V₃' rd₃' _ τ _ => ?_⟩ V₀ rd₀
  rw [iteT (box_isScalar 0)]
  refine ⟨?_, fun _ _ _ _ _ => trivial⟩
  show DecEachDom A Q caller τ [box 3]
  simp only [DecEachDom]
  rw [iteT (box_isScalar 3)]
  trivial

/-- **Two rounds of `lean_apply_n` as one caller run**
(`ApplyAux.nestRun`), every domain discharged. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) c p s u ∧ u.g.V = V₃ ∧ u.g.rd = rd ∧
      (∀ q, u.mine q + argRefs [0x40, box 0, box 3] q = s.mine q + resultRefs (box 0) q) ∧
      u.g.V.heap 0x40 = none ∧ u.mine 0x40 = 0 ∧ u.mine 0x300 = 1 := by
  have hdom := eDom E
  obtain ⟨c, p, u, hrun, hV, hrd, hm, -⟩ := ApplyAux.nestRun (fun _ h => h) (fun _ h h' => absurd h h') 3 s (eApply E) hdom disc laid toks (GState.callIdle_nil rfl)
    (fun q => by
      refine cases4 (P := fun q => argRefs [0x40, box 0, box 3] q ≤ s.mine q) (by decide)
        (by decide) (by decide) (by decide) (fun q h => ?_) q
      obtain ⟨h1, -, -, -⟩ := h
      rw [argRefs_cons_obj (by decide), argRefs_scalars]; simp [single, h1])
  have h40 := hm 0x40
  have h300 := hm 0x300
  refine ⟨c, p, u, hrun.of_above, hV, hrd, hm, by rw [hV]; simp [V₃, AllocView.retire, LeanHeap.erase], ?_, ?_⟩
  · rw [argRefs_cons_obj (by decide), argRefs_scalars] at h40
    have : resultRefs (box 0) 0x40 = 0 := by simp [resultRefs, box_isScalar]
    have : s.mine 0x40 = 1 := by decide
    simp [single] at h40; omega
  · rw [argRefs_cons_obj (by decide), argRefs_scalars] at h300
    have : resultRefs (box 0) 0x300 = 0 := by simp [resultRefs, box_isScalar]
    have : s.mine 0x300 = 1 := by decide
    simp [single] at h300; omega

/-- The call holds `f` and the arguments' references. -/
theorem eArgs : ∀ q, argRefs [0x40, box 0, box 3] q ≤ s.mine q := fun q => by
  refine cases4 (P := fun q => argRefs [0x40, box 0, box 3] q ≤ s.mine q) (by decide)
    (by decide) (by decide) (by decide) (fun q h => ?_) q
  obtain ⟨h1, -, -, -⟩ := h
  rw [argRefs_cons_obj (by decide), argRefs_scalars]; simp [single, h1]

/-- Nothing refers to `eC`: no owning edge reaches it. -/
theorem not_reach_eC {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach V.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ l, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

/-- `eC` is the call's loan at the start: the call holds its only
reference, which no other thread, deletion or marking reaches. -/
theorem eLoan : LoanLive caller s 0x40 eC := by
  refine ⟨rfl, by decide, not_reach_eC ?_, not_reach_eC (by simp [s]), GState.not_reserved_nil rfl _⟩
  rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
  · exact absurd h (by decide)
  · rw [show s.g.V.heap 0x40 = some eC from rfl] at ho'; cases ho'; exact absurd h0 (by decide)

/-- **The loan of the applied closure ends at one of the application's
own steps** (`ApplyAux.nestLoan`, `LoanTrace.outcome`): along the trace
of the two rounds, `eC`, the call's loan at the start, is not live at the
end, its block freed, so the trace stops it at an own step of the call's
after which no loan of `0x40` is live (which step is not checked). -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState) (st : RunStep),
    TRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) tr c p s u ∧ u.g.V = V₃ ∧ st ∈ tr ∧
      st.own = true ∧ ∀ ob, ¬ LoanLive caller st.post 0x40 ob := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, -, hlt⟩ :=
    ApplyAux.nestLoan 3 s (eApply E) (eDom E) disc laid toks (GState.callIdle_nil rfl) eArgs
  rcases LoanTrace.outcome htr eLoan (hlt _ _ eLoan) with ⟨-, o', hl', -⟩ |
      ⟨pre, tail, st, -, -, -, -, e, -, -, -, -, -, ho, hno⟩
  · have h := hl'.1; rw [hV] at h; simp [V₃, AllocView.retire, LeanHeap.erase] at h
  · exact ⟨tr, c, p, u, st, htr, hV, by rw [e]; simp, ho, hno⟩

/-- `C` is a loan of the call's at the start too: its only reference
the call's, which no other thread, deletion or marking reaches. -/
theorem cLoan : LoanLive caller s 0x380 C := by
  refine ⟨by decide, by decide, not_reach_C ?_, not_reach_C (by simp [s]), GState.not_reserved_nil rfl _⟩
  rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
  · exact absurd h (by decide)
  · rw [show s.g.V.heap 0x380 = some C by decide] at ho'; cases ho'; exact absurd h0 (by decide)

/-- **A loan the call keeps survives the two rounds** (`ApplyAux.nestKept`):
`C`, protected and held by the call but neither applied nor an argument,
is live at every state of the witness's trace and at the end, related
to the start by an `InPlaceRun`. -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
    TRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) tr c p s u ∧ u.g.V = V₃ ∧
      (∀ st ∈ tr, ∃ ob, LoanLive caller st.post 0x380 ob) ∧
      ∃ o', LoanLive caller u 0x380 o' ∧ InPlaceRun 0 C o' := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, -, hall, hend⟩ :=
    ApplyAux.nestKept (fun _ h => h) (fun _ h h' => absurd h h') idSpecs_opsOnly 3 s (eApply E) (eDom E) disc laid
      toks (GState.callIdle_nil rfl) eArgs cLoan (by decide) (.inr rfl) (by decide)
  exact ⟨tr, c, p, u, htr, hV, hall, hend⟩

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

def ms : RunState := ⟨⟨mV, mrd, mheld, [], [], [], [], [], [], []⟩, mmine, fun _ => False, fun _ => False, none⟩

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
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv mV mheld [] [] from
    ⟨globalCount_of_check (l := ml) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mmine q + 0 ≤ mheld q
    simp only [mmine, mheld, heldOf, List.lookup]
    by_cases e : q = 0x40
    · subst e; decide
    · have e' : (q == 0x40) = false := beq_false_of_ne e
      simp [e']
  committed := RunState.committed_of_nil rfl fun q => by
    show mmine q + 0 ≤ mheld q
    simp only [mmine, mheld, heldOf, List.lookup]
    by_cases e : q = 0x40
    · subst e; decide
    · have e' : (q == 0x40) = false := beq_false_of_ne e
      simp [e']
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList ml
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [ms])
  pendingEdge := .of_nil (by simp [ms]) fun _ _ => by simp [ms]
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
    GRun (OwnStep A [] mQ mhf) (OtherStep A [] mQ mhf) c p ms σ₃ ∧ σ₃.g.V = mV₃ ∧
      σ₃.g.V.heap 0x40 = none ∧ σ₃.g.V.blocks = [] ∧ σ₃.mine 0x40 = 0 := by
  obtain ⟨s₁, hOE, hV, hrd, hm, hheld, hL, hmk₁, -, -, -, -, ht₁, -, hdc, hlc, hk⟩ :=
    OverCall.composeRun (A := A) (Q := mQ) (hf := mhf) (k := 1) (args := [box 0, box 3]) ms
      mOverCall rfl mdisc (fun _ h => h) (fun _ h h' => absurd h h') mlaid mtoks (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_scalars]
        simp only [ms, mmine, heldOf, List.lookup, single]
        by_cases e : q = 0x40
        · subst e; decide
        · have e' : (q == 0x40) = false := beq_false_of_ne e
          simp [e', e])
      (fun _ h => h) (fun h => absurd h (by decide)) (fun _ _ _ h => h.elim)
      (fun h => nomatch h) (fun _ _ h => h.elim)
  obtain ⟨K, hLK, hK⟩ := hL rfl
  have hp₁ : s₁.g.pend = [] := by obtain ⟨-, _, _, _, _, _, e⟩ := hOE; rw [e]; rfl
  have hi₁ : s₁.g.L.count (.incPending 0x40) = 0 := by
    rw [hLK, List.count_append, show ms.g.L = [] from rfl, List.count_nil, Nat.zero_add]
    exact List.count_eq_zero.mpr fun hx => by obtain ⟨⟨c, e | e⟩, -⟩ := hK _ hx <;> cases e
  let a : Nat → Nat := argRefs ([] ++ [box 0, box 3].take 1)
  have ha : ∀ q, a q = 0 := fun q => by simp only [a, List.nil_append]; exact argRefs_take q
  have hm40 : s₁.mine 0x40 = 1 := by rw [hm]; decide
  have hh40 : s₁.g.held 0x40 = 2 := by rw [hheld]; decide
  have hκV : (s₁.callee a).g.V = mV := hV
  have hκrd : (s₁.callee a).g.rd = mrd := hrd
  have hstep := OtherStep.releaseLive (Ψ := [(mQ, mhf)]) (A := A) (s := s₁.callee a) hdc hlc ht₁ (a := 0x40) (o := mC) (rc' := -1)
    (by show a 0x40 + (mhf 0x40 + (s₁.mine 0x40 - a 0x40)) + s₁.g.markHeld 0x40 +
          s₁.g.pendHeld 0x40 + s₁.g.L.count (.incPending 0x40) < s₁.g.held 0x40
        rw [GState.markHeld_nil (by rw [hmk₁]; rfl), GState.pendHeld_nil hp₁, hi₁, ha, hm40, hh40]
        decide)
    (GState.not_reserved_nil (by show s₁.g.marks = []; rw [hmk₁]; rfl) _)
    (by rw [hκV]; rfl) (by decide) (by decide)
    (.inl (by show 0 < a 0x40 + (mhf 0x40 + (s₁.mine 0x40 - a 0x40)); rw [ha, hm40]; decide))
    (by rw [hκV, hκrd]; exact mrel)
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
      refine ⟨fun c _ oc hoc => ?_, fun b ob hb _ hob => ?_⟩
      · obtain rfl := mV₁_only hoc
        rw [mV₁_at] at hoc; cases hoc
        exact ⟨by simp [AllocBacked, mC₁, mV₁, mV, Obj.extent]; decide, fun h => absurd rfl h⟩
      · exact absurd (mV₁_only hob) hb)
  refine ⟨_, _, σ₃, hrun.of_above, hV₃, by rw [hV₃]; rfl, by rw [hV₃]; decide, ?_⟩
  rw [hm₃]
  show a 0x40 + (s₁.mine 0x40 - a 0x40) - _ = 0
  rw [ha, hm40]; decide

/-! ## `lean_apply_2` of a shared captured closure, end to end

`sC` (count 2, its fixed argument `K`) applied to `box 0` and `B`
(`ApplyAux.nestRun`): `apply_oversat` increments `K` and calls a code
that drops its first argument and returns its second, a scalar (`dSpec`,
legal, its observed run's drop in its lifted domain at the entry
`OverEntry` names, `CodeLiftsAt`); `sC` is dropped from 2 to 1 after
the call (`ResumeDropOK` met at the code's end: the drop exhausts
nothing); the result, a scalar, is applied to `B`, which the scalar arm
drops from `-2` to `-1` (`DecEachDom` met at the state `OverExit`
names). -/

/-- A code of two arguments that drops the first, an object reaching no
task, and returns the second, a scalar word: its observed run the one
drop (`CallStep.drop`). -/
def dSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => ∃ w, args = [w, r] ∧ ¬ IsScalar w ∧ IsScalar r ∧ r < addrSpace ∧
        TaskFree V.heap w ∧ DecRef w V rd (.ok (V', rd')) ∧
        obs = (⟨[⟨V', rd', resultRefs r, [], []⟩], none⟩ : CallObs).toI
    | .abort => False

/-- `dSpec` is legal at every entry: its run is the drop of the reference
its first argument passes, ending holding none, as its scalar result's
reference is none. -/
theorem dLegal {E : RuntimeEnv A} {args : List Nat} {V : AllocView} {rd : ByteReader} :
    dSpec.Legal E args V rd := by
  intro io out hx
  match out, hx with
  | .ok (r, V', rd'), ⟨w, hargs, hw, hr, hra, hT, hdec, hobs⟩ =>
    subst hargs hobs
    have hrefs : ∀ q, argRefs [w, r] q = single w q := fun q => by
      rw [argRefs_cons_obj hw, argRefs_cons_scalar hr]; simp [argRefs]
    have e : (fun q => argRefs [w, r] q - if q = w then 1 else 0) = resultRefs r := funext fun q => by
      rw [hrefs]; simp only [single, resultRefs, hr, not_true_eq_false, and_false, ↓reduceIte]
      split <;> rfl
    have hstep := CallStep.drop (E := E) (G := dSpec.globals) (s := CallState.entry [w, r] V rd) (a := w)
      (by show 0 < argRefs [w, r] w; rw [hrefs]; simp [single]) hT hdec
    simp only [CallState.entry] at hstep
    rw [e] at hstep
    refine ⟨CallPost.sCallPost ⟨hra, rfl, _, .step hstep (.refl _), rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [CallObs.toI_demand]
    simp [CallObs.demand, CallObs.requests, CallState.grants, CallState.grant, CallState.entry]

/-- An object with no reference reaches only itself. -/
theorem reach_leaf {H : LeanHeap} {a c : Nat} {o : Obj} (ha : H a = some o) (hr : o.2.refs = [])
    (h : Reachable H (· = a) c) : c = a := by
  induction h with
  | root e => exact e
  | edge _ hb hm ih => subst ih; rw [ha] at hb; cases hb; rw [hr] at hm; cases hm

theorem sTaskFree : TaskFree sInc.heap 0x200 := fun c hc o ho _ size fs he => by
  obtain rfl := reach_leaf sInc_K rfl hc
  rw [sInc_K] at ho; cases ho; cases he

def dSpecs : CodeSpecs := fun fn => if fn = 0x1000 then some dSpec else none

/-- The drop table is observed as operations alone (`CodeSpec.OpsOnly`). -/
theorem dSpecs_opsOnly : CodeSpecs.OpsOnly dSpecs := by
  intro fn spec h
  simp only [dSpecs] at h
  split at h
  · cases h
    intro args V rd io out hx
    cases out with
    | abort => exact hx.elim
    | ok res =>
      obtain ⟨r, V', rd'⟩ := res
      obtain ⟨_, -, -, -, -, -, -, rfl⟩ := hx
      exact ⟨_, rfl⟩
  · cases h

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

/-- `dSpec`'s contract at any entry at `sInc` holding `K` and a scalar:
legal (`dLegal`), its one operation, the drop of `K`, in its domain at
the entry (it exhausts nothing, and is no retain, write or free: those
would hold more than it, or a count of 1 it is not at); `P` is asked at
the drop's end. -/
theorem dLiftsSeq {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState} {P : Nat → RunState → Prop}
    (rd₀ : ByteReader) (hL : κ.g.L = [])
    (hP : ∀ V₂ rd₂ t, DecRef 0x200 sInc rd₀ (.ok (V₂, rd₂)) → t.g.V = V₂ → t.g.rd = rd₂ →
      P (box 0) t) :
    CodeLiftsAt A Q Q hf E κ dSpec ([0x200] ++ [box 0, 0x300].take 1) sInc rd₀ P := by
  intro hdC _ _ _ hV hrd hm htok _
  refine ⟨dLegal, fun io g V₂ rd₂ hex => ?_⟩
  obtain ⟨w, hw, -, -, -, -, hdec, rfl⟩ := hex
  refine ⟨_, rfl, ?_⟩
  have hw' : [0x200, box 0] = [w, g] := hw
  simp only [List.cons.injEq, and_true] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hxs : ∀ q, argRefs ([0x200] ++ [box 0, 0x300].take 1) q = single 0x200 q := fun q => by
    show argRefs [0x200, box 0] q = _
    rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
    simp [argRefs]
  have ha : ∀ a, 0 < argRefs ([0x200] ++ [box 0, 0x300].take 1) a → a = 0x200 := fun a h => by
    rw [hxs] at h; simp only [single] at h; split at h <;> first | assumption | omega
  -- what the call reads is `K` alone, a leaf
  have hr : ∀ c, Reachable sInc.heap
      (fun q => 0 < argRefs ([0x200] ++ [box 0, 0x300].take 1) q ∨ dSpec.globals q) c → c = 0x200 :=
    fun c hc => hc.lift (P := (· = 0x200)) (fun q hq => hq.elim (ha q) fun h => h.elim)
      fun a o b hao hb e => by subst e; rw [sInc_K] at hao; cases hao; cases hb
  have hent : LiftEntry A Q hf dSpec.globals κ ([0x200] ++ [box 0, 0x300].take 1) := by
    refine ⟨by rw [hL]; exact CallReads.nil,
      fun c hc o ho _ => ?_, fun g hg => hg.elim, fun c hc hq o ho => ?_, fun c o ho => ?_⟩
    · rw [hV] at hc ho ⊢
      obtain rfl := hr c hc
      rw [sInc_K] at ho; cases ho
      exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · rw [hV] at hc
      obtain rfl := hr c hc
      exact absurd hq (notQ (by decide) (by decide))
    · rw [hV] at ho
      simp only [sInc, Option.map_eq_some_iff] at ho
      obtain ⟨o₀, h0, rfl⟩ := ho
      have := mem_of_lookup_eq_some h0
      simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by decide, by decide⟩
  have he := RunState.lift_entry hm (fun q => by have := hdC.held_ge q; omega) htok
  rw [hV, hrd] at he
  exact ⟨fun _ => hent, fun K _ => hP V₂ rd₂ _ hdec rfl rfl⟩

/-- `dLiftsSeq` as the contract among other threads. -/
theorem dLifts {Ψ : RetPolicy} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState} {P : Nat → RunState → Prop}
    (rd₀ : ByteReader) (hL : κ.g.L = [])
    (hP : ∀ V₂ rd₂ t, DecRef 0x200 sInc rd₀ (.ok (V₂, rd₂)) → t.g.V = V₂ → t.g.rd = rd₂ →
      P (box 0) t) :
    ILiftsAt A Ψ Q Q hf E κ dSpec ([0x200] ++ [box 0, 0x300].take 1) sInc rd₀ P :=
  (dLiftsSeq rd₀ hL hP).iLiftsAt (fun _ _ _ _ _ => Iff.rfl) fun _ h => h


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
    .inr ⟨box 0, VK, rdK, sV₃, srd₃, ⟨_, 0x200, rfl, by decide, box_isScalar 0, by decide, sTaskFree,
      sDecK, rfl⟩,
      sOverReturn, ?_⟩⟩
  rw [iteT (box_isScalar 0)]
  refine ⟨rfl, ?_⟩
  show DecEach [0x300] sV₃ srd₃ sV₄ srd₄
  simp only [DecEach]
  rw [iteF (show ¬ IsScalar 0x300 by decide)]
  exact ⟨sV₄, srd₄, sDecB, rfl, rfl⟩

/-- Its domain, every arm's met. -/
theorem sDom (E : RuntimeEnv A) : ApplyDom A [] Q Q caller dSpecs E (fun _ _ => True) 3 s 0x100 [box 0, 0x300] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  intro hdr fn ar fixed ho
  rw [show s.g.V.heap 0x100 = some sC from rfl] at ho
  cases ho
  simp only [show applyCase [0x200].length 2 [box 0, 0x300].length = .over false by decide]
  refine ⟨fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ w hw hq => ?_, fun h => (nomatch h),
    fun _ _ h => absurd h (notQ (by decide) (by decide)), fun spec hS n V₀ rd₀ hoc s₁ hoe => ?_⟩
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
  have hL : (s₁.callee (argRefs ([0x200] ++ [box 0, 0x300].take 1))).g.L = [] := by
    obtain ⟨-, K, raw', mt, hsk, -, rfl⟩ := hoe
    obtain ⟨o, ho, rfl⟩ := hsk
    rw [show s.g.V.heap 0x100 = some sC from rfl] at ho
    cases ho
    exact (by decide : (s.g.L ++ if sC.1.rc = 1 then [] else incEachList s.g.V.heap sC.2.refs) = [])
  refine dLifts rd₀ hL fun V₂ rd₂ t hdecK htV htrd => ?_
  have hf₂ : V₂.heap 0x100 = some sC := by
    rw [dec_keep hdecK sInc_K (by decide) (by decide)]; exact sInc_f
  -- the drop of `sC` after the call exhausts nothing
  have hnoF := no_exhaust hf₂ (by decide)
  refine ⟨fun _ _ => ?_, fun V₃ rd₃ hret τ hOX => ?_⟩
  · have hno : ∀ c, ¬ DropExhausts t.g.V.heap 256 c := by rw [htV]; exact hnoF
    exact ⟨fun c hc => absurd hc (hno c), fun b _ _ hb => absurd hb (hno b)⟩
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
  refine ⟨?_, fun _ _ _ _ _ => trivial⟩
  show DecEachDom A Q caller τ [0x300]
  simp only [DecEachDom]
  rw [iteF (show ¬ IsScalar 0x300 by decide)]
  refine ⟨⟨fun c hc => absurd hc (hno c), fun x ox hq hx hpos => ?_⟩, fun _ _ _ _ _ => trivial⟩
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
    GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) c p s u ∧ u.g.V = sV₄ ∧ u.g.rd = srd₄ ∧
      u.mine 0x100 = 0 ∧ u.mine 0x300 = 0 ∧ u.mine 0x380 = 1 := by
  obtain ⟨c, p, u, hrun, hV, hrd, hm, -⟩ := ApplyAux.nestRun (fun _ h => h) (fun _ h h' => absurd h h') 3 s (sApply E) (sDom E) disc laid toks (GState.callIdle_nil rfl)
    (fun q => by
      refine cases4 (P := fun q => argRefs [0x100, box 0, 0x300] q ≤ s.mine q) (by decide)
        (by decide) (by decide) (by decide) (fun q h => ?_) q
      obtain ⟨-, h2, h3, -⟩ := h
      rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0),
        argRefs_cons_obj (by decide)]
      simp [argRefs, single, h2, h3])
  have hr : ∀ q, resultRefs (box 0) q = 0 := fun q => by simp [resultRefs, box_isScalar]
  refine ⟨c, p, u, hrun.of_above, hV, hrd, ?_, ?_, ?_⟩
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
  ⟨⟨mV, mrd, mheld, [], [], [], [], [], [], []⟩, mheld, fun _ => False, fun _ => False, none⟩

theorem qdisc : Discipline mQ mhf qs where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv mV mheld [] [] from
    ⟨globalCount_of_check (l := ml) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show mheld q + 0 ≤ mheld q
    omega
  committed := RunState.committed_of_nil rfl fun q => by
    show mheld q + 0 ≤ mheld q
    omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList ml
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [qs])
  pendingEdge := .of_nil (by simp [qs]) fun _ _ => by simp [qs]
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
  refine ⟨⟨fun c hc => absurd hc (hno c), fun _ _ h => h.elim⟩, fun V₁ rd₁ L₂ hdec hS => ?_⟩
  obtain rfl := qdec_view hdec
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  have hex : ∀ c, DropExhausts mV₁.heap 0x40 c → c = 0x40 := fun c hc =>
    DropExhausts.eq_of_refs_nil mV₁_at rfl hc
  refine ⟨⟨fun c hc oc hoc => ?_, fun _ _ h => h.elim⟩, fun _ _ _ _ _ => trivial⟩
  · obtain rfl := hex c hc
    rw [mV₁_at] at hoc; cases hoc
    exact ⟨by simp [AllocBacked, mC₁, mV₁, mV, Obj.extent]; decide, fun h => absurd rfl h,
      fun _ _ h => by cases h⟩

/-- **Two drops in turn, the second freeing** (`DecEach.ownRun`). -/
example : ∃ (c : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] mQ mhf) (OtherStep A [] mQ mhf) c (fun _ => 0) qs u ∧ u.g.V = mV₃ ∧
      u.g.V.heap 0x40 = none ∧ u.mine 0x40 = 0 := by
  obtain ⟨c, u, hrun, hV, -, hm, -, -⟩ := DecEach.ownRun (A := A) qs
    (show DecEach [0x40, 0x40] mV mrd mV₃ mrd₁ from ⟨mV₁, mrd₁, qdec, mV₃, mrd₁, mdrop, rfl, rfl⟩)
    qdom qdisc qlaid (GState.callIdle_nil rfl) (fun q => by
      show argRefs [0x40, 0x40] q ≤ mheld q
      by_cases e : q = 0x40
      · subst e; decide
      · have e' : (0x40 : Nat) ≠ q := fun h => e h.symm
        simp [argRefs, e'])
  refine ⟨c, u, hrun.anyM, hV, by rw [hV]; rfl, ?_⟩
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
  ⟨⟨mV, mrd, mheld, [], [], [], [], [], [pk], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem ps_markHeld (q : Nat) : ps.g.markHeld q = heldOf [(0x40, 1)] q := by
  simp [GState.markHeld, Marking.foreign, ps, pk]

theorem ps_not_reserved (x : Nat) : ¬ ps.g.Reserved x := fun ⟨r, hr, hx⟩ => by
  simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx

theorem ps_not_marked (x : Nat) : ¬ ps.g.Marked x := fun ⟨r, hr, hx⟩ => by
  simp only [ps, List.mem_singleton] at hr; subst hr; simp [pk] at hx

theorem ps_idle : ps.g.CallIdle := fun r hr => by
  simp only [ps, List.mem_singleton] at hr; subst hr; rfl

theorem pdisc : Discipline mQ mhf ps where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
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
  committed q := by
    rw [GState.pendHeld_nil rfl, show ps.g.L.count (.incPending q) = 0 from rfl, Nat.add_zero,
      ps_markHeld]
    show 0 + 0 + heldOf [(0x40, 1)] q ≤ mheld q
    simp only [mheld, heldOf, List.lookup]
    by_cases e : q = 0x40
    · subst e; decide
    · have e' : (q == 0x40) = false := beq_false_of_ne e
      simp [e']
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList ml
  present _ h := h.elim
  notDeleting _ _ h := by cases h
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [ps])
  pendingEdge := .of_nil (by simp [ps]) fun _ _ => by simp [ps]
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
example : ∃ t : RunState, OtherStep A [] mQ mhf (single 0x40) (fun _ => 0) ps t ∧
    Discipline mQ mhf t ∧ t.g.V = mV₁ ∧ t.g.held 0x40 = 1 ∧ t.g.markHeld 0x40 = 1 := by
  have hstep := OtherStep.releaseLive (Ψ := []) (A := A) (s := ps) pdisc plaid ptoks (a := 0x40) (o := mC)
    (rc' := -1) (by rw [ps_markHeld, GState.pendHeld_nil rfl]; decide) (ps_not_reserved _) rfl
    (by decide) (by decide) (.inr ⟨by decide, ps_not_marked _⟩) mrel
  refine ⟨_, hstep, (hstep.discipline pdisc).2.1, rfl, by decide, ?_⟩
  exact ps_markHeld 0x40

/-! ## A release during the code, at the entry `apply_oversat` builds

`rC`, a capture-free protected closure of a code, multi-threaded at
`-3`: one reference each the caller's frame's, the call's and another
thread's. `apply_oversat` of `rC` to two scalars keeps it over the call;
the code's contract (`relSpec`) returns its scalar argument with the
other thread's reference released (`-2`), and `rC` is dropped to `-1`
after the call. That contract is no legal sequential run
(`rel_not_legal`: its observation is empty while the view changes), so
the code's sequential contract (`CodeLiftsAt`) is not met: the release
inside the code is the case of its contract among other threads
(`ILiftsAt`, which `ApplyDom` asks: `relSpecI` in `CallLiftI.lean`,
sequentially a no-op, among other threads also the release observed as
the other threads' event, with every arm of `ApplyDom` for this
application discharged, `rDom`). An entry of the same view and bytes reached
another way (the caller retains `rC`, then the other thread releases its
own reference, `rRetainRelease`) has the callee's frame holding all
three, and from it no run of the callee leaves `rC` at `-2`
(`r_no_release`): a code run asked at every entry of that view and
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

def rs : RunState := ⟨⟨rV, rrd, rheld, [], [], [], [], [], [], []⟩, rmine, fun _ => False, fun _ => False, none⟩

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
      ⟨⟨rV, rrd, rheld, [], [], [], [], [], [], []⟩, heldOf [(0x40, mine)], fun _ => False, fun _ => False, none⟩ where
  inv := show GlobalInv rV rheld [] [] from
    ⟨globalCount_of_check (l := rl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    by_cases e : q = 0x40
    · subst e; simp [heldOf, List.lookup, rheld]; omega
    · simp only [heldOf_one _ e, rheld]; simp
  committed := RunState.committed_of_nil rfl fun q => by
    by_cases e : q = 0x40
    · subst e; simp [heldOf, List.lookup, rheld]; omega
    · simp only [heldOf_one _ e, rheld]; simp
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList rl
  threadLocal x o _ ho hu := by
    -- the one object is shared
    have h1 := LeanObjectModelTests.GlobalInv.mem_of_lookup (l := rl) ho
    simp only [rl, List.mem_singleton, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1; exact absurd hu (by decide)
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha; exact .root (by simp [heldOf, List.lookup]; omega)
  owned a o ha ho h := by
    subst ha; rw [show rV.heap 0x40 = some rC from rfl] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp)
  pendingEdge := .of_nil (by simp) fun _ _ => by simp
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

/-- **The release during the code is no sequential legal run**:
`relSpec`'s observation is empty while the view changes, so it is not
legal (`CodeSpec.Legal`), and its sequential contract at the entry
(`CodeLiftsAt`) is not met there. The other thread's release is an
`OtherStep` between the code's own steps: the case of its contract
among other threads (`relSpecI`, `CallLiftI.lean`), not the sequential
lift's. -/
theorem rel_not_legal (E : RuntimeEnv A) : ¬ relSpec.Legal E [box 0] rV rrd := by
  intro h
  obtain ⟨⟨⟨-, -, t, hrun, htV, -⟩, -⟩, -⟩ :=
    h ⟨[], none⟩ (.ok (box 0, rV₁, rrd₁)) ⟨rfl, rfl, box_isScalar 0, rrel⟩
  cases hrun
  have := congrArg (fun V : AllocView => V.heap 0x40) htV
  simp only [CallState.entry] at this
  exact absurd this (by decide)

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
    GRun (OwnStep A [] rQ rhf) (OtherStep A [] rQ rhf) c p rs t ∧ t.g.V = rV ∧ t.g.rd = rrd ∧
      t.mine 0x40 = 2 ∧ Discipline rQ rhf t ∧ t.g.CallIdle := by
  have hX : ¬ (0x40 ∈ rs.g.D ∨ ¬ Visible rhf rs 0x40) := fun h =>
    h.elim (fun h => by cases h) fun hn => hn (.root (.inl (by decide)))
  obtain ⟨K₁, -, hK₁, -, hrun₁⟩ := OwnStep.incEachRun (Ψ := []) (A := A) (Q := rQ) (hf := rhf)
    (env := OtherStep A [] rQ rhf) [0x40] rs rInc rdisc.inv (GState.callIdle_nil rfl) fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw
      refine ⟨fun h => (by cases h), AllocView.LaidOff.countWordAt rlaid rfl hX,
        AllocView.LaidOff.countApart rlaid (rfl : rs.g.V.heap 0x40 = some rC),
        OwnedReach.root (Or.inl (by decide)), fun _ o ho => ?_⟩
      rw [show rs.g.V.heap 0x40 = some rC from rfl] at ho; cases ho; decide
  replace hrun₁ := hrun₁.anyM (Ψ := []) (Qm := rQ)
  have hd₁ := (hrun₁.call rdisc).1
  have hl₁ := hrun₁.laid rdisc rlaid
  have ht₁ := hrun₁.tokens rdisc rlaid rtoks
  have hK0 : K₁.count (.incPending 0x40) = 0 := List.count_eq_zero.mpr fun hx => by
    obtain ⟨⟨c, e | e⟩, -⟩ := hK₁ _ hx <;> cases e
  have hstep := OtherStep.releaseLive (Ψ := []) (A := A) hd₁ hl₁ ht₁ (a := 0x40) (o := rCi) (rc' := -3)
    (by
      rw [GState.markHeld_nil rfl, GState.pendHeld_nil rfl]
      simp [hK0, rs, rmine, rhf, rheld, heldOf, List.lookup])
    (GState.not_reserved_nil rfl _) rVi_at
    (by decide) (by decide) (.inl (by simp [rs, rmine, rhf, heldOf, List.lookup])) rRelBack
  have hrun := hrun₁.append (.env hstep (.done _))
  refine ⟨_, _, _, hrun, rfl, rfl, by simp [rs, rmine, heldOf, List.lookup], (hrun.call rdisc).1,
    GState.callIdle_nil rfl⟩

/-- From an entry at `rV` whose callee's frame holds all three of `rC`'s
references, no run of the callee leaves `rC` at `-2`: no other thread
holds one to release (`GRun.call`'s `Rely`). -/
theorem r_no_release {Ψ : RetPolicy} {hf c p : Nat → Nat} {κ t : RunState} (hd : Discipline rQ hf κ)
    (h3 : hf 0x40 = 3) (hκ : κ.g.V = rV)
    (hrun : GRun (OwnStep A Ψ rQ hf) (OtherStep A Ψ rQ hf) c p κ t)
    {o : Obj} (ht : t.g.V.heap 0x40 = some o) : o.1.rc ≠ -2 := by
  obtain ⟨-, -, -, -, hR⟩ := hrun.call hd
  obtain ⟨-, hc⟩ := hR 0x40 rfl
  obtain ⟨-, hrc⟩ := hc _ _ (by rw [hκ]; rfl) ht
  have h := (hrc.of_neg (by rw [show rC.1.rc = -3 from rfl]; decide)).2
  rw [h3, show rC.1.rc = -3 from rfl] at h
  have := h (by decide)
  have : -Layout.rcStickyDrop > 3 := by decide
  omega

/-- **An entry the code's run is not asked at**: a caller run from
`rs` reaches `rs`'s view and bytes with the callee's entry there, its
argument a scalar, in the discipline, its frame holding all three of
`rC`'s references; from it no run of the callee reaches `relSpec`'s
outcome, `rC` at `-2`. A code run (`CodeRunsAt`) asked at every entry
of the call's view and bytes reached from `rs` would ask it there;
`ILiftsAt` asks it at the one entry `OverEntry` names. -/
example : ∃ (c p : Nat → Nat) (t : RunState),
    GRun (OwnStep A [] rQ rhf) (OtherStep A [] rQ rhf) c p rs t ∧ t.g.V = rV ∧ t.g.rd = rrd ∧
      Discipline rQ (t.calleeHf rhf (argRefs [box 0])) (t.callee (argRefs [box 0])) ∧
      ∀ (c' p' : Nat → Nat) (u : RunState),
        GRun (OwnStep A [(rQ, rhf)] rQ (t.calleeHf rhf (argRefs [box 0])))
          (OtherStep A [(rQ, rhf)] rQ (t.calleeHf rhf (argRefs [box 0]))) c' p' (t.callee (argRefs [box 0])) u →
        ∀ o, u.g.V.heap 0x40 = some o → o.1.rc ≠ -2 := by
  obtain ⟨c, p, t, hrun, hV, hrd, hm, hd, hti⟩ := rRetainRelease
  have ha : ∀ q, argRefs [box 0] q = 0 := argRefs_take
  have hdc := hd.callee (a := argRefs [box 0]) (fun q => by rw [ha]; exact Nat.zero_le _) hti
  refine ⟨c, p, t, hrun, hV, hrd, hdc, fun c' p' u hu o ho => r_no_release hdc ?_ hV hu ho⟩
  show rhf 0x40 + (t.mine 0x40 - argRefs [box 0] 0x40) = 3
  rw [hm, ha]; decide

/-! ## A parked reference after the composition, outside its states

Codex's round-3 example (P2). `B` at `0x300`, protected, the caller's
frame holding none of its references but retaining it through `kP`,
an object the frame holds: the call holds one reference to `B`, another
thread the other, and one increment of it is pending, so the call's
reference is committed (`1 + 0 + 1 ≤ 2`, `Discipline.committed`).
`lean_apply_2(eC, gC, box 3)`: `apply_oversat` of the exclusive identity
closure `eC` returns `gC`, a shared closure of the identity, which is
then applied to `box 3`, keeping `B`; the second round's domain holds
at the state `OverExit` names (`kDom₂`, `kDom`). From that state,
reached by the composed run (`OverCall.composeRun`) from a laid-out
state of the discipline, another thread's split marking could start
(`MarkSplit.start`, `kStart`) on a private object of its own (`kW`),
parking a reference to `B`: but the other threads' one reference to `B`
is the one whose increment is pending, which they neither release nor
park before it commits, so the start is no other thread's step
(`1 + 1 + 1 ≤ 2` fails, `OtherStep.notPending`, `kStart_not_other`),
and the call's commitment is kept at every state its runs reach. -/

def gHdr : ObjHdr := ⟨2, 0, 0, Layout.tagClosure⟩
def gC : Obj := (gHdr, .closure 0x1000 1 [])

/-- The marking thread's private object. -/
def kW : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

/-- The object the caller's frame holds, which retains `B`; the other
thread acquiring `B` holds the other reference to it, so it is
multi-threaded (shared between the threads). -/
def kP : Obj := (⟨-2, 16, 1, 0⟩, .ctor [0x300] [])

def kl : List (Nat × Obj) := [(0x40, eC), (0x100, gC), (0x300, B), (0x380, kW), (0x500, kP)]

def kV : AllocView := ⟨.ofList kl, [], [(0x40, 24), (0x100, 24), (0x300, 8), (0x380, 8), (0x500, 16)]⟩

def krd : ByteReader := readerOf kl

def kQ : Nat → Prop := fun q => q = 0x300

def kheldL : List (Nat × Nat) := [(0x40, 1), (0x100, 2), (0x300, 2), (0x380, 1), (0x500, 2)]

def kmineL : List (Nat × Nat) := [(0x40, 1), (0x100, 1), (0x300, 1)]

def khfL : List (Nat × Nat) := [(0x100, 1), (0x500, 1)]

def khf : Nat → Nat := heldOf khfL

/-- The pending increment of `B`: another thread read it from `kP`'s
field, through its own reference to `kP` (a slot lender). -/
def kpend : List PendingOp := [.acquire 0x300 1 (.slot [0x500])]

def ks : RunState :=
  ⟨⟨kV, krd, heldOf kheldL, [.incPending 0x300], [], [], [], [], [], kpend⟩, heldOf kmineL,
    fun _ => False, fun _ => False, none⟩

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

/-- The call's and its frame's references, the parked lender's and the
pending one, within the thread's counts. -/
theorem kcom (q : Nat) : ks.mine q + khf q + ks.g.markHeld q + ks.g.pendHeld q +
    ks.g.L.count (.incPending q) ≤ ks.g.held q := by
  by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h3 : q ≠ 0x300 := fun e => h (by simp [e])
    have h5 : q ≠ 0x500 := fun e => h (by simp [e])
    have z1 : heldOf kmineL q = 0 := heldOf_keys (by decide) h
    have z2 : heldOf khfL q = 0 := heldOf_keys (by decide) h
    simp [ks, khf, z1, z2, GState.markHeld, GState.pendHeld, kpend, PendingOp.parked,
      Lender.parkedAt, h5, Ne.symm h3]

/-- The slot lender: `kP` is off the deletion list and its edge to `B`
an owning one. -/
theorem kpendWF : ks.g.PendingWF where
  relNodup := List.nodup_nil
  delLt _ h := nomatch h
  markRel _ h := nomatch h
  ledger a := by
    by_cases e : a = 0x300
    · subst e; decide
    · simp [ks, kpend, GState.pendAcq, PendingOp.acquires, e, Ne.symm e]
  lender op hop := by
    simp only [ks, kpend, List.mem_singleton] at hop; subst hop
    refine ⟨by decide, ⟨by simp, fun y _ => List.not_mem_nil, fun k y x _ h2 => ?_, 0x500, rfl, kP, by decide,
      by decide⟩, fun y hy o size v cl ho hb => ?_, fun y hy o size w ho hb => ?_⟩
    · cases k <;> simp at h2
    · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
      rw [show ks.g.V.heap 0x500 = some kP from rfl] at ho; cases ho; cases hb
    · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
      rw [show ks.g.V.heap 0x500 = some kP from rfl] at ho; cases ho; cases hb

theorem kdisc : Discipline kQ khf ks where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv kV (heldOf kheldL) [.incPending 0x300] [] from
    ⟨globalCount_of_check (l := kl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl kle
  committed := kcom
  pendWF := kpendWF
  pendPublic := GState.pendPublic_of_marks
  ledgerWF := GState.ledgerWF_of_clean rfl
  winNotQ _ _ _ _ h := by simp [ks, kpend] at h
  sharedClosed := GState.sharedClosed_of_ofList kl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by
    subst ha
    exact .edge (y := 0x500) (o := kP) (.root (by decide)) (by decide) (by decide) trivial
  owned a o ha ho h := by
    subst ha; rw [show ks.g.V.heap 0x300 = some B from kB] at ho; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [ks])
  pendingEdge := .of_noWriters (by simp [ks, kpend, GState.writers, PendingOp.writer?]) fun _ _ => by simp [ks]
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

/-- The call's references are its arguments'. -/
theorem ks_mine : ks.mine = argRefs [0x40, 0x100, 0x300] := funext fun q => by
  by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · have z : heldOf kmineL q = 0 := heldOf_keys (by decide) h
    have hm : q ∉ [0x40, 0x100, 0x300] := fun hm => h (by simp at hm ⊢; omega)
    simp [ks, z, argRefs, List.count_eq_zero_of_not_mem hm]

/-- **The ledger premise at the call's entry, from the discipline, through
a slot lender** (`Discipline.callReads`): the pending increment of `B` is
about an object the call holds, and its balance is zero (the threads'
other reference to it is the pending one's), so no root keeps it; but
`kP`, whose references outside the call (two) are a root, has an owning
edge to it (the slot lender's chain), which keeps it (`Kept.edge`). -/
example : Kept (fun q => ks.g.held q - ks.mine q) ks.g.L ks.g.D ks.g.V.heap 0x300 ∧
    keptBalance (fun q => ks.g.held q - ks.mine q) ks.g.L 0x300 = 0 := by
  have hR := kdisc.callReads (G := fun _ => False) ks_mine (fun _ h => h.elim)
  refine ⟨(hR.target (.incPending 0x300) (by simp [ks]) 0x300 (.root (.inl (by decide))) rfl B kB
    (by decide)).resolve_left (by simp [InFlight.src]), by decide⟩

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

/-- The second round's domain at a state of `gC` with `B`'s counts as
at the return and no reference to it parked. -/
theorem kDom₂ (E : RuntimeEnv A) {τ : RunState} (hV : τ.g.V.heap 0x100 = some gC) :
    ApplyDom A [] kQ kQ khf idSpecs E (fun _ _ => True) 1 τ 0x100 [box 3] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  intro hdr fn ar fixed ho
  have e := ho.symm.trans hV
  cases e
  simp only [show applyCase ([] : List Nat).length 1 [box 3].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw => ?_,
    fun h => absurd (show (0x100 : Nat) = 0x300 from h) (by decide), fun hx => ?_⟩⟩,
    fun spec hS V₁ rd₁ _ s₁' _ => ?_⟩
  · rw [gRefs] at hw; cases hw
  · have hI : (τ.g.V.heap.incEach []) 0x100 = some gC := by simp [LeanHeap.incEach, hV, incIter]
    exact absurd hx (no_exhaust hI (by decide) _)
  · simp only [idSpecs, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    exact idLifts (by decide) trivial V₁ rd₁

/-- The domain of `lean_apply_2(eC, gC, box 3)`, the second round's
at the state `OverExit` names. -/
theorem kDom (E : RuntimeEnv A) : ApplyDom A [] kQ kQ khf idSpecs E (fun _ _ => True) 2 ks 0x40 [0x100, box 3] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  intro hdr fn ar fixed ho
  rw [ks, kV_f] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 1 [0x100, box 3].length = .over false by decide]
  refine ⟨fun _ h => absurd (show (0x40 : Nat) = 0x300 from h) (by decide),
    fun _ => ⟨fun x hx ht => ?_, fun h => (nomatch h)⟩, fun h => absurd rfl h, fun h => (nomatch h),
    fun _ h => absurd rfl h, fun spec hS n V₀ rd₀ hoc s₁ hOE => ?_⟩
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
  refine idLifts (by decide) ⟨fun _ h => absurd rfl h, fun V₃ rd₃ hret σ₃ hOX => ?_⟩ _ rd₀
  have hV₃ : V₃.heap = (kV.retire 0x40 n).heap := by
    unfold OverReturn at hret
    simp only [Bool.false_eq_true, ↓reduceIte] at hret
    rw [iteT (show eHdr.rc = 1 from rfl)] at hret
    rw [hret.2.2.1]; rfl
  -- the state `OverExit` names: the ledger the code's end's, no marking
  obtain ⟨L'', raw'', resv'', mt'', -, -, hL'', rfl⟩ := hOX
  have hL₃ := hL'' (by decide)
  subst hL₃
  refine kDom₂ E ?_
  rw [hV₃]; simp [AllocView.retire, LeanHeap.erase]; rfl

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
  ⟨0x380, [0x380], [0x380], markWorklistInline, [], [], false, heldOf [(0x380, 1), (0x300, 1)], false, none⟩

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
    (fun x hx => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl hcw rfl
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

/-- **The marking's start is no other thread's step**: at a state where
the call holds one of `B`'s two references and one increment of it is
pending, the other threads' one reference is the pending one, which a
marking may not park (`OtherStep.notPending`, unguarded: `B` is none of
the caller's frame's). -/
theorem kStart_not_other {σ : RunState} (hmk : σ.g.marks = []) (hm : σ.mine 0x300 = 1)
    (hh : σ.g.held 0x300 = 2) (hi : σ.g.L.count (.incPending 0x300) = 1) :
    ¬ OtherStep A [] kQ khf (fun _ => 0) (fun _ => 0) σ
      ⟨{ σ.g with marks := σ.g.marks ++ [kmark] }, σ.mine, σ.mineTok, σ.hfTok, σ.callWin⟩ := by
  intro h
  have h1 := h.notPending 0x300
  have hpk : ({ σ.g with marks := σ.g.marks ++ [kmark] } : GState).markHeld 0x300 = 1 := by
    simp [GState.markHeld, Marking.foreign, hmk, kmark, heldOf, List.lookup]
  have hf0 : khf 0x300 = 0 := by decide
  simp only at h1
  rw [hpk, hm, hh, hi, hf0] at h1
  omega

/-- **The parked state is not reached**: from `ks` (laid out, in the
discipline), the composed run of `apply_oversat` (`OverCall.composeRun`,
the identity's run nested) reaches the state `OverExit` names, where the
second round's domain holds; another thread's marking could start there
(`kStart`, a `MarkSplit`), parking a reference to `B`, but that start is
no other thread's step (`kStart_not_other`): the other threads' one
reference to `B` is the one whose increment is pending. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (σ₃ : RunState),
    GRun (OwnStep A [] kQ khf) (OtherStep A [] kQ khf) c p ks σ₃ ∧
      ApplyDom A [] kQ kQ khf idSpecs E (fun _ _ => True) 1 σ₃ 0x100 [box 3] ∧
      MarkSplit A kQ σ₃.g { σ₃.g with marks := σ₃.g.marks ++ [kmark] } ∧
      ¬ OtherStep A [] kQ khf (fun _ => 0) (fun _ => 0) σ₃
        ⟨{ σ₃.g with marks := σ₃.g.marks ++ [kmark] }, σ₃.mine, σ₃.mineTok, σ₃.hfTok, σ₃.callWin⟩ := by
  obtain ⟨s₁, hOE, hV, hrd, -, -, hL, hmk₁, -, -, -, -, -, -, -, -, hk⟩ :=
    OverCall.composeRun (A := A) (Q := kQ) (hf := khf) (k := 1) (args := [0x100, box 3]) ks
      kOverCall rfl kdisc (fun _ h => h) (fun _ h h' => absurd h h') klaid ktoks (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 3)]
        by_cases h : q ∈ [0x40, 0x100, 0x300, 0x380, 0x500]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
        · have h1 : q ≠ 0x100 := fun e => h (by simp [e])
          have h2 : q ≠ 0x40 := fun e => h (by simp [e])
          simp [argRefs, single, h1, h2])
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
  have hm₃' : σ₃.mine 0x300 = 1 := by rw [hmine]; decide
  have hh₃ : σ₃.g.held 0x300 = 2 := by rw [hheld]; decide
  exact ⟨_, _, σ₃, hrun.of_above, kDom₂ E hg,
    kStart hV₃ hrd₃ (by rw [hheld]; decide) hD₃ hmk₃,
    kStart_not_other hmk₃ hm₃' hh₃ hK0⟩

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


/-! ## An object lent for in-place updates, dropped by a phase

`xX`, a single-threaded constructor at count 2, protected (`xQ`): the
caller's frame holds one reference and the call the other. The caller
lends it to the application for in-place updates: the application's own
steps protect nothing (`xQ₀`), the other threads' steps and the
discipline protect `xX`. `lean_apply_1` of a scalar to `xX` takes the
scalar arm, whose drop of `xX` changes a protected single-threaded
object: outside every domain that asks the phases at the discipline's
protected objects (`ApplyDom A [] xQ xQ` fails), within the mixed one
(`ApplyDom A [] xQ₀ xQ`), and `ApplyAux.nestRunMut` relates `xX` at the end
to it at the start by an `InPlaceRun`, its count 2 to 1. -/
def xX : Obj := (⟨2, 8, 0, 0⟩, .ctor [] [])

def xl : List (Nat × Obj) := [(0x40, xX)]

def xV : AllocView := ⟨.ofList xl, [], [(0x40, 8)]⟩

def xrd : ByteReader := readerOf xl

def xheld : Nat → Nat := heldOf [(0x40, 2)]

def xmine : Nat → Nat := heldOf [(0x40, 1)]

def xhf : Nat → Nat := heldOf [(0x40, 1)]

def xQ : Nat → Prop := fun q => q = 0x40

def xQ₀ : Nat → Prop := fun _ => False

def xs : RunState := ⟨⟨xV, xrd, xheld, [], [], [], [], [], [], []⟩, xmine, fun _ => False, fun _ => False, none⟩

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

theorem not_reach_xX {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach xV.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ xl, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem xs_at : xs.g.V.heap 0x40 = some xX := rfl

theorem xsum (q : Nat) : heldOf [(0x40, 1)] q + heldOf [(0x40, 1)] q ≤ heldOf [(0x40, 2)] q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp only [heldOf_one _ e]; omega

theorem xdisc : Discipline xQ xhf xs where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv xV xheld [] [] from
    ⟨globalCount_of_check (l := xl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => xsum q
  committed := RunState.committed_of_nil rfl fun q => xsum q
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList xl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [xs_at] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_xX ?_, not_reach_xX ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [xs_at] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [xs])
  pendingEdge := .of_nil (by simp [xs]) fun _ _ => by simp [xs]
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

theorem xlaid : xs.Laid A xhf := xwf.laid.laidOff

theorem xtoks : xs.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [xs, xV] at hb

/-- `xX` after its drop, at count 1. -/
def xV₁ : AllocView := { xV with heap := xV.heap.setRc 0x40 1 }

def xrd₁ : ByteReader := writeBytes xrd 0x40 (rcBytes 1)

theorem xdec : DecRef 0x40 xV xrd (.ok (xV₁, xrd₁)) := by
  refine ⟨xX, rfl, ?_⟩
  simp only [xX, decRef_st (show (1 : Int) < 2 by decide)]
  simp only [show ¬ ((2 : Int) - 1 = 2) by decide, ↓reduceIte]
  exact ⟨_, rfl, rfl, fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes 1) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- `lean_apply_1(lean_box(0), xX)`: the scalar arm drops `xX`. -/
theorem xApply (E : RuntimeEnv A) :
    ApplyAux idSpecs E 1 (box 0) [0x40] xV xrd (.ok (box 0, xV₁, xrd₁)) := by
  simp only [ApplyAux]
  rw [iteT (box_isScalar 0)]
  exact ⟨by trivial, show DecEach [0x40] xV xrd xV₁ xrd₁ from ⟨xV₁, xrd₁, xdec, rfl, rfl⟩⟩

/-- The mixed domain holds: the drop touches no object the
application's own steps protect (none). -/
theorem xDom (E : RuntimeEnv A) : ApplyDom A [] xQ₀ xQ xhf idSpecs E (fun _ _ => True) 1 xs (box 0) [0x40] := by
  have hno := no_exhaust (H := xV.heap) (a := 0x40) (o := xX) rfl (by decide)
  simp only [ApplyDom, ApplyDomP]
  rw [iteT (box_isScalar 0)]
  simp only [DecEachDom]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  exact ⟨⟨⟨fun c hc => absurd hc (hno c), fun _ _ h => h.elim⟩,
    fun _ _ _ _ _ => trivial⟩, fun _ _ _ _ _ => trivial⟩

/-- The domain asking the phases at the discipline's protected objects
fails: the scalar arm's drop touches `xX`, single-threaded and
protected. -/
theorem xDom_not (E : RuntimeEnv A) : ¬ ApplyDom A [] xQ xQ xhf idSpecs E (fun _ _ => True) 1 xs (box 0) [0x40] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteT (box_isScalar 0)]
  simp only [DecEachDom]
  rw [iteF (show ¬ IsScalar 0x40 by decide)]
  rintro ⟨⟨⟨-, hch⟩, -⟩, -⟩
  exact hch 0x40 xX rfl xs_at (by decide) (.inl rfl)

/-- **The lent object across the application** (`ApplyAux.nestRunMut`):
`xX` at the end is related to `xX` at the start by an `InPlaceRun` at
the caller's frame's one reference, its count moved from 2 to 1. -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
    TRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) tr c p xs u ∧ u.g.V = xV₁ ∧
      ∃ o', u.g.V.heap 0x40 = some o' ∧ InPlaceRun (xhf 0x40) xX o' ∧ o'.1.rc = 1 := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, -, -, hip, -⟩ := ApplyAux.nestRunMut (A := A)
    (fun _ h => h.elim) (fun x hx _ => by subst hx; decide) idSpecs_opsOnly 1 xs (xApply E) (xDom E) xdisc xlaid
    xtoks (GState.callIdle_nil rfl) fun q => by
      rw [argRefs_cons_scalar (box_isScalar 0)]
      show argRefs [0x40] q ≤ heldOf [(0x40, 1)] q
      by_cases e : q = 0x40
      · subst e; decide
      · have e' : (0x40 : Nat) ≠ q := fun h => e h.symm
        simp [argRefs, e']
  obtain ⟨o, o', ho, ho', hrun⟩ := hip 0x40 rfl fun h => h
  rw [xs_at] at ho; cases ho
  refine ⟨tr, c, p, u, htr, hV, o', ho', hrun, ?_⟩
  rw [hV, show xV₁.heap 0x40 = some (⟨1, 8, 0, 0⟩, .ctor [] []) by decide] at ho'
  cases ho'; rfl

/-- **The lent object across the application** (`ApplyAux.nestRunMutLent`, the general form):
`xX` at the end is related to `xX` at the start by a `LentRun` at
the caller's frame's one reference, its count moved from 2 to 1. -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
    TRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) tr c p xs u ∧ u.g.V = xV₁ ∧
      ∃ o', u.g.V.heap 0x40 = some o' ∧ LentRun (xhf 0x40) xX o' ∧ o'.1.rc = 1 := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, -, -, hip, -⟩ := ApplyAux.nestRunMutLent (A := A)
    (fun _ h => h.elim) (fun x hx _ => by subst hx; decide) 1 xs (xApply E) (xDom E) xdisc xlaid
    xtoks (GState.callIdle_nil rfl) fun q => by
      rw [argRefs_cons_scalar (box_isScalar 0)]
      show argRefs [0x40] q ≤ heldOf [(0x40, 1)] q
      by_cases e : q = 0x40
      · subst e; decide
      · have e' : (0x40 : Nat) ≠ q := fun h => e h.symm
        simp [argRefs, e']
  obtain ⟨o, o', ho, ho', hrun⟩ := hip 0x40 rfl fun h => h
  rw [xs_at] at ho; cases ho
  refine ⟨tr, c, p, u, htr, hV, o', ho', hrun, ?_⟩
  rw [hV, show xV₁.heap 0x40 = some (⟨1, 8, 0, 0⟩, .ctor [] []) by decide] at ho'
  cases ho'; rfl

/-! ## An object lent for in-place updates, dropped by a closure's code

`yX`, a single-threaded constructor at count 3, protected (`xQ`) and
lent to the application (`xQ₀`), the caller's frame holding one
reference and the call two; `yC`, an exclusive closure of arity 2 whose
code (`dSpec`) drops its first argument and returns its second, applied
to `yX` and a scalar, passing one of the call's two references:
`lean_apply_2` takes the saturated arm, frees `yC` and calls the code
at its entry, from which the code drops `yX` from 3 to 2. The code's contract at the callee's entry,
asked with the lift's read restriction at the application's own steps'
protected objects, holds (`ApplyDom A [] xQ₀ xQ`); asked at the
discipline's, it fails (`LiftEntry.protect`: the code reads `yX`,
protected and single-threaded). `ApplyAux.nestRunMut` relates `yX` at
the end to it at the start by an `InPlaceRun` through the code's run
nested in the caller's, and, the call keeping its other reference,
`yX` is its loan at every state of that run (`ApplyAux.nestKept`). -/
def yX : Obj := (⟨3, 8, 0, 0⟩, .ctor [] [])

def yHdr : ObjHdr := ⟨1, 0, 0, Layout.tagClosure⟩

def yC : Obj := (yHdr, .closure 0x1000 2 [])

def yl : List (Nat × Obj) := [(0x40, yX), (0x100, yC)]

def yV : AllocView := ⟨.ofList yl, [], [(0x40, 8), (0x100, 24)]⟩

def yrd : ByteReader := readerOf yl

def yheld : Nat → Nat := heldOf [(0x40, 3), (0x100, 1)]

def ymine : Nat → Nat := heldOf [(0x40, 2), (0x100, 1)]

def ys : RunState := ⟨⟨yV, yrd, yheld, [], [], [], [], [], [], []⟩, ymine, fun _ => False, fun _ => False, none⟩

theorem ywf : yV.WF A yrd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ yV.blocks, ((LeanHeap.ofList yl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ yl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList yl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [yV] at hq

theorem not_reach_yX {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach yV.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ yl, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem ys_at : ys.g.V.heap 0x40 = some yX := rfl

theorem ysum (q : Nat) : ymine q + xhf q ≤ yheld q := by
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  have b1 : (q == 0x40) = false := by simpa using e1
  have b2 : (q == 0x100) = false := by simpa using e2
  have z : ∀ n m : Nat, heldOf [(0x40, n), (0x100, m)] q = 0 := fun n m => by
    simp [heldOf, List.lookup, b1, b2]
  simp only [ymine, yheld, xhf, z, heldOf_one _ e1]; omega

theorem ydisc : Discipline xQ xhf ys where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv yV yheld [] [] from
    ⟨globalCount_of_check (l := yl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl ysum
  committed := RunState.committed_of_nil rfl ysum
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList yl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [ys_at] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_yX ?_, not_reach_yX ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [ys_at] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
  staleSource _ _ h := absurd h (by simp [ys])
  pendingEdge := .of_nil (by simp [ys]) fun _ _ => by simp [ys]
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

theorem ylaid : ys.Laid A xhf := ywf.laid.laidOff

theorem ytoks : ys.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ys, yV] at hb

/-- After `yC`'s free, and after the code's drop of `yX`. -/
def yV₁ : AllocView := yV.freeObj 0x100

def yV₂ : AllocView := { yV₁ with heap := yV₁.heap.setRc 0x40 2 }

def yrd₂ : ByteReader := writeBytes yrd 0x40 (rcBytes 2)

theorem yV₁_X : yV₁.heap 0x40 = some yX := by decide

theorem yrel : ReleaseClosure 0x100 ys.g.V ys.g.rd yV₁ yrd :=
  ⟨yHdr, 0x1000, 2, [], rfl, by
    rw [iteT (show yHdr.rc = 1 from rfl)]
    exact ⟨yC, 24, rfl, by decide, rfl, fun _ _ => rfl⟩⟩

/-- The only view the release of `yC` leaves. -/
theorem yrel_view {V₁ : AllocView} {rd₁ : ByteReader} (h : ReleaseClosure 0x100 ys.g.V ys.g.rd V₁ rd₁) :
    V₁ = yV₁ := by
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [show ys.g.V.heap 0x100 = some yC from rfl] at ho
  cases ho
  rw [iteT (show yHdr.rc = 1 from rfl)] at h
  obtain ⟨o, n, -, -, rfl, -⟩ := h
  rfl

theorem ydec : DecRef 0x40 yV₁ yrd (.ok (yV₂, yrd₂)) := by
  refine ⟨yX, yV₁_X, ?_⟩
  simp only [yX, decRef_st (show (1 : Int) < 3 by decide)]
  simp only [show ¬ ((3 : Int) - 1 = 3) by decide, ↓reduceIte]
  exact ⟨_, yV₁_X, rfl, fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes 2) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem yTaskFree : TaskFree yV₁.heap 0x40 := fun c hc o ho _ size fs he => by
  obtain rfl := reach_leaf yV₁_X rfl hc
  rw [yV₁_X] at ho; cases ho; cases he

/-- The code's execution: the drop of `yX`, the scalar returned. -/
theorem yExec : dSpec.Exec ([] ++ [0x40, box 0]) yV₁ yrd
    (⟨[⟨yV₂, yrd₂, resultRefs (box 0), [], []⟩], none⟩ : CallObs).toI
    (.ok (box 0, yV₂, yrd₂)) :=
  ⟨0x40, rfl, by decide, box_isScalar 0, by decide, yTaskFree, ydec, rfl⟩

/-- `lean_apply_2(yC, yX, box 0)`: `yC` freed, then its code drops `yX`. -/
theorem yApply (E : RuntimeEnv A) :
    ApplyAux dSpecs E 1 0x100 [0x40, box 0] yV yrd (.ok (box 0, yV₂, yrd₂)) := by
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  refine ⟨yHdr, 0x1000, 2, [], rfl, ?_⟩
  simp only [show applyCase ([] : List Nat).length 2 [0x40, box 0].length = .exact by decide]
  exact ⟨dSpec, rfl, yV₁, yrd, yrel, trivial, _, yExec⟩

/-- The release's domain at either protected set: `yC` exclusive, of no
stale entry, allocator-backed and protected by neither. -/
theorem yRelDom {P : Nat → Prop} (hP : ¬ P 0x100) : ReleaseDom P ys.g 0x100 yHdr 0x1000 2 [] :=
  ⟨fun _ => ⟨StaleOnly.nil _, by unfold AllocBacked; decide, hP⟩, fun h => absurd rfl h⟩

/-- The code's contract at the callee's entry after `yC`'s release, its
read restriction at `xQ₀`: legal (`dLegal`), what it reads `yX` alone,
a leaf, allocator-backed. -/
theorem yLiftsSeq {E : RuntimeEnv A} {hf : Nat → Nat} {V₁ : AllocView} {rd₁ : ByteReader} {s₁ : RunState}
    (hrel : ReleaseClosure 0x100 ys.g.V ys.g.rd V₁ rd₁) (hRE : ReleaseEntry ys 0x100 [] V₁ rd₁ s₁) :
    CodeLiftsAt A xQ₀ xQ hf E (s₁.callee (argRefs ([] ++ [0x40, box 0]))) dSpec ([] ++ [0x40, box 0])
      V₁ rd₁ fun _ _ => True := by
  obtain rfl := yrel_view hrel
  have hL : s₁.g.L = [] := by
    obtain ⟨-, -, K, hK, rfl⟩ := hRE
    obtain ⟨o, ho, h1, -⟩ := hK
    rw [show ys.g.V.heap 0x100 = some yC from rfl] at ho
    cases ho
    rw [h1 rfl]; rfl
  intro _ _ _ _ hV _ _ _ _
  refine ⟨dLegal, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨_, -, -, -, -, -, -, rfl⟩ := hx
  refine ⟨_, rfl, fun _ => ?_, fun _ _ => trivial⟩
  have hxs : ∀ q, argRefs ([] ++ [0x40, box 0]) q = single 0x40 q := fun q => by
    show argRefs [0x40, box 0] q = _
    rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
    simp [argRefs]
  have ha : ∀ a, 0 < argRefs ([] ++ [0x40, box 0]) a → a = 0x40 := fun a h => by
    rw [hxs] at h; simp only [single] at h; split at h <;> first | assumption | omega
  have hr : ∀ c, Reachable yV₁.heap
      (fun q => 0 < argRefs ([] ++ [0x40, box 0]) q ∨ dSpec.globals q) c → c = 0x40 :=
    fun c hc => hc.lift (P := (· = 0x40)) (fun q hq => hq.elim (ha q) fun h => h.elim)
      fun a o b hao hb e => by subst e; rw [yV₁_X] at hao; cases hao; cases hb
  refine ⟨by simp only [RunState.callee, hL]; exact CallReads.nil, fun c hc o ho _ => ?_, fun g hg => hg.elim, fun c _ hq => hq.elim,
    fun c o ho => ?_⟩
  · simp only [RunState.callee] at hV hc ho ⊢
    rw [hV] at hc ho ⊢
    obtain rfl := hr c hc
    rw [yV₁_X] at ho; cases ho
    exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
  · simp only [RunState.callee] at hV ho
    rw [hV] at ho
    simp only [yV₁, AllocView.freeObj, LeanHeap.erase] at ho
    split at ho
    · cases ho
    · have := mem_of_lookup ho
      simp only [yl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩

/-- `yLiftsSeq` as the contract among other threads. -/
theorem yLifts {Ψ : RetPolicy} {E : RuntimeEnv A} {hf : Nat → Nat} {V₁ : AllocView} {rd₁ : ByteReader} {s₁ : RunState}
    (hrel : ReleaseClosure 0x100 ys.g.V ys.g.rd V₁ rd₁) (hRE : ReleaseEntry ys 0x100 [] V₁ rd₁ s₁) :
    ILiftsAt A Ψ xQ₀ xQ hf E (s₁.callee (argRefs ([] ++ [0x40, box 0]))) dSpec ([] ++ [0x40, box 0])
      V₁ rd₁ fun _ _ => True :=
  (yLiftsSeq hrel hRE).iLiftsAt (fun _ _ _ _ _ => Iff.rfl) fun _ h => h.elim


/-- The mixed domain holds. -/
theorem yDom (E : RuntimeEnv A) : ApplyDom A [] xQ₀ xQ xhf dSpecs E (fun _ _ => True) 1 ys 0x100 [0x40, box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x100 by decide)]
  intro hdr fn ar fixed ho
  rw [show ys.g.V.heap 0x100 = some yC from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 2 [0x40, box 0].length = .exact by decide]
  refine ⟨yRelDom fun h => h, fun spec hS V₁ rd₁ hrel s₁ hRE => ?_⟩
  simp only [dSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  exact yLifts hrel hRE

/-- The domain asking the code's operations' domains at the discipline's
protected objects fails: at the callee's entry (of the discipline, laid
out, `ReleaseClosure.nestRun`), the code's drop of `yX`, protected at
count 3, touches it (`LiftStepOK`'s drop clause, which `ILifts` asks of
the observed execution's operation). -/
theorem yDom_not (E : RuntimeEnv A) : ¬ ApplyDom A [] xQ xQ xhf dSpecs E (fun _ _ => True) 1 ys 0x100 [0x40, box 0] := by
  intro h
  simp only [ApplyDom, ApplyDomP] at h
  rw [iteF (show ¬ IsScalar 0x100 by decide)] at h
  have h := h yHdr 0x1000 2 [] rfl
  simp only [show applyCase ([] : List Nat).length 2 [0x40, box 0].length = .exact by decide] at h
  obtain ⟨hR, hC⟩ := h
  obtain ⟨s₁, hRE, hV, hrd, -, -, -, hidle, -, -, -, hdc, hlc, -⟩ :=
    ReleaseClosure.nestRun (Ψ := []) (args := [0x40, box 0]) ys yrel rfl ydisc (fun _ h => h)
      (fun _ h h' => absurd h h') ylaid (GState.callIdle_nil rfl) (fun q => by
        rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
        by_cases e1 : q = 0x40
        · subst e1; decide
        by_cases e2 : q = 0x100
        · subst e2; decide
        simp [argRefs, single, e1, e2]) hR.1 hR.2
  have htok : s₁.g.TokensOK := by
    obtain ⟨-, -, K, -, rfl⟩ := hRE
    refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [ys, yV₁, yV, AllocView.freeObj] at hb
  obtain ⟨-, hX⟩ := hC dSpec rfl yV₁ yrd yrel s₁ hRE hdc hlc htok hidle hV hrd rfl (fun _ h => h) trivial
  obtain ⟨-, ⟨-, hD, -⟩, -⟩ := hX _ (box 0) yV₂ yrd₂ yExec
  have hdrop := hD 0x40 (show 0 < argRefs ([] ++ [0x40, box 0]) 0x40 by decide) ydec
    (funext fun q => by
      by_cases e : q = 0x40
      · subst e; decide
      · show resultRefs (box 0) q = argRefs [0x40, box 0] q - _
        rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
        simp [resultRefs, box_isScalar, e, single, argRefs])
  exact hdrop.2 0x40 yX rfl yV₁_X (by decide) (.inl rfl)

/-- The call's argument list's references: `yC` and one of `yX`'s. -/
theorem yArgs (q : Nat) : argRefs [0x100, 0x40, box 0] q ≤ ys.mine q := by
  rw [argRefs_cons_obj (by decide), argRefs_cons_obj (by decide),
    argRefs_cons_scalar (box_isScalar 0)]
  by_cases e1 : q = 0x40
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  simp [argRefs, single, e1, e2]

/-- `yX` is the call's loan at the start: the frame's reference and the
call's two are all of them, and nothing refers to it. -/
theorem yLoan : LoanLive xhf ys 0x40 yX := by
  refine ⟨rfl, by decide, not_reach_yX ?_, not_reach_yX (by simp [ys]), GState.not_reserved_nil rfl _⟩
  rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
  · exact absurd h (by decide)
  · rw [ys_at] at ho'; cases ho'; exact absurd h0 (by decide)

/-- **The lent object across a closure's code** (`ApplyAux.nestRunMut`):
`yX` at the end, after the code's drop, is related to `yX` at the start
by an `InPlaceRun` at the caller's frame's one reference, its count
moved from 3 to 2. -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
    TRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) tr c p ys u ∧ u.g.V = yV₂ ∧
      ∃ o', u.g.V.heap 0x40 = some o' ∧ InPlaceRun (xhf 0x40) yX o' ∧ o'.1.rc = 2 := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, -, -, hip, -⟩ := ApplyAux.nestRunMut (A := A)
    (fun _ h => h.elim) (fun x hx _ => by subst hx; decide) dSpecs_opsOnly 1 ys (yApply E) (yDom E) ydisc ylaid
    ytoks (GState.callIdle_nil rfl) yArgs
  obtain ⟨o, o', ho, ho', hrun⟩ := hip 0x40 rfl fun h => h
  rw [ys_at] at ho; cases ho
  refine ⟨tr, c, p, u, htr, hV, o', ho', hrun, ?_⟩
  rw [hV, show yV₂.heap 0x40 = some (⟨2, 8, 0, 0⟩, .ctor [] []) by decide] at ho'
  cases ho'; rfl

/-- **The lent object across a closure's code** (`ApplyAux.nestRunMutLent`, the general form):
`yX` at the end, after the code's drop, is related to `yX` at the start
by a `LentRun` at the caller's frame's one reference, its count
moved from 3 to 2. -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
    TRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) tr c p ys u ∧ u.g.V = yV₂ ∧
      ∃ o', u.g.V.heap 0x40 = some o' ∧ LentRun (xhf 0x40) yX o' ∧ o'.1.rc = 2 := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, -, -, hip, -⟩ := ApplyAux.nestRunMutLent (A := A)
    (fun _ h => h.elim) (fun x hx _ => by subst hx; decide) 1 ys (yApply E) (yDom E) ydisc ylaid
    ytoks (GState.callIdle_nil rfl) yArgs
  obtain ⟨o, o', ho, ho', hrun⟩ := hip 0x40 rfl fun h => h
  rw [ys_at] at ho; cases ho
  refine ⟨tr, c, p, u, htr, hV, o', ho', hrun, ?_⟩
  rw [hV, show yV₂.heap 0x40 = some (⟨2, 8, 0, 0⟩, .ctor [] []) by decide] at ho'
  cases ho'; rfl

/-- **A passed and kept loan** (`ApplyAux.nestKept`): along one run, the
code drops the reference to `yX` passed to it (the end at `yV₂`, `yX` at
count 2), while `yX` stays the call's loan at every state and at the
end, by its other reference, the end idle. -/
example (E : RuntimeEnv A) : ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
    TRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) tr c p ys u ∧ u.g.V = yV₂ ∧
      u.g.CallIdle ∧ (∀ st ∈ tr, ∃ ob, LoanLive xhf st.post 0x40 ob) ∧
      ∃ o', LoanLive xhf u 0x40 o' ∧ InPlaceRun 0 yX o' ∧ o'.1.rc = 2 := by
  obtain ⟨tr, c, p, u, htr, hV, -, -, -, hui, hall, o', hl', hrun⟩ := ApplyAux.nestKept (A := A)
    (fun _ h => h.elim) (fun x hx _ => by subst hx; decide) dSpecs_opsOnly 1 ys (yApply E) (yDom E) ydisc ylaid
    ytoks (GState.callIdle_nil rfl) yArgs yLoan (by decide) rfl (by decide)
  refine ⟨tr, c, p, u, htr, hV, hui, hall, o', hl', hrun, ?_⟩
  have ho' := hl'.1
  rw [hV, show yV₂.heap 0x40 = some (⟨2, 8, 0, 0⟩, .ctor [] []) by decide] at ho'
  cases ho'; rfl

/-! ### `yX` under the call's own marking

`ApplyAux.nestKept` covers every object of `Q`, `yX` in `xQ \ xQ₀`
among them (the passed and kept loan above), because the run it states
is an idle call's (`ApplyAux.nestRunIdle`): only other threads'
markings reserve along it, none of `Q`. Its merged proof route,
`Discipline.reserved` at each state with no idleness, fails after
SC-2: the call's own marking may reserve and mark an object of `Q \ Q₀`
(its walks check `xQ₀` alone). Run alone, the call's `lean_mark_mt` of
`yX` is a mark segment from `ys` (`MarkSegment.solo`). Across it (a)
the caller sees `yX` by a `LentRun` at its frame's reference
(`GRun.callMut`), and (b) no loan of `yX` related to `yX` at the start
by an `InPlaceRun` remains: `yX` ends at `markMtRc 3 = -3`, which no
`InPlaceRun` from an unshared count reaches (`InPlaceRun.unshared`). So
a statement over every run of `OwnStepM A Ψ Q₀ Q hf`, such as
`ApplyAux.nestKeptLent`, covers `Q₀` alone. -/

theorem yMarkSet : MarkSet isUnshared ys.g.V.heap 0x40 [0x40] := by
  have h := markSet_of_check (P := isUnshared) (H := ys.g.V.heap) (r := 0x40) (fuel := 1) (by decide)
  have e : markClosure isUnshared ys.g.V.heap 1 (markStart isUnshared ys.g.V.heap 0x40) = [0x40] := by
    decide
  rw [e] at h; exact h

theorem yPre : MarkMtPre 0x40 ys.g.V := by
  refine ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := yl) ho
  simp only [yl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [yX, yC]

theorem yOwned : ¬ Accessible xhf ys 0x40 ∧ ¬ DelAccess ys 0x40 :=
  ydisc.owned 0x40 yX rfl ys_at (by decide)

/-- The call's own marking of `yX`, alone, from `ys`: a run of the own
steps at `xQ₀` and the discipline's `xQ`, ending with `yX` at `-3`. -/
theorem yMarkRun : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p ys u ∧
      u.g.V.heap 0x40 = some ({ yX.1 with rc := -3 }, yX.2) := by
  obtain ⟨t, ht, hte⟩ : ∃ t, MarkRun isUnshared markMtRc (.start ys.g.V.heap 0x40) t ∧ t.todo = [] := by
    obtain ⟨S, hS, -⟩ := ydisc.inv.1
    exact markRun_terminates_of (P := isUnshared) (f := markMtRc) (fun _ h => isUnshared_markMtRc h) hS
      (.inr rfl) (fun h => absurd h (by decide))
      fun c hc o' ho' b hb =>
        (((MarkReach.callAccessible ydisc (by decide) hc).child ydisc ho' hb).live_of ydisc).1
  have hp : ∀ x ∈ [0x40], x = 0x40 := fun x hx => by simpa using hx
  obtain ⟨V, rd, K, hS, hW, -⟩ := MarkSegment.solo (A := A) (Ψ := []) (Q₀ := xQ₀) ydisc ylaid
    (GState.callIdle_nil rfl) ys_at (by decide) (by decide) yPre yMarkSet (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil rfl x)
    (fun x hx h => by rw [hp x hx] at h; exact yOwned.1 h.accessible)
    (fun x hx h => by rw [hp x hx] at h; exact yOwned.2 h)
    (fun x _ => GState.not_pendReach_nil rfl x) ht hte
  obtain ⟨c, p, hrun⟩ := hS.grun
  exact ⟨c, p, _, hrun, by show V.heap 0x40 = _; rw [hW.1]; decide⟩

/-- **(a) `yX` across the call's own marking, a `LentRun`** at the
caller's frame's reference (`GRun.callMut`). -/
example : ∃ (c p : Nat → Nat) (u : RunState) (o' : Obj),
    GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p ys u ∧
      u.g.V.heap 0x40 = some o' ∧ LentRun (xhf 0x40) yX o' ∧ o'.1.rc = -3 := by
  obtain ⟨c, p, u, hrun, hu⟩ := yMarkRun
  obtain ⟨o, o', ho, ho', hlr⟩ := (hrun.callMut ydisc (fun _ h => h.elim) (fun x hx _ => by subst hx; decide)).2.2.2.2.2 0x40 rfl id
  rw [ys_at] at ho; cases ho
  rw [hu] at ho'; cases ho'
  exact ⟨c, p, u, _, hrun, hu, hlr, rfl⟩

/-- **(b) The merged proof route fails for `yX`**: at the end of a run
of `OwnStepM A [] xQ₀ xQ xhf` taking the call's own marking, no object is
related to `yX` by an `InPlaceRun` at any count of references, so not by
`nestKept`'s `InPlaceRun 0`; `ApplyAux.nestKept` holds of the idle-call
witness, not of every such run. -/
example : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] xQ₀ xQ xhf) (OtherStep A [] xQ xhf) c p ys u ∧
      ¬ ∃ o', LoanLive xhf u 0x40 o' ∧ InPlaceRun 0 yX o' := by
  obtain ⟨c, p, u, hrun, hu⟩ := yMarkRun
  refine ⟨c, p, u, hrun, fun ⟨o', hl, hip⟩ => ?_⟩
  have ho' := hl.1
  rw [hu] at ho'; cases ho'
  exact absurd (InPlaceRun.unshared hip (by decide)) (by decide)

/-! ### The merged statements, kept (SC-2: kept, not weakened)

`ApplyAux.nestRunMut`, `ApplyAux.nestKept` and `ApplyAux.nestKept_or_published`
are main's statements before SC-2, copied verbatim but for the premise
that every code is observed as operations alone (`CodeSpecs.OpsOnly`,
S2): they are proved over the idle-call witness
(`ApplyAux.nestRunIdle`), and a code whose execution marks a lent object
refutes them (`LentMark`, `nestKept_marking_false`); their general forms
over a marking code are `ApplyAux.nestRunMutLent`,
`ApplyAux.nestKeptLent` and `ApplyAux.nestKeptLent_or_published`. -/

set_option linter.unusedVariables false in
example : type_of% @ApplyAux.nestRunMut =
    ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hops : CodeSpecs.OpsOnly S) (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q),
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ x o, LoanLive hf σ x o → LoanTrace hf x o tr) ∧
      (∀ x, Q x → ¬ Q₀ x → ∃ o o', σ.g.V.heap x = some o ∧ u.g.V.heap x = some o' ∧
        InPlaceRun (hf x) o o') ∧
      ∀ st ∈ tr, st.own = true → ∀ q, σ.mine q - argRefs (f :: args) q ≤ st.post.mine q := rfl

set_option linter.unusedVariables false in
example : type_of% @ApplyAux.nestKept =
    ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hops : CodeSpecs.OpsOnly S) (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hu : isUnshared o.1.rc = true) (hQx : Q x)
    (hk : argRefs (f :: args) x < σ.mine x),
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧ (∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
      ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o' := rfl

set_option linter.unusedVariables false in
example : type_of% @ApplyAux.nestKept_or_published =
    ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {P : Nat → RunState → Prop}
    {E : RuntimeEnv A} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hops : CodeSpecs.OpsOnly S) (fuel : Nat) (σ : RunState) {f : Nat} {args : List Nat} {r : Nat} {V' : AllocView}
    {rd' : ByteReader} (h : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args) (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hw : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    {x : Nat} {o : Obj} (hx : LoanLive hf σ x o) (hQx : Q x)
    (hk : argRefs (f :: args) x < σ.mine x),
    ∃ (tr : List RunStep) (c p : Nat → Nat) (u : RunState),
      TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
      u.g.CallIdle ∧
      (((∀ st ∈ tr, ∃ ob, LoanLive hf st.post x ob) ∧
          ∃ o', LoanLive hf u x o' ∧ InPlaceRun 0 o o') ∨
        ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (w : RunState) (om : Obj),
          tr = pre ++ st :: tail ∧ TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) pre cp pp σ w ∧
          OwnStepM A Ψ Q₀ Q hf st.c st.p w st.post ∧ st.own = true ∧
          (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post x ob) ∧ LoanLive hf w x om ∧
          InPlaceRun 0 o om ∧ OwnStepPublishes Q₀ hf st.c w st.post x ∧
          isUnshared om.1.rc = false) := rfl

end LeanObjectModelTests.OwnApply
