/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ClosureGlobal
public import LeanObjectModel.RelySteps

/-!
# A call's operations over the global invariant (milestone 5)

A call's operations (`CallStep`, the operation rules) as steps over the
global invariant, and a legal run of them, sequentially: no other
thread's step is in the run, though the ledger keeps the other threads'
entries from before it.

- **Skips at untracked counts** (`UntrackedSkips`): the skips a call's
  own steps record, a `skippedInc` of a `lean_inc_ref_n` or a
  `skippedDrop` of a `lean_dec_ref`, each name an object at an untracked
  raw count after the step that records it (sticky-drop or frozen; a
  persistent or stuck count records none; before the step an increment's
  count may still be tracked). No drop frees such
  an object (`UntrackedSkips.not_freed`: a deletion frees only what it
  exhausts, at a tracked count), and every operation keeps it at an
  untracked count (`incRefN_untracked`, `DecRef.keep_untracked`), so a
  drop's ledger condition, and `StaleOnly` of an object at a tracked
  count, are unaffected by them (not `StaleOnly` of the skip's own
  object, at its untracked count).
- **One step each**: `DecEach`, the skips exactly its drops'
  (`DecEachSkips`), under each drop's own ledger condition at the view it
  runs on (`DecEach.globalInv`) or from the premise over what the words
  reach (`DecEach.globalInv_reads`), and the owned `lean_thunk_get_own` of
  a forced thunk (`ThunkGetOwn.globalInv_forced`, exactly the
  increment's).
- **The run** (`CallGlobal`): `GlobalInv` with the references outside
  the call and the call's own, the ledger from before the call followed
  by the run's skips. It constrains no entry from before the call: each
  operation asks its own condition of them where it runs
  (`StepLedgerOK`: a retain, that its object is not being deleted; a drop, `DropLedgerOK` on the heap it runs on; a write
  in place or a free at count 1 that changes anything of the object but
  its count, or a byte of its extent past `m_rc`, `StaleOnly` and no
  entry from the object). Each operation
  under it keeps the invariant, recording the skips `CallStepSkips` says
  (`CallStep.callGlobal`), so a legal run each of whose steps meets its
  condition does (`LegalRun.callGlobal`, `RunLedgerOK`, the skips
  `TraceSkips` along it), and a return leaves `GlobalInv` with the
  result's reference (`CallPost.globalInv`). A pending transfer on an
  object the call reads whose count no drop of the call can exhaust is
  admitted.
- **A run whose operations are not known** (`CallReads`): no entry from
  before the call is from an object the call reads, each attributed
  increment is backed by its edge, and each entry without a source about
  an object the call reads at a tracked count is about a kept one
  (`Kept`): one whose balance (`keptBalance`: the references outside
  the call `B`, the ledger's net correction, its `stale` and attributed
  increments added back) is at least one, one at an untracked count, or
  one an owning edge from a kept object reaches at a balance of at least
  zero. No drop the call holds exhausts a kept object
  (`Kept.not_exhausts`), and every operation keeps a kept object's body
  (`StepKeeps`), so the premise gives every operation's condition where
  it runs and holds at the next state (`CallGlobal.stepLedgerOK`,
  `CallReads.next`): it is the premise of a callee's whole run
  (`LegalRun.callGlobal_reads`, `CallPost.globalInv_reads`), and of
  application and forcing (`ApplyGlobal.lean`; forcing also asks that
  clearing the thunk's slot keep kept the kept target of each entry
  without a source at a tracked count, `ThunkKeptOff`: a target only
  `stale` entries are about may lose its witness). It is not
  among the apply theorems' sequential preconditions (`EntryOK`); with
  no entry before the call it holds trivially (`CallReads.nil`), and at
  a lifted call's entry the discipline gives it (`Discipline.callReads`,
  `CallLift.lean`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Untracked counts stay untracked -/

/- `logical_none_iff` (a count has no logical value exactly when it is
persistent or at most `LEAN_RC_STICKY_DROP`) is in `Mark.lean`, where the
discipline's `ledgerWF` and a call's markings (`CallInv.markMt`) need it. -/

/-- Drops leave an untracked count as it is. -/
theorem decN_untracked {rc : Int} (h : (rcKind rc).logical = none) (k : Nat) :
    decN rc k = some rc :=
  decN_never (logical_none_iff.mp h) k

theorem decRef_untracked {rc : Int} (h : (rcKind rc).logical = none) : decRef rc = some rc := by
  have := decN_untracked h 1
  simpa [decN] using this

/-- A drop that leaves a count as it is leaves an untracked one. -/
theorem untracked_of_decRef_self {rc : Int} (h : decRef rc = some rc) :
    (rcKind rc).logical = none := by
  refine logical_none_iff.mpr ?_
  unfold decRef decRefCold at h
  by_cases h1 : 1 < rc
  · simp only [h1, ite_true, Option.some.injEq] at h; omega
  · simp only [h1, ite_false] at h
    by_cases h0 : rc = 0
    · exact .inl h0
    · simp only [ne_eq, h0, not_false_eq_true, ite_true] at h
      by_cases h2 : rc = 1
      · simp [h2] at h
      · simp only [h2, not_false_eq_true, ite_true] at h
        by_cases h3 : 0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop
        · rcases h3 with h3 | h3
          · omega
          · exact .inr h3
        · simp only [h3, ite_false] at h
          split at h
          · simp only [Option.some.injEq] at h; omega
          · cases h

/-- An increment leaves an untracked count untracked: a persistent,
frozen or stuck one as it is, a sticky-drop one within the sticky-drop
and frozen bands. -/
theorem incRefN_untracked {rc : Int} (hr : RcRange rc) (h : (rcKind rc).logical = none) (n : Nat) :
    (rcKind (incRefN rc n)).logical = none := by
  have hs := incRefN_countStep hr n
  revert hs h
  generalize rcKind rc = k
  generalize rcKind (incRefN rc n) = k'
  intro h hs
  cases k <;> cases k' <;> simp_all [CountStep, RcKind.logical]

/-- An increment keeps an untracked raw count raw: a sticky-drop count
stays in the sticky-drop or the frozen band, a frozen one frozen. -/
theorem rawCount_incRefN_untracked {rc : Int} (hr : RcRange rc) (h : (rcKind rc).logical = none)
    (hraw : (rawCount rc).isSome) (n : Nat) : (rawCount (incRefN rc n)).isSome := by
  have c1 : Layout.rcStuckSt < Layout.rcSticky := by decide
  have c2 : Layout.rcSticky < Layout.rcStickyDrop := by decide
  have c3 : Layout.rcStickyDrop < 0 := by decide
  have band : ∀ r : Int, rcKind r = .mtStickyDrop ∨ rcKind r = .mtFrozen → (rawCount r).isSome :=
    fun r hk => by
      have hb : r < 0 ∧ Layout.rcStuckSt < r := by
        unfold rcKind at hk
        by_cases h0 : 0 < r
        · simp [h0] at hk
        · by_cases h1 : r = 0
          · simp [h1] at hk
          · by_cases h2 : Layout.rcStickyDrop < r
            · simp [h0, h1, h2] at hk
            · by_cases h3 : Layout.rcStuckSt < r
              · exact ⟨by omega, h3⟩
              · have h4 : ¬ Layout.rcSticky < r := by omega
                simp [h0, h1, h2, h4, h3] at hk
      unfold rawCount; simp [show ¬ 0 < r by omega, hb]
  have hk : rcKind rc = .mtStickyDrop ∨ rcKind rc = .mtFrozen := by
    have hl := logical_none_iff.mp h
    have hb : rc < 0 ∧ Layout.rcStuckSt < rc := by
      unfold rawCount at hraw
      by_cases h0 : 0 < rc
      · omega
      · by_cases h1 : rc < 0 ∧ Layout.rcStuckSt < rc
        · exact h1
        · simp [h0, h1] at hraw
    unfold rcKind
    by_cases h3 : Layout.rcSticky < rc
    · left; simp [show ¬ 0 < rc by omega, show rc ≠ 0 by omega, show ¬ Layout.rcStickyDrop < rc by omega, h3]
    · right; simp [show ¬ 0 < rc by omega, show rc ≠ 0 by omega, show ¬ Layout.rcStickyDrop < rc by omega,
        h3, hb.2]
  have hs := incRefN_countStep hr n
  refine band _ ?_
  revert hs hk
  generalize rcKind rc = k
  generalize rcKind (incRefN rc n) = k'
  intro hk hs
  rcases hk with rfl | rfl <;> cases k' <;> simp_all [CountStep]

theorem decN_range {rc r : Int} (hr : RcRange rc) {k : Nat} (h : decN rc k = some r) : RcRange r := by
  induction k generalizing r with
  | zero => simp only [decN, Option.some.injEq] at h; exact h ▸ hr
  | succ k ih =>
    simp only [decN] at h
    cases hk : decN rc k with
    | none => rw [hk] at h; cases h
    | some r₀ => rw [hk, Option.bind_some] at h; exact decRef_range (ih hk) h

/-! ## What a drop does to the objects -/

section Drop

variable {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}

/-- **A drop leaves every object at an untracked count as it is**: its
own count, if it is the root, and a survivor's, which its deletion's
drops leave unchanged; none is freed (`Deletion.order`: each freed
object's drops exhaust its count). -/
theorem DecRef.keep_untracked (hd : DecRef a V rd (.ok (V', rd'))) {c : Nat} {o : Obj}
    (hc : V.heap c = some o) (hu : (rcKind o.1.rc).logical = none) : V'.heap c = some o := by
  obtain ⟨oa, ha, hm⟩ := hd
  split at hm
  · next rc' hdec =>
    split at hm
    · obtain ⟨rfl, -⟩ := hm; exact hc
    · next hne =>
      obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ha] at h₀; cases h₀
      show V.heap.setRc a rc' c = some o
      simp only [LeanHeap.setRc]
      split
      · next e =>
        subst e; rw [ha] at hc; cases hc
        rw [decRef_untracked hu] at hdec; cases hdec; exact absurd rfl hne
      · exact hc
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    have hcF : c ∉ F := fun hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨o', ho', hn⟩ := hD.order i hi
      rw [hc] at ho'; cases ho'
      rw [decN_untracked hu] at hn; cases hn
    obtain ⟨rc', hrc, he⟩ := hD.survivors c o hc hcF
    rw [decN_untracked hu] at hrc; cases hrc
    exact he

/-- What a drop leaves was there before, with its body and extent, at a
count some drops lead to. -/
theorem DecRef.back (hd : DecRef a V rd (.ok (V', rd'))) {c : Nat} {o' : Obj}
    (hc : V'.heap c = some o') :
    ∃ o, V.heap c = some o ∧ o'.2 = o.2 ∧ o'.extent = o.extent ∧ ∃ k, decN o.1.rc k = some o'.1.rc := by
  obtain ⟨oa, ha, hm⟩ := hd
  split at hm
  · next rc' hdec =>
    split at hm
    · obtain ⟨rfl, -⟩ := hm; exact ⟨o', hc, rfl, rfl, 0, rfl⟩
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ha] at h₀; cases h₀
      obtain ⟨o, ho, hb, he, hne⟩ := setRc_some hc
      refine ⟨o, ho, hb, he, ?_⟩
      by_cases e : c = a
      · subst e
        rw [ha] at ho; cases ho
        simp only [LeanHeap.setRc, ite_true, ha, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨1, by simpa [decN] using hdec⟩
      · rw [hne e]; exact ⟨0, rfl⟩
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    have hcF : c ∉ F := fun hm => by
      have := hD.freed c hm; simp only at hc; rw [this] at hc; cases hc
    cases ho : V.heap c with
    | none => have := hD.absent c ho; simp only at hc; rw [this] at hc; cases hc
    | some o =>
      obtain ⟨rc', hrc, he⟩ := hD.survivors c o ho hcF
      simp only at hc; rw [he] at hc; cases hc
      exact ⟨o, rfl, rfl, Obj.extent_of_other _ rfl, _, hrc⟩

/-- A drop allocates nothing. -/
theorem DecRef.none (hd : DecRef a V rd (.ok (V', rd'))) {c : Nat} (hc : V.heap c = none) :
    V'.heap c = none := by
  cases h : V'.heap c with
  | none => rfl
  | some o' => obtain ⟨o, ho, -⟩ := hd.back h; rw [hc] at ho; cases ho

/-- A drop changes no pending block. -/
theorem DecRef.pending (hd : DecRef a V rd (.ok (V', rd'))) : V'.pending = V.pending := by
  obtain ⟨oa, ha, hm⟩ := hd
  split at hm
  · split at hm
    · obtain ⟨rfl, -⟩ := hm; rfl
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm; rfl
  · obtain ⟨F, H', hD, rfl, -⟩ := hm; rfl

/-- A count's change keeps every object's body. -/
theorem LeanHeap.setRc_keeps {H : LeanHeap} {a c : Nat} {r : Int} {o : Obj} (hc : H c = some o) :
    ∃ o', H.setRc a r c = some o' ∧ o'.2 = o.2 := by
  unfold LeanHeap.setRc
  split
  · next e => subst e; exact ⟨({ o.1 with rc := r }, o.2), by simp [hc], rfl⟩
  · exact ⟨o, hc, rfl⟩

/-- **A drop keeps every object it cannot exhaust**, with its body: the
root's count, or a survivor's, changes, and only what it exhausts is
freed. -/
theorem DecRef.keeps_body {V V' : AllocView} {rd rd' : ByteReader} {a c : Nat} {o : Obj}
    (hd : DecRef a V rd (.ok (V', rd'))) (hc : V.heap c = some o)
    (hnex : ¬ DropExhausts V.heap a c) : ∃ o', V'.heap c = some o' ∧ o'.2 = o.2 := by
  obtain ⟨oa, ha, hm⟩ := hd
  split at hm
  · split at hm
    · obtain ⟨rfl, -⟩ := hm; exact ⟨o, hc, rfl⟩
    · obtain ⟨o₀, -, rfl, -, -⟩ := hm; exact LeanHeap.setRc_keeps hc
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    have hcF : c ∉ F := fun hm => hnex (hD.dropExhausts hm)
    obtain ⟨rc', -, he⟩ := hD.survivors c o hc hcF
    exact ⟨_, he, rfl⟩

end Drop

/-! ## Skips at untracked counts -/

/-- The skips a call's own steps record, as the invariant of a run
carries them: each a `skippedInc` or a `skippedDrop`, naming an object
whose count is untracked but raw (`rawCount`): in the sticky-drop or
the frozen band, the only counts the object can have after a step on
which `incSkipped` or `DropSkips` records a skip (a persistent or stuck
count has no raw count, and records none). Before the step the count
may be tracked: a huge `lean_inc_ref_n` that freezes the count partway
skips the rest. A sequential call keeps such an object in those bands
(`incRefN_untracked`, `rawCount_incRefN_untracked`,
`DecRef.keep_untracked`): a write or a free needs a count of 1, and a
publication a fresh address. -/
def UntrackedSkips (H : LeanHeap) (K : List InFlight) : Prop :=
  ∀ x ∈ K, (∃ c, x = .skippedInc c ∨ x = .skippedDrop c) ∧ ∃ o, H x.target = some o ∧
    (rcKind o.1.rc).logical = none ∧ (rawCount o.1.rc).isSome

/-- A skip discounts no edge. -/
theorem UntrackedSkips.src {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    {x : InFlight} (hx : x ∈ K) : x.src = none := by
  obtain ⟨⟨c, rfl | rfl⟩, -⟩ := h x hx <;> rfl

theorem UntrackedSkips.nil (H : LeanHeap) : UntrackedSkips H [] := fun _ h => by cases h

theorem UntrackedSkips.append {H : LeanHeap} {K K' : List InFlight} (h : UntrackedSkips H K)
    (h' : UntrackedSkips H K') : UntrackedSkips H (K ++ K') := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- The skips carry over to a heap that keeps every object at an
untracked raw count at one. -/
theorem UntrackedSkips.mono {H H' : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    (hk : ∀ c o, H c = some o → (rcKind o.1.rc).logical = none → (rawCount o.1.rc).isSome →
      ∃ o', H' c = some o' ∧ (rcKind o'.1.rc).logical = none ∧ (rawCount o'.1.rc).isSome) :
    UntrackedSkips H' K := fun x hx => by
  obtain ⟨hs, o, ho, hu, hr⟩ := h x hx
  exact ⟨hs, hk _ o ho hu hr⟩

/-- In particular to one that keeps every object at an untracked count
as it is. -/
theorem UntrackedSkips.keep {H H' : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    (hk : ∀ c o, H c = some o → (rcKind o.1.rc).logical = none → H' c = some o) :
    UntrackedSkips H' K :=
  h.mono fun c o hc hu hr => ⟨o, hk c o hc hu, hu, hr⟩

/-- No drop can exhaust an untracked count. -/
theorem UntrackedSkips.not_exhausts {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    {x : InFlight} (hx : x ∈ K) (a : Nat) : ¬ DropExhausts H a x.target := fun hE => by
  obtain ⟨-, o, ho, hu, -⟩ := h x hx
  cases hE with
  | mk R hc hl _ _ _ => rw [ho] at hc; cases hc; rw [hu] at hl; cases hl

/-- **A skip a call recorded at a sticky or frozen count never names an
object a later drop frees**: each names an object at an untracked count
(`UntrackedSkips`, which the call's steps keep: `CallGlobal.skips`), and
a deletion frees only objects its drops exhaust (`Deletion.order`). -/
theorem UntrackedSkips.not_freed {H H' : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    {a : Nat} {F : List Nat} (hD : Deletion H a F H') {x : InFlight} (hx : x ∈ K) :
    x.target ∉ F := fun hm => by
  obtain ⟨-, o, ho, hu, -⟩ := h x hx
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨o', ho', hn⟩ := hD.order i hi
  rw [e, ho] at ho'; cases ho'
  rw [e, decN_untracked hu] at hn; cases hn

/-- The skips add nothing to a drop's ledger condition. -/
theorem UntrackedSkips.dropLedgerOK {H : LeanHeap} {K L : List InFlight} (h : UntrackedSkips H K)
    {a : Nat} (hL : DropLedgerOK L H a) : DropLedgerOK (L ++ K) H a := fun x hx c hc => by
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx c hc
  · refine ⟨fun e => absurd (e ▸ hc) (h.not_exhausts hx a), ?_⟩
    rw [h.src hx]; simp

/-- Nor to `StaleOnly` of an object at a tracked count. -/
theorem UntrackedSkips.staleOnly {H : LeanHeap} {K L : List InFlight} (h : UntrackedSkips H K)
    {c : Nat} {o : Obj} (hc : H c = some o) (ht : (rcKind o.1.rc).logical.isSome)
    (hL : StaleOnly L c) : StaleOnly (L ++ K) c := fun x hx hxc => by
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx hxc
  · obtain ⟨-, o', ho', hu, -⟩ := h x hx
    rw [hxc, hc] at ho'; cases ho'; rw [hu] at ht; cases ht

/-- The skips of a drop, as `DropSkips` gives them, are at untracked
counts after it: the live decrement's, at a count it left as it was,
and the deletion's, at survivors whose counts it leaves as they were. -/
theorem DecRef.skips_untracked {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}
    (hd : DecRef a V rd (.ok (V', rd'))) {K₂ : List InFlight}
    (hs : DropSkips V.heap V'.heap a K₂) : UntrackedSkips V'.heap K₂ := by
  intro x hx
  rcases hs with ⟨o, o', ho, ho', rfl⟩ | ⟨F, hD, hk, hcount⟩
  · split at hx
    · next hy =>
      simp only [List.mem_singleton] at hx; subst hx
      refine ⟨⟨a, .inr rfl⟩, o', ho', ?_, by rw [hy.2]; exact hy.1⟩
      rw [hy.2]
      obtain ⟨oa, ha, hm⟩ := hd
      rw [ho] at ha; cases ha
      split at hm
      · next rc' hdec =>
        split at hm
        · next he => rw [he] at hdec; exact untracked_of_decRef_self hdec
        · next hne =>
          obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
          rw [ho] at h₀; cases h₀
          simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
          subst ho'
          exact absurd hy.2 hne
      · obtain ⟨F, H', hD, rfl, -⟩ := hm
        simp only at ho'; rw [hD.freed a (List.mem_of_head? hD.head)] at ho'; cases ho'
    · cases hx
  · obtain ⟨c, rfl⟩ := hk x hx
    have hpos : 0 < K₂.count (.skippedDrop c) := List.count_pos_iff.mpr hx
    rw [hcount c] at hpos
    unfold deletionSkipped at hpos
    cases hc : V.heap c with
    | none => simp [hc] at hpos
    | some oc =>
      simp only [hc, Option.map_some, Option.getD_some] at hpos
      split at hpos
      · next hy =>
        obtain ⟨hcF, hr, hu⟩ := hy
        obtain ⟨rc', hrc, he⟩ := hD.survivors c oc hc hcF
        rw [decN_untracked hu] at hrc; cases hrc
        exact ⟨⟨c, .inr rfl⟩, oc, he, hu, hr⟩
      · omega

/-! ## Reach after a drop -/

/-- What a heap whose objects come from `H`, with their bodies, reaches
from fewer roots, `H` reaches. -/
theorem Reachable.back {H H' : LeanHeap} {R R' : Nat → Prop} (hR : ∀ c, R' c → R c)
    (hb : ∀ c o', H' c = some o' → ∃ o, H c = some o ∧ o'.2 = o.2) {c : Nat}
    (h : Reachable H' R' c) : Reachable H R c := by
  induction h with
  | root h => exact .root (hR _ h)
  | edge _ ho hm ih =>
    obtain ⟨o, ho', hb'⟩ := hb _ _ ho
    exact .edge ih ho' (hb' ▸ hm)

/-! ## The RC steps, with the skips the run has recorded -/

/-- An increment keeps every object at an untracked count at one. -/
theorem setRc_incRefN_keep {H : LeanHeap} {a n : Nat} {oa : Obj} (ha : H a = some oa)
    (hra : RcRange oa.1.rc) : ∀ c o, H c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H.setRc a (LeanObjectModel.incRefN oa.1.rc n) c = some o' ∧
        (rcKind o'.1.rc).logical = none := fun c oc hc hu => by
  by_cases e : c = a
  · subst e; rw [ha] at hc; cases hc
    exact ⟨({ oa.1 with rc := LeanObjectModel.incRefN oa.1.rc n }, oa.2),
      by simp [LeanHeap.setRc, ha], incRefN_untracked hra hu n⟩
  · refine ⟨oc, ?_, hu⟩
    simp only [LeanHeap.setRc, e, ite_false]; exact hc

section Steps

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L K : List InFlight}
  {D : List Nat}

/-- **`lean_inc_ref_n` over the invariant, after earlier skips**
(`GlobalInv.incRefN`): the ledger `L ++ K`, `K` the skips recorded so far
at untracked counts, gains the increment's skips (`incSkipped`), at an
untracked count too (`incRefN_le_stickyDrop`), and `K`'s objects stay at
untracked counts (`incRefN_untracked`). -/
theorem GlobalInv.incRefN_skips (h : GlobalInv V held (L ++ K) D) (hK : UntrackedSkips V.heap K)
    {a n : Nat} (haD : a ∉ D) (hr : ∀ o, V.heap a = some o → RcRange o.1.rc)
    (hi : IncRefN a n V rd (.ok (V', rd'))) :
    ∃ o, V.heap a = some o ∧ V'.heap = V.heap.setRc a (LeanObjectModel.incRefN o.1.rc n) ∧
      UntrackedSkips V'.heap (K ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a)) ∧
      GlobalInv V' (fun c => held c + if c = a then n else 0)
        (L ++ (K ++ List.replicate (incSkipped o.1.rc n) (.skippedInc a))) D := by
  obtain ⟨o, ho, hG⟩ := h.incRefN haD hr hi
  obtain ⟨o', ho', rfl, -, -⟩ := hi
  rw [ho] at ho'; cases ho'
  refine ⟨o, ho, rfl, ?_, by rwa [List.append_assoc] at hG⟩
  have hra := hr o ho
  have hnew : (V.heap.setRc a (LeanObjectModel.incRefN o.1.rc n)) a =
      some ({ o.1 with rc := LeanObjectModel.incRefN o.1.rc n }, o.2) := by
    simp [LeanHeap.setRc, ho]
  refine (hK.mono fun c oc hc hu hraw => ?_).append fun x hx => ?_
  · obtain ⟨o', ho', hu'⟩ := setRc_incRefN_keep (n := n) ho hra c oc hc hu
    refine ⟨o', ho', hu', ?_⟩
    by_cases e : c = a
    · subst e; rw [ho] at hc; cases hc
      rw [hnew] at ho'; cases ho'
      exact rawCount_incRefN_untracked hra hu hraw n
    · simp only [LeanHeap.setRc, e, ite_false] at ho'; rw [hc] at ho'; cases ho'; exact hraw
  · obtain ⟨hpos, rfl⟩ := List.mem_replicate.mp hx
    refine ⟨⟨a, .inl rfl⟩, _, hnew, logical_none_iff.mpr (.inr (incRefN_le_stickyDrop hra (by omega))), ?_⟩
    show (rawCount (LeanObjectModel.incRefN o.1.rc n)).isSome
    unfold incSkipped at hpos
    split at hpos
    · next h2 => simp [h2]
    · omega

/-- **`lean_dec_ref` over the invariant, after earlier skips**
(`GlobalInv.decRef_skips`): the drop's ledger condition is asked of the
ledger `L` alone, the skips `K` recorded so far adding nothing to it
(`UntrackedSkips.dropLedgerOK`); the ledger gains the drop's skips
(`DropSkips`), at untracked counts, and `K`'s objects keep theirs
(`DecRef.keep_untracked`). -/
theorem GlobalInv.decRef_untracked (h : GlobalInv V held (L ++ K) D) (hK : UntrackedSkips V.heap K)
    {a : Nat} (ha : 1 ≤ held a) (hL : DropLedgerOK L V.heap a) (hd : DecRef a V rd (.ok (V', rd'))) :
    ∃ K₂, DropSkips V.heap V'.heap a K₂ ∧ UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ (K ++ K₂)) D := by
  obtain ⟨K₂, hs, -, hG⟩ := h.decRef_skips ha (fun _ _ hD => (hK.dropLedgerOK hL).deletion hD) hd
  refine ⟨K₂, hs, ?_, by rwa [List.append_assoc] at hG⟩
  exact (hK.keep fun c o hc hu => hd.keep_untracked hc hu).append (hd.skips_untracked hs)

/-- A drop's ledger condition from one on everything the dropped
reference reaches at a tracked count (`DropLedgerOK.of_reachable`). -/
theorem dropLedgerOK_of_roots {H : LeanHeap} {R : Nat → Prop} {a : Nat} (hR : R a)
    (hL : ∀ x ∈ L, ∀ c o, Reachable H R c → H c = some o → (rcKind o.1.rc).logical.isSome →
      (x.target = c → x.src.isSome) ∧ x.src ≠ some c) :
    DropLedgerOK L H a :=
  DropLedgerOK.of_reachable fun x hx c o hc ho ht =>
    hL x hx c o (Reachable.back (fun _ e => e ▸ hR) (fun _ o' h => ⟨o', h, rfl⟩) hc) ho ht

theorem argRefs_cons (w : Nat) (ws : List Nat) (q : Nat) :
    argRefs (w :: ws) q = argRefs ws q + if q = w ∧ ¬ IsScalar q then 1 else 0 := by
  simp only [argRefs, List.count_cons, beq_iff_eq]
  by_cases hs : IsScalar q
  · simp [hs]
  · by_cases e : q = w
    · subst e; simp [hs]
    · simp [hs, e, Ne.symm e]

/-- The skips a `DecEach` run records, drop by drop: each drop's
(`DropSkips`) on the views it runs between, in order; none for a tagged
scalar. -/
inductive DecEachSkips : List Nat → AllocView → ByteReader → AllocView → ByteReader →
    List InFlight → Prop
  | nil (V : AllocView) (rd : ByteReader) : DecEachSkips [] V rd V rd []
  | scalar {w : Nat} {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {K : List InFlight} :
      IsScalar w → DecEachSkips ws V rd V' rd' K → DecEachSkips (w :: ws) V rd V' rd' K
  | drop {w : Nat} {ws : List Nat} {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader}
      {K₁ K₂ : List InFlight} :
      ¬ IsScalar w → DecRef w V rd (.ok (V₁, rd₁)) → DropSkips V.heap V₁.heap w K₁ →
      DecEachSkips ws V₁ rd₁ V' rd' K₂ → DecEachSkips (w :: ws) V rd V' rd' (K₁ ++ K₂)

/-- The skips correct no count of an object at a tracked count. -/
theorem UntrackedSkips.ledgerAt_tracked {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    {c : Nat} {o : Obj} (hc : H c = some o) (ht : (rcKind o.1.rc).logical.isSome) :
    ledgerAt K c = 0 := by
  induction K with
  | nil => rfl
  | cons x K ih =>
    obtain ⟨-, o', ho', hu, -⟩ := h x List.mem_cons_self
    have e : x.target ≠ c := fun e => by rw [e, hc] at ho'; cases ho'; rw [hu] at ht; cases ht
    rw [ledgerAt_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp [e]

/-- **What a drop can exhaust, the threads and the ledger hold at most
the dropped reference of**: the object's count is at most its
references from the objects the drop exhausts (some of its heap edges),
plus one for the root, and the invariant counts all its heap edges, the
threads' references and its entries. -/
theorem GlobalCount.exhausts_le {H : LeanHeap} {held : Nat → Nat} (h : GlobalCount H held L D)
    {a c : Nat} (hE : DropExhausts H a c) (hcD : c ∉ D) :
    (held c : Int) + ledgerAt L c ≤ if c = a then 1 else 0 := by
  obtain ⟨S, hS, hcount, -⟩ := h
  cases hE with
  | @mk _ o n R ho hn hR hRex hle =>
    have heq := hcount c o n ho hcD (rawCount_of_logical hn)
    have hsub := edgesFrom_le_of_sub (H := H) hR hS.1 (fun b hb => hS.2 b (by
      cases hRex b hb with
      | mk _ hb' _ _ _ _ => rw [hb']; rfl)) c
    by_cases e : c = a
    · subst e; simp only [ite_true] at hle ⊢; omega
    · simp only [e, ite_false, Nat.add_zero] at hle ⊢; omega

/-- **`DecEach` as one step** (`lean_dec` of each word, `lean_apply`'s
drops of its erased arguments): the threads lose the references the
words carry (`argRefs`), and the ledger gains exactly the drops' skips
(`DecEachSkips`), each a `skippedDrop` at an untracked count. Each
drop asks its own ledger condition (`DropLedgerOK`), on the heap it
runs on: the one the drops of the words before it leave. -/
theorem DecEach.globalInv {ws : List Nat} :
    ∀ {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {K : List InFlight},
    GlobalInv V held (L ++ K) D → UntrackedSkips V.heap K → (∀ c, argRefs ws c ≤ held c) →
    (∀ ws₁ w ws₂ V₁ rd₁, ws = ws₁ ++ w :: ws₂ → ¬ IsScalar w → DecEach ws₁ V rd V₁ rd₁ →
      DropLedgerOK L V₁.heap w) →
    DecEach ws V rd V' rd' →
    ∃ K₂, DecEachSkips ws V rd V' rd' K₂ ∧ (∀ x ∈ K₂, ∃ c, x = .skippedDrop c) ∧
      UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun c => held c - argRefs ws c) (L ++ (K ++ K₂)) D := by
  induction ws with
  | nil =>
    intro V V' rd rd' held K h hK _ _ hd
    obtain ⟨rfl, rfl⟩ := hd
    refine ⟨[], .nil _ _, (fun _ h => by cases h), by simpa using hK, ?_⟩
    have e : (fun c => held c - argRefs [] c) = held := funext fun c => by simp [argRefs]
    rw [e]; simpa using h
  | cons w ws ih =>
    intro V V' rd rd' held K h hK hc hok hd
    simp only [DecEach] at hd
    split at hd
    · next hw =>
      have e : ∀ c, argRefs (w :: ws) c = argRefs ws c := fun c => by
        rw [argRefs_cons]
        by_cases e : c = w
        · subst e; simp [hw]
        · simp [e]
      obtain ⟨K₂, hds, hk, hK₂, hG⟩ := ih h hK (fun c => e c ▸ hc c)
        (fun ws₁ w' ws₂ V₁ rd₁ hs hw' hd₁ => hok (w :: ws₁) w' ws₂ V₁ rd₁ (by rw [hs]; rfl) hw'
          (by simp only [DecEach, hw, ite_true]; exact hd₁)) hd
      refine ⟨K₂, .scalar hw hds, hk, hK₂, ?_⟩
      have e' : (fun c => held c - argRefs (w :: ws) c) = fun c => held c - argRefs ws c :=
        funext fun c => by rw [e c]
      rw [e']; exact hG
    · next hw =>
      obtain ⟨V₁, rd₁, hdr, hrest⟩ := hd
      have hw1 : 1 ≤ held w := by
        have := hc w; rw [argRefs_cons] at this; simp [hw] at this; omega
      obtain ⟨K₁, hs, hK₁, hG₁⟩ := h.decRef_untracked hK hw1
        (hok [] w ws V rd rfl hw (by simp [DecEach])) hdr
      obtain ⟨K₂, hds, hk, hK₂, hG⟩ := ih (held := fun c => held c - single w c) (K := K ++ K₁) hG₁ hK₁
        (fun c => by
          have := hc c; rw [argRefs_cons] at this
          by_cases e : c = w
          · subst e; simp only [hw, not_false_eq_true, and_self, ite_true] at this
            simp only [single_self]; omega
          · simp only [e, false_and, ite_false, Nat.add_zero] at this
            rw [single_ne e]; omega)
        (fun ws₁ w' ws₂ V₂ rd₂ hs' hw' hd₂ => hok (w :: ws₁) w' ws₂ V₂ rd₂ (by rw [hs']; rfl) hw'
          (by simp only [DecEach, hw, ite_false]; exact ⟨V₁, rd₁, hdr, hd₂⟩))
        hrest
      refine ⟨K₁ ++ K₂, .drop hw hdr hs hds, fun x hx => ?_, by rwa [List.append_assoc] at hK₂, ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · rcases hs with ⟨o, o', -, -, rfl⟩ | ⟨F, -, hk', -⟩
          · split at hx
            · simp only [List.mem_singleton] at hx; exact ⟨w, hx⟩
            · cases hx
          · exact hk' x hx
        · exact hk x hx
      · have e : (fun c => held c - single w c - argRefs ws c) = fun c => held c - argRefs (w :: ws) c :=
          funext fun c => by
            rw [argRefs_cons]
            by_cases e : c = w
            · subst e; simp only [single_self, hw, not_false_eq_true, and_self, ite_true]; omega
            · simp only [single_ne e, e, false_and, ite_false, Nat.add_zero, Nat.sub_zero]
        rw [← e]; simp only [List.append_assoc] at hG ⊢; exact hG

/-- **A count's own balance on the call's ledger**, the base `B`
being the references outside the call it counts on (`B ≤ ext`, the
threads' references beside the call's tokens): `B a` with the ledger's
net correction to `a`'s count (`ledgerAt`), its `stale` entries and
attributed pending increments (`edgeInc`) added back, as an edge covers
each of them, not the count's other references. So it is `B a` plus the
pending drops, skipped drops, ghosts and positive resets of `a`, less
its pending and skipped acquisitions and negative resets. -/
def keptBalance (B : Nat → Nat) (L : List InFlight) (a : Nat) : Int :=
  (B a : Int) + ledgerAt L a + staleTo L a + edgeIncTo L a

/-- **What the references outside a call keep above any drop of its**, on
the ledger `L` the call starts with, the deletion list `D` and the
heap `H`, for the base `B` (`keptBalance`):
- a funded root: an object off `D` whose balance is at least one;
- an object at an untracked count (persistent, or at most
  `LEAN_RC_STICKY_DROP`), which no drop exhausts;
- an object off `D` with an owning edge from a kept object (more slots
  to it than that source's `stale` entries and attributed pending
  increments to it discount), whose balance is not negative.

No drop of a reference the call holds exhausts a kept object
(`Kept.not_exhausts`): the drop's root counts once against the call's
tokens, a funded root's margin is its balance, and an edge's is its
source's slot, which the drop cannot free. It is rooted in the balance,
not in a bound `P ≤ ext` alone: a pending or skipped acquisition, or a
negative reset, uses up a reference outside the call (a `P`-only root
with one pending increment can be exhausted), and a pending drop's or
skipped drop's credit alone keeps an object referenced (the pending
drop in `tests/LeanObjectModelTests/CallGlobal.lean`: no reference
outside the call, a token and a `decPending`, count 2), which a bound
on `ext` would not admit.

`Kept` is a drop margin, not a liveness witness: a root or an edge's
target need not be allocated, and an object at an untracked count may
be on `D`; what it guarantees is that no drop exhausts the object, under
`Kept.not_exhausts`'s hypotheses (the global count, the skips untracked,
the attributed increments backed, the base within the threads' other
references, and no `stale` or `edgeInc` entry from what a drop can
exhaust). -/
inductive Kept (B : Nat → Nat) (L : List InFlight) (D : List Nat) (H : LeanHeap) : Nat → Prop
  | root {a : Nat} : a ∉ D → 1 ≤ keptBalance B L a → Kept B L D H a
  | untracked {a : Nat} {o : Obj} : H a = some o → (rcKind o.1.rc).logical = none → Kept B L D H a
  | edge {y a : Nat} {oy : Obj} : Kept B L D H y → H y = some oy →
      L.count (.stale y a) + L.count (.edgeInc y a) < oy.2.refs.count a → a ∉ D →
      0 ≤ keptBalance B L a → Kept B L D H a

/-- The skips are about objects at untracked counts only. -/
theorem UntrackedSkips.count_tracked {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    {c : Nat} {o : Obj} (hc : H c = some o) (ht : (rcKind o.1.rc).logical.isSome) {x : InFlight}
    (hx : x.target = c) : K.count x = 0 :=
  List.count_eq_zero.mpr fun hm => by
    obtain ⟨-, o', ho', hu, -⟩ := h x hm
    rw [hx, hc] at ho'; cases ho'; rw [hu] at ht; cases ht

/-- The skips are no `stale` entry nor attributed pending increment. -/
theorem UntrackedSkips.count_edge {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    (y b : Nat) : K.count (.stale y b) = 0 ∧ K.count (.edgeInc y b) = 0 :=
  ⟨List.count_eq_zero.mpr fun hm => (by obtain ⟨⟨c, e | e⟩, -⟩ := h _ hm <;> cases e),
   List.count_eq_zero.mpr fun hm => (by obtain ⟨⟨c, e | e⟩, -⟩ := h _ hm <;> cases e)⟩

theorem UntrackedSkips.edgeIncTo {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    (c : Nat) : edgeIncTo K c = 0 := by
  induction K with
  | nil => rfl
  | cons x K ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold LeanObjectModel.edgeIncTo at ih ⊢
    obtain ⟨⟨b, rfl | rfl⟩, -⟩ := h x List.mem_cons_self <;> simpa using ih

theorem UntrackedSkips.staleTo {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    (c : Nat) : staleTo K c = 0 := by
  unfold LeanObjectModel.staleTo
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx; simp [h.src hx]

/-- **No drop exhausts a kept object** (`Kept`): in the global count over
the ledger and the call's skips, with each attributed pending increment
within its source's slots and no entry discounting an edge of an object
the drop of `a` can exhaust, and the base `B` among the references
outside the drop's (the drop's own counted once more at `a`). By
induction on the witness: a funded root's balance, or an edge from an
object the drop cannot exhaust, is the margin `GlobalCount.not_exhausts`
asks; a count at an untracked count is exhausted by no drop. -/
theorem Kept.not_exhausts {B held : Nat → Nat} {K : List InFlight} {H : LeanHeap}
    (h : GlobalCount H held (L ++ K) D) (hK : UntrackedSkips H K)
    (hpend : ∀ r b, 0 < L.count (.edgeInc r b) → ∃ o, H r = some o ∧
      L.count (.stale r b) + L.count (.edgeInc r b) ≤ o.2.refs.count b)
    {a : Nat} (hB : ∀ q, B q + (if q = a then 1 else 0) ≤ held q)
    (hno : ∀ y, DropExhausts H a y → ∀ b, L.count (.stale y b) = 0 ∧ L.count (.edgeInc y b) = 0)
    {c : Nat} (hk : Kept B L D H c) : ¬ DropExhausts H a c := by
  have hKe := hK.count_edge
  have main : ∀ {c : Nat}, c ∉ D → ∀ k : Nat, k ≤ 1 → (k = 1 → ∃ y oy, ¬ DropExhausts H a y ∧
      H y = some oy ∧ L.count (.stale y c) + L.count (.edgeInc y c) < oy.2.refs.count c) →
      1 ≤ keptBalance B L c + k → ¬ DropExhausts H a c := by
    intro c hcD k hk1 hlend hbal hE
    obtain ⟨o, ho⟩ : ∃ o, H c = some o := by
      cases hE with
      | mk _ ho _ _ _ _ => exact ⟨_, ho⟩
    have ht := hE.tracked ho
    have e1 : ledgerAt (L ++ K) c = ledgerAt L c := by
      rw [ledgerAt_append, hK.ledgerAt_tracked ho ht, Int.add_zero]
    have e2 : staleTo (L ++ K) c = staleTo L c := by
      have := hK.staleTo c
      unfold LeanObjectModel.staleTo at this ⊢
      rw [List.filter_append, List.length_append, this, Nat.add_zero]
    have e3 : edgeIncTo (L ++ K) c = edgeIncTo L c := by
      rw [edgeIncTo_append, hK.edgeIncTo c, Nat.add_zero]
    refine h.not_exhausts (fun r b hp => ?_) hcD (fun y hy => ?_) hk1 (fun e => ?_) ?_ hE
    · rw [List.count_append, (hKe r b).2, Nat.add_zero] at hp
      obtain ⟨o, ho, hle⟩ := hpend r b hp
      refine ⟨o, ho, ?_⟩
      rw [List.count_append, List.count_append, (hKe r b).1, (hKe r b).2]; omega
    · rw [List.count_append, List.count_append, (hKe y c).1, (hKe y c).2]
      exact ⟨by simpa using (hno y hy c).1, by simpa using (hno y hy c).2⟩
    · obtain ⟨y, oy, hy, hoy, hlt⟩ := hlend e
      refine ⟨y, oy, hy, hoy, ?_⟩
      rw [List.count_append, List.count_append, (hKe y c).1, (hKe y c).2]; omega
    · have hl := ledgerAt_eq_counts (L ++ K) c
      unfold acquiring at hl
      have hb := hB c
      unfold keptBalance at hbal
      rw [e1, e2, e3] at hl
      by_cases e : c = a
      · subst e; simp only [ite_true] at hb ⊢; omega
      · simp only [e, ite_false] at hb ⊢; omega
  induction hk with
  | root hcD hb => exact main hcD 0 (by omega) (fun e => absurd e (by omega)) (by omega)
  | untracked ho hu => exact fun hE => by have := hE.tracked ho; rw [hu] at this; cases this
  | @edge y _ oy _ hoy hlt hcD hb ih =>
    exact main hcD 1 (Nat.le_refl _) (fun _ => ⟨y, oy, ih, hoy, hlt⟩) (by omega)

/-- **A kept object carries over** to a heap that keeps each kept
object, with at least its slots to each object, and every object at an
untracked count at one. -/
theorem Kept.transport_refs {B : Nat → Nat} {H H' : LeanHeap}
    (hk : ∀ c o, Kept B L D H c → H c = some o →
      ∃ o', H' c = some o' ∧ ∀ a, o.2.refs.count a ≤ o'.2.refs.count a)
    (hu : ∀ c o, H c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H' c = some o' ∧ (rcKind o'.1.rc).logical = none)
    {c : Nat} (h : Kept B L D H c) : Kept B L D H' c := by
  induction h with
  | root hcD hb => exact .root hcD hb
  | untracked ho hl =>
    obtain ⟨o', ho', hl'⟩ := hu _ _ ho hl
    exact .untracked ho' hl'
  | @edge y a oy hy hoy hlt hcD hb ih =>
    obtain ⟨oy', hoy', hle⟩ := hk y oy hy hoy
    exact .edge ih hoy' (Nat.lt_of_lt_of_le hlt (hle a)) hcD hb

/-- **Nothing is kept without a base**: with no balance above zero and
every object at a tracked count, no object is kept. -/
theorem Kept.false_of_no_base {B : Nat → Nat} {H : LeanHeap}
    (hb : ∀ a, keptBalance B L a ≤ 0)
    (ht : ∀ a o, H a = some o → (rcKind o.1.rc).logical.isSome) {c : Nat}
    (h : Kept B L D H c) : False := by
  induction h with
  | @root a _ h1 => have := hb a; omega
  | untracked ho hl => have := ht _ _ ho; rw [hl] at this; cases this
  | edge _ _ _ _ _ ih => exact ih

/-- A larger base keeps what a smaller one does. -/
theorem Kept.mono_base {B B' : Nat → Nat} {H : LeanHeap} (hB : ∀ q, B q ≤ B' q) {c : Nat}
    (h : Kept B L D H c) : Kept B' L D H c := by
  have hb : ∀ a, keptBalance B L a ≤ keptBalance B' L a := fun a => by
    unfold keptBalance; have := hB a; omega
  induction h with
  | root hcD h1 => exact .root hcD (Int.le_trans h1 (hb _))
  | untracked ho hl => exact .untracked ho hl
  | edge _ hoy hlt hcD h0 ih => exact .edge ih hoy hlt hcD (Int.le_trans h0 (hb _))

/-- **A kept object carries over** to a heap that keeps each kept
object with its body and every object at an untracked count at one. -/
theorem Kept.transport {B : Nat → Nat} {H H' : LeanHeap}
    (hk : ∀ c o, Kept B L D H c → H c = some o → ∃ o', H' c = some o' ∧ o'.2 = o.2)
    (hu : ∀ c o, H c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H' c = some o' ∧ (rcKind o'.1.rc).logical = none)
    {c : Nat} (h : Kept B L D H c) : Kept B L D H' c := by
  induction h with
  | root hcD hb => exact .root hcD hb
  | untracked ho hl =>
    obtain ⟨o', ho', hl'⟩ := hu _ _ ho hl
    exact .untracked ho' hl'
  | @edge y _ oy hy hoy hlt hcD hb ih =>
    obtain ⟨oy', hoy', hb'⟩ := hk y oy hy hoy
    exact .edge ih hoy' (by rw [hb']; exact hlt) hcD hb

/-- **`DecEach` from one premise before the first drop**, for a caller
that does not follow the drops: no entry discounts an edge of an object
the words reach (neither a `stale` entry nor an attributed pending
increment is from one), each source's attributed pending increments are
within its slots, and every entry about an object the words reach at a
tracked count is a `stale` edge or about a kept object (`Kept`, for a
base `B` among the references the drops leave), which no drop can
exhaust (`Kept.not_exhausts`). A drop allocates nothing and keeps the
bodies of what survives, so what a later word reaches the words reached
before; it keeps each kept object and each source of an attributed
pending increment, with its body, so each is kept after it too; and an
object at a tracked count after a drop was at one before it: the premise
gives each drop's condition (`DecEach.globalInv`). -/
theorem DecEach.globalInv_reads {B : Nat → Nat} {ws : List Nat} :
    ∀ {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {K : List InFlight},
    GlobalInv V held (L ++ K) D → UntrackedSkips V.heap K → (∀ c, B c + argRefs ws c ≤ held c) →
    (∀ r b, 0 < L.count (.edgeInc r b) → ∃ o, V.heap r = some o ∧
      L.count (.stale r b) + L.count (.edgeInc r b) ≤ o.2.refs.count b) →
    (∀ x ∈ L, ∀ c o, Reachable V.heap (fun q => q ∈ ws ∧ ¬ IsScalar q) c → V.heap c = some o →
      (rcKind o.1.rc).logical.isSome → x.src ≠ some c ∧ (∀ b, x ≠ .edgeInc c b) ∧
        (x.target = c → x.src.isSome ∨ Kept B L D V.heap c)) →
    DecEach ws V rd V' rd' →
    ∃ K₂, DecEachSkips ws V rd V' rd' K₂ ∧ (∀ x ∈ K₂, ∃ c, x = .skippedDrop c) ∧
      UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun c => held c - argRefs ws c) (L ++ (K ++ K₂)) D ∧
      ∀ c o, (Kept B L D V.heap c ∨ ∃ b, 0 < L.count (.edgeInc c b)) → V.heap c = some o →
        ∃ o', V'.heap c = some o' ∧ o'.2 = o.2 := by
  induction ws with
  | nil =>
    intro V V' rd rd' held K h hK _ _ _ hd
    obtain ⟨rfl, rfl⟩ := hd
    refine ⟨[], .nil _ _, (fun _ h => by cases h), by simpa using hK, ?_,
      fun c o _ ho => ⟨o, ho, rfl⟩⟩
    have e : (fun c => held c - argRefs [] c) = held := funext fun c => by simp [argRefs]
    rw [e]; simpa using h
  | cons w ws ih =>
    intro V V' rd rd' held K h hK hc hpend hL hd
    simp only [DecEach] at hd
    split at hd
    · next hw =>
      have e : ∀ c, argRefs (w :: ws) c = argRefs ws c := fun c => by
        rw [argRefs_cons]
        by_cases e : c = w
        · subst e; simp [hw]
        · simp [e]
      obtain ⟨K₂, hds, hk, hK₂, hG, hkeep⟩ := ih h hK (fun c => e c ▸ hc c) hpend
        (fun x hx c o hr => hL x hx c o
          (Reachable.back (fun q hq => ⟨List.mem_cons_of_mem _ hq.1, hq.2⟩)
            (fun _ o' h => ⟨o', h, rfl⟩) hr)) hd
      refine ⟨K₂, .scalar hw hds, hk, hK₂, ?_, hkeep⟩
      have e' : (fun c => held c - argRefs (w :: ws) c) = fun c => held c - argRefs ws c :=
        funext fun c => by rw [e c]
      rw [e']; exact hG
    · next hw =>
      obtain ⟨V₁, rd₁, hdr, hrest⟩ := hd
      have hw1 : 1 ≤ held w := by
        have := hc w; rw [argRefs_cons] at this; simp [hw] at this; omega
      have hreach : ∀ {c}, DropExhausts V.heap w c →
          Reachable V.heap (fun q => q ∈ w :: ws ∧ ¬ IsScalar q) c := fun hE =>
        Reachable.mono_roots (fun q e => by subst e; exact ⟨List.mem_cons_self, hw⟩) hE.reachable
      have hnex : ∀ {c}, Kept B L D V.heap c → ¬ DropExhausts V.heap w c := fun hk =>
        Kept.not_exhausts h.1 hK hpend (fun q => by
            have := hc q; rw [argRefs_cons] at this
            split
            · next e => subst e; simp only [hw, not_false_eq_true, and_self, ite_true] at this; omega
            · omega)
          (fun y hy b => by
            obtain ⟨o, ho⟩ : ∃ o, V.heap y = some o := by
              cases hy with
              | mk _ ho _ _ _ _ => exact ⟨_, ho⟩
            exact ⟨List.count_eq_zero.mpr fun hm =>
                (hL _ hm y o (hreach hy) ho (hy.tracked ho)).1 rfl,
              List.count_eq_zero.mpr fun hm => (hL _ hm y o (hreach hy) ho (hy.tracked ho)).2.1 b rfl⟩)
          hk
      have hsrc : ∀ {r b}, 0 < L.count (.edgeInc r b) → ¬ DropExhausts V.heap w r := fun hp hE => by
        obtain ⟨o, ho, -⟩ := hpend _ _ hp
        exact (hL _ (List.count_pos_iff.mp hp) _ o (hreach hE) ho (hE.tracked ho)).2.1 _ rfl
      have hdl : DropLedgerOK L V.heap w := fun x hx c hE => by
        obtain ⟨o, ho⟩ : ∃ o, V.heap c = some o := by
          cases hE with
          | mk _ ho _ _ _ _ => exact ⟨_, ho⟩
        have hxc := hL x hx c o (hreach hE) ho (hE.tracked ho)
        refine ⟨fun e => ?_, hxc.1⟩
        by_cases hcD : c ∈ D
        · exact (h.1.unref (.inl hcD)).2.1 x (List.mem_append_left _ hx) e
        rcases hxc.2.2 e with hs | hq
        · exact hs
        · exact absurd hE (hnex hq)
      have hkk : ∀ c o, (Kept B L D V.heap c ∨ ∃ b, 0 < L.count (.edgeInc c b)) →
          V.heap c = some o → ∃ o', V₁.heap c = some o' ∧ o'.2 = o.2 := fun c o hk ho =>
        hdr.keeps_body ho (hk.elim hnex fun ⟨_, hp⟩ => hsrc hp)
      have hkept : ∀ {c}, Kept B L D V.heap c → Kept B L D V₁.heap c := fun hk =>
        Kept.transport (fun c o hk ho => hkk c o (.inl hk) ho)
          (fun c o hc hu => ⟨o, hdr.keep_untracked hc hu, hu⟩) hk
      obtain ⟨K₁, hs, hK₁, hG₁⟩ := h.decRef_untracked hK hw1 hdl hdr
      obtain ⟨K₂, hds, hk, hK₂, hG, hkeep⟩ :=
        ih (held := fun c => held c - single w c) (K := K ++ K₁) hG₁ hK₁
        (fun c => by
          have := hc c; rw [argRefs_cons] at this
          by_cases e : c = w
          · subst e; simp only [hw, not_false_eq_true, and_self, ite_true] at this
            simp only [single_self]; omega
          · simp only [e, false_and, ite_false, Nat.add_zero] at this
            rw [single_ne e]; omega)
        (fun r b hp => by
          obtain ⟨o, ho, hle⟩ := hpend r b hp
          obtain ⟨o', ho', hb⟩ := hkk r o (.inr ⟨b, hp⟩) ho
          exact ⟨o', ho', by rw [hb]; exact hle⟩)
        (fun x hx c o' hr ho' ht => by
          obtain ⟨o, ho, -, -, k, hk⟩ := hdr.back ho'
          have hto : (rcKind o.1.rc).logical.isSome := by
            cases hu : (rcKind o.1.rc).logical with
            | some _ => rfl
            | none =>
              rw [decN_untracked hu] at hk
              rw [← Option.some.inj hk, hu] at ht; cases ht
          obtain ⟨h1, h2, h3⟩ := hL x hx c o
            (Reachable.back (fun q hq => ⟨List.mem_cons_of_mem _ hq.1, hq.2⟩)
              (fun c o' h => by
                obtain ⟨o, ho, hb, -⟩ := hdr.back h; exact ⟨o, ho, hb⟩) hr) ho hto
          exact ⟨h1, h2, fun e => (h3 e).imp_right hkept⟩)
        hrest
      refine ⟨K₁ ++ K₂, .drop hw hdr hs hds, fun x hx => ?_, by rwa [List.append_assoc] at hK₂, ?_,
        fun c o hk' ho => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · rcases hs with ⟨o, o', -, -, rfl⟩ | ⟨F, -, hk', -⟩
          · split at hx
            · simp only [List.mem_singleton] at hx; exact ⟨w, hx⟩
            · cases hx
          · exact hk' x hx
        · exact hk x hx
      · have e : (fun c => held c - single w c - argRefs ws c) = fun c => held c - argRefs (w :: ws) c :=
          funext fun c => by
            rw [argRefs_cons]
            by_cases e : c = w
            · subst e; simp only [single_self, hw, not_false_eq_true, and_self, ite_true]; omega
            · simp only [single_ne e, e, false_and, ite_false, Nat.add_zero, Nat.sub_zero]
        rw [← e]; simp only [List.append_assoc] at hG ⊢; exact hG
      · obtain ⟨o₁, ho₁, hb₁⟩ := hkk c o hk' ho
        obtain ⟨o', ho', hb'⟩ := hkeep c o₁ (hk'.imp_left hkept) ho₁
        exact ⟨o', ho', hb'.trans hb₁⟩

/-- **The owned `lean_thunk_get_own` as one step**, of a forced thunk
(`ThunkGetPre`): the borrowed read (`ThunkGetAny.globalInv_forced`), then
`lean_inc` of the value: the threads gain the reference to it (none for
a tagged scalar, `resultRefs`), and the ledger exactly the increment's
skips (`incSkipped`), at
an untracked count. The value must be outside the deletion worklist,
which holds of every reference of a live object when no `stale` entry
is from the thunk (`GlobalCount.refs_live`), and at a count in range,
which `GlobalInv` does not give (a consistent view does, `Obj.rcRange`
of `AllocView.WF`). -/
theorem ThunkGetOwn.globalInv_forced {S : CodeSpecs} {E : RuntimeEnv A} {t r : Nat}
    (h : GlobalInv V held (L ++ K) D) (hK : UntrackedSkips V.heap K) (hpre : ThunkGetPre t V)
    (hv : ∀ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) → ¬ IsScalar v →
      v ∉ D ∧ ∀ o, V.heap v = some o → RcRange o.1.rc)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, K₂ = List.replicate
        (if IsScalar r then 0 else ((V.heap r).map fun o => incSkipped o.1.rc 1).getD 0) (.skippedInc r) ∧
      UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun c => held c + resultRefs r c) (L ++ (K ++ K₂)) D := by
  obtain ⟨V₁, rd₁, hga, hinc⟩ := hg
  obtain ⟨hdr, size, v, c, ht, hv0⟩ := hpre
  obtain ⟨hdr', size', v', c', ht', hga⟩ := hga
  rw [ht] at ht'; cases ht'
  simp only [hv0, ite_false] at hga
  obtain ⟨hdr'', size'', c'', ht'', -, rfl, rfl⟩ := hga
  rw [ht] at ht''; cases ht''
  by_cases hs : IsScalar r
  · simp only [Inc, hs] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    refine ⟨[], by simp [hs], by simpa using hK, ?_⟩
    have e : (fun c => held c + resultRefs r c) = held := funext fun c => by
      simp [resultRefs, hs]
    rw [e]; simpa using h
  · simp only [Inc, hs] at hinc
    obtain ⟨hvD, hvr⟩ := hv _ _ _ _ ht hs
    obtain ⟨o, ho, -, hK₂, hG⟩ := h.incRefN_skips hK hvD hvr hinc
    refine ⟨_, by simp [hs, ho], hK₂, ?_⟩
    have e : (fun c => held c + resultRefs r c) = fun c => held c + if c = r then 1 else 0 :=
      funext fun c => by simp [resultRefs, hs]
    rw [e]; exact hG

end Steps

/-! ## A call's run over the global invariant -/

section Run

variable {E : RuntimeEnv A} {G : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
  {s : CallState}

theorem nodup_fst_inj : ∀ {l : List (Nat × Nat)}, (l.map (·.1)).Nodup → ∀ {x y : Nat × Nat},
    x ∈ l → y ∈ l → x.1 = y.1 → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | b :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem (f := (·.1)) hy') h.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem (f := (·.1)) hx') h.1
    · exact nodup_fst_inj h.2 hx' hy' e

theorem nodup_of_fst : ∀ {l : List (Nat × Nat)}, (l.map (·.1)).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | b :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hb => h.1 (List.mem_map_of_mem (f := (·.1)) hb), nodup_of_fst h.2⟩

theorem GlobalInv.congr_held {V : AllocView} {held held' : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalInv V held L D) (e : ∀ c, held c = held' c) : GlobalInv V held' L D := by
  have : held = held' := funext e
  subst this; exact h

/-- The global invariant reads each object's count and references only. -/
theorem GlobalCount.congr_heap {H H' : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D)
    (he : ∀ c, (H' c).map (fun o => (o.1.rc, o.2.refs)) = (H c).map (fun o => (o.1.rc, o.2.refs))) :
    GlobalCount H' held L D := by
  have hsome : ∀ c, (H' c).isSome = (H c).isSome := fun c => by
    have := he c; cases h1 : H' c <;> cases h2 : H c <;> simp_all
  have hobj : ∀ c o', H' c = some o' → ∃ o, H c = some o ∧ o'.1.rc = o.1.rc ∧ o'.2.refs = o.2.refs :=
    fun c o' hc => by
      have := he c; rw [hc] at this
      cases h2 : H c with
      | none => rw [h2] at this; cases this
      | some o =>
        rw [h2] at this; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        exact ⟨o, rfl, this.1, this.2⟩
  have hrefs : ∀ c a, ((H' c).map fun o => o.2.refs.count a).getD 0 =
      ((H c).map fun o => o.2.refs.count a).getD 0 := fun c a => by
    cases h1 : H' c with
    | none =>
      have := hsome c; rw [h1] at this
      cases h2 : H c with
      | none => rfl
      | some _ => rw [h2] at this; cases this
    | some o' =>
      obtain ⟨o, ho, -, hr⟩ := hobj c o' h1
      simp [ho, hr]
  have hedges : ∀ S a, edgesFrom H' S a = edgesFrom H S a := fun S a => by
    simp only [edgesFrom, hrefs]
  obtain ⟨S, hS, hc, hnd, hDl, hU, hst⟩ := h
  have hnone : ∀ a, H' a = none ↔ H a = none := fun a => by
    have := hsome a
    cases h1 : H' a <;> cases h2 : H a <;> simp_all
  refine ⟨S, ⟨hS.1, fun a ha => hS.2 a (by rw [← hsome]; exact ha)⟩, fun a o' n ha haD hr => ?_,
    hnd, fun a ha => by rw [hsome]; exact hDl a ha, fun a ha => ?_, fun src a => ?_⟩
  · obtain ⟨o, ho, hrc, -⟩ := hobj a o' ha
    rw [hedges]; exact hc a o n ho haD (hrc ▸ hr)
  · have hU' := hU a (by rw [← hnone]; exact ha)
    refine ⟨hU'.1, hU'.2.1, fun c oc' hc' => ?_⟩
    obtain ⟨oc, hoc, -, hr⟩ := hobj c oc' hc'
    rw [hr]; exact hU'.2.2 c oc hoc
  · rw [hrefs]; exact hst src a

/-- What a call's next state reaches it reached before, or is at an
address that had no object: a general form of the steps' reach. -/
theorem Reachable.back_fresh {H H' : LeanHeap} {R R' : Nat → Prop}
    (hroot : ∀ c, R' c → Reachable H R c ∨ H c = none)
    (hedge : ∀ b ob' c, (Reachable H R b ∨ H b = none) → H' b = some ob' → c ∈ ob'.2.refs →
      Reachable H R c ∨ H c = none) {c : Nat} (h : Reachable H' R' c) :
    Reachable H R c ∨ H c = none := by
  induction h with
  | root h => exact hroot _ h
  | edge _ ho hm ih => exact hedge _ _ _ ih ho hm

/-- **A call's state over the global invariant**, for a caller whose
other references (every frame's, every other thread's, the globals')
are `ext`, with the ledger `L` at entry, the deletion worklist `D`, and
the skips `K` the call's own steps have recorded so far:
- the invariant, with the threads' references `ext` plus the call's
  tokens, and the ledger `L ++ K`;
- every skip at an untracked count, from no edge (`UntrackedSkips`);
- every object's count in `m_rc`'s range, and its extent positive;
- the raw blocks pending, of positive size, at distinct addresses, with
  no object; the reserved blocks pending, distinct, and not raw.
Nothing here constrains `L`: each operation asks its own condition of
it, at the state where it runs (`StepLedgerOK`). The steps keep it
(`CallStep.callGlobal`), so a legal run each of whose steps meets its
condition does (`LegalRun.callGlobal`). -/
structure CallGlobal (ext : Nat → Nat) (L : List InFlight) (D : List Nat)
    (s : CallState) (K : List InFlight) : Prop where
  inv : GlobalInv s.view (fun q => ext q + s.held q) (L ++ K) D
  skips : UntrackedSkips s.view.heap K
  objs : ∀ c o, s.view.heap c = some o → RcRange o.1.rc ∧ 0 < o.extent
  raw_pending : ∀ b ∈ s.raw, b ∈ s.view.pending
  raw_pos : ∀ b ∈ s.raw, 0 < b.2
  raw_free : ∀ b ∈ s.raw, s.view.heap b.1 = none
  raw_nodup : (s.raw.map (·.1)).Nodup
  resv_pending : ∀ b ∈ s.resv, b ∈ s.view.pending
  resv_nodup : s.resv.Nodup
  resv_raw : ∀ b ∈ s.resv, b ∉ s.raw

/-- **Each operation's ledger condition**, at the state `s` where it
runs, toward `t`, on the ledger `L` the call started with (the skips the
call records itself add nothing to any of them):
- a retain (`lean_inc_ref_n`) of `a`: `a` is not being deleted (by
  zero too: `lean_inc_ref_n(a, 0)` still reads and writes `m_rc`, which
  a deletion may have overwritten);
- a drop (`lean_dec_ref`) of `a`: the drop's own condition
  (`DropLedgerOK`) on the heap it runs on: no entry is about an object
  whose count the drop can exhaust but a `stale` edge, and none
  discounts an edge of one. An entry about an object the call reads
  whose count the drop cannot exhaust, another thread's pending
  transfer on it say, is allowed;
- a write in place or a free of an object at count 1 that changes
  anything of it but its count (its body, or a header field such as a
  constructor's tag, `lean_ctor_set_tag`), or removes it, or writes a
  byte of its extent past `m_rc` (an array's unused capacity, say, which
  its body does not record): every entry about it is a `stale` edge
  (`StaleOnly`), and none discounts an edge of it. A step that changes
  only the object's count, a retain of it say, asks nothing of this
  clause; a drop that frees it asks what its `DropLedgerOK` asks
  already.
The other operations ask nothing. Each clause is an implication from
its operation's transition, the change of the heap and the bytes and of
the call's tokens, so a step asks only the conditions of the operations
it is: a drop, which takes a token, is not a retain, which adds `n`. -/
def StepLedgerOK (G : Nat → Prop) (L : List InFlight) (D : List Nat) (s t : CallState) : Prop :=
  (∀ a n, s.Reads G a → IncRefN a n s.view s.bytes (.ok (t.view, t.bytes)) →
    t.held = (fun q => s.held q + if q = a then n else 0) → a ∉ D) ∧
  (∀ a, 0 < s.held a → DecRef a s.view s.bytes (.ok (t.view, t.bytes)) →
    t.held = (fun q => s.held q - if q = a then 1 else 0) → DropLedgerOK L s.view.heap a) ∧
  (∀ a o, 0 < s.held a → s.view.heap a = some o → o.1.rc = 1 →
    ((t.view.heap a).map (fun o' => ({ o'.1 with rc := o.1.rc }, o'.2)) ≠ some o ∨
      ∃ x, a + 4 ≤ x ∧ x < a + o.extent ∧ t.bytes x ≠ s.bytes x) →
    StaleOnly L a ∧ ∀ x ∈ L, x.src ≠ some a)

/-- Each step of a run from `s` along the states `tr` meets its
operation's ledger condition (`StepLedgerOK`), at the state where it
runs. -/
def RunLedgerOK (G : Nat → Prop) (L : List InFlight) (D : List Nat) :
    CallState → List CallState → Prop
  | _, [] => True
  | s, t :: tr => StepLedgerOK G L D s t ∧ RunLedgerOK G L D t tr

/-- What a step's next state `t` reads from the roots `G` and its tokens
the state `s` read, or is at an address that had no object; and every
object at an untracked count stays at one. Every operation gives it
(`CallStep.callGlobal`). -/
def StepBack (G : Nat → Prop) (s t : CallState) : Prop :=
  (∀ c, t.Reads G c → s.Reads G c ∨ s.view.heap c = none) ∧
  ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
    ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none

theorem StepBack.same {t : CallState} (hh : t.view.heap = s.view.heap) (hd : t.held = s.held) :
    StepBack G s t := by
  refine ⟨fun c hc => .inl ?_, fun c o hc hu => ⟨o, by rw [hh]; exact hc, hu⟩⟩
  unfold CallState.Reads at hc ⊢; rw [hh, hd] at hc; exact hc

/-- No skip discounts an edge. -/
theorem UntrackedSkips.no_src {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    {a : Nat} (hL : ∀ x ∈ L, x.src ≠ some a) : ∀ x ∈ L ++ K, x.src ≠ some a := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · rw [h.src hx]; simp

/-- The skips one operation of a call records, as a function of its
transition from `s` to `t`: a retain's, those of its `lean_inc_ref_n`
(`incSkipped`), and a drop's, those of its `lean_dec_ref`
(`DropSkips`); the other operations record none: those that change no
object or token, a publication of a fresh object, an in-place write, and
a free of an object at count 1 (`CallStep.callGlobal`). Each form fixes
the tokens' change, so a retain or a drop that skips is none of the
others. -/
def CallStepSkips (s t : CallState) (K : List InFlight) : Prop :=
  (∃ a n o, s.view.heap a = some o ∧ IncRefN a n s.view s.bytes (.ok (t.view, t.bytes)) ∧
      (∀ q, t.held q = s.held q + if q = a then n else 0) ∧
      K = List.replicate (incSkipped o.1.rc n) (.skippedInc a)) ∨
  (∃ a, 0 < s.held a ∧ DecRef a s.view s.bytes (.ok (t.view, t.bytes)) ∧
      (∀ q, t.held q = s.held q - if q = a then 1 else 0) ∧ DropSkips s.view.heap t.view.heap a K) ∨
  (K = [] ∧ t.view.heap = s.view.heap ∧ t.held = s.held) ∨
  (K = [] ∧ ∃ p o, s.view.heap p = none ∧ t.view.heap = s.view.heap.set p o ∧
      ∀ q, t.held q = s.held q - o.2.refs.count q + if q = p then 1 else 0) ∨
  (K = [] ∧ ∃ a o o', s.view.heap a = some o ∧ o.1.rc = 1 ∧ t.view.heap = s.view.heap.set a o' ∧
      ∀ q, t.held q = s.held q + o.2.refs.count q - o'.2.refs.count q) ∨
  (K = [] ∧ ∃ a o, s.view.heap a = some o ∧ o.1.rc = 1 ∧ t.view.heap = s.view.heap.erase a ∧
      ∀ q, t.held q = s.held q - (if q = a then 1 else 0) + o.2.refs.count q)

/-- The skips a run records along its states `tr` from `s`, in order:
each step's (`CallStepSkips`). -/
inductive TraceSkips : CallState → List CallState → List InFlight → Prop
  | nil (s : CallState) : TraceSkips s [] []
  | cons {s t : CallState} {tr : List CallState} {K₁ K₂ : List InFlight} :
      CallStepSkips s t K₁ → TraceSkips t tr K₂ → TraceSkips s (t :: tr) (K₁ ++ K₂)

theorem GlobalCount.congr_held {H : LeanHeap} {held held' : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) (e : ∀ c, held c = held' c) :
    GlobalCount H held' L D := by
  have : held = held' := funext e
  subst this; exact h

/-! ## Each operation, under its own ledger condition -/

theorem CallGlobal.retain (h : CallGlobal ext L D s K) {a n : Nat} {V' : AllocView}
    {rd' : ByteReader} (haD : a ∉ D) (hr : s.Reads G a)
    (hi : IncRefN a n s.view s.bytes (.ok (V', rd'))) :
    ∃ K₂, CallStepSkips s ⟨V', rd', fun q => s.held q + if q = a then n else 0, s.raw, s.resv⟩ K₂ ∧
      CallGlobal ext L D ⟨V', rd', fun q => s.held q + if q = a then n else 0, s.raw, s.resv⟩
        (K ++ K₂) ∧
      StepBack G s ⟨V', rd', fun q => s.held q + if q = a then n else 0, s.raw, s.resv⟩ := by
  obtain ⟨o, ho, -, hK₂, hG⟩ := h.inv.incRefN_skips h.skips haD
    (fun o ho => (h.objs a o ho).1) hi
  have hra := (h.objs a o ho).1
  refine ⟨_, .inl ⟨a, n, o, ho, hi, fun q => rfl, rfl⟩, ?_⟩
  obtain ⟨o', ho', rfl, -, -⟩ := hi
  rw [ho] at ho'; cases ho'
  have hkeep := setRc_incRefN_keep (n := n) ho hra
  refine ⟨⟨hG.congr_held fun c => Nat.add_assoc _ _ _, hK₂, fun c o' hc => ?_, h.raw_pending,
    h.raw_pos, fun b hb => LeanHeap.setRc_none.mpr (h.raw_free b hb), h.raw_nodup, h.resv_pending,
    h.resv_nodup, h.resv_raw⟩, fun c hc => ?_, hkeep⟩
  · obtain ⟨o₀, h₀, -, he, hne⟩ := setRc_some hc
    refine ⟨?_, he ▸ (h.objs c o₀ h₀).2⟩
    by_cases e : c = a
    · subst e
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
      subst hc
      exact incRefN_range n hra
    · rw [hne e]; exact (h.objs c o₀ h₀).1
  · refine Reachable.back_fresh (fun q hq => ?_) (fun b ob' c hb hob' hm => ?_) hc
    · rcases hq with hq | hq
      · by_cases e : q = a
        · subst e; exact .inl hr
        · simp only [e, ite_false, Nat.add_zero] at hq; exact .inl (.root (.inl hq))
      · exact .inl (.root (.inr hq))
    · obtain ⟨o₀, h₀, hb₀, -⟩ := setRc_some hob'
      rcases hb with hb | hb
      · exact .inl (.edge hb h₀ (hb₀ ▸ hm))
      · rw [hb] at h₀; cases h₀

theorem CallGlobal.drop (h : CallGlobal ext L D s K) {a : Nat} {V' : AllocView}
    {rd' : ByteReader} (ha : 0 < s.held a) (hdl : DropLedgerOK L s.view.heap a)
    (hd : DecRef a s.view s.bytes (.ok (V', rd'))) :
    ∃ K₂, CallStepSkips s ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩ K₂ ∧
      CallGlobal ext L D ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩
        (K ++ K₂) ∧
      StepBack G s ⟨V', rd', fun q => s.held q - if q = a then 1 else 0, s.raw, s.resv⟩ := by
  obtain ⟨K₂, hs, hK, hG⟩ := h.inv.decRef_untracked h.skips (by omega) hdl hd
  have hp := hd.pending
  refine ⟨K₂, .inr (.inl ⟨a, ha, hd, fun q => rfl, hs⟩), ⟨hG.congr_held fun c => ?_, hK,
    fun c o' hc => ?_, fun b hb => by simp only [hp]; exact h.raw_pending b hb, h.raw_pos,
    fun b hb => hd.none (h.raw_free b hb), h.raw_nodup,
    fun b hb => by simp only [hp]; exact h.resv_pending b hb, h.resv_nodup, h.resv_raw⟩,
    fun c hc => ?_, fun c o hc hu => ⟨o, hd.keep_untracked hc hu, hu⟩⟩
  · by_cases e : c = a
    · subst e; simp only [single_self, ite_true]; omega
    · simp only [single_ne e, e, ite_false, Nat.sub_zero]
  · obtain ⟨o, ho, -, he, k, hk⟩ := hd.back hc
    exact ⟨decN_range (h.objs c o ho).1 hk, he ▸ (h.objs c o ho).2⟩
  · refine .inl (Reachable.back (fun q hq => ?_) (fun c o' h => ?_) hc)
    · rcases hq with hq | hq
      · refine .inl ?_
        simp only at hq; split at hq <;> omega
      · exact .inr hq
    · obtain ⟨o, ho, hb, -⟩ := hd.back h; exact ⟨o, ho, hb⟩

theorem CallGlobal.alloc (h : CallGlobal ext L D s K) {n p : Nat} {V' : AllocView}
    {rd' : ByteReader} (ha : s.view.Allocated E s.bytes n p V' rd') :
    CallStepSkips s ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩ [] ∧
      CallGlobal ext L D ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩ K ∧
      StepBack G s ⟨V', rd', s.held, (p, n) :: s.raw, s.resv⟩ := by
  obtain ⟨hn, -, -, hap, rfl, -⟩ := ha
  refine ⟨.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), ⟨h.inv, h.skips, h.objs,
    fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, ?_, fun b hb => List.mem_cons_of_mem _ (h.resv_pending b hb),
    h.resv_nodup, fun b hb hm => ?_⟩, StepBack.same rfl rfl⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.raw_pending b hb)
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hn
    · exact h.raw_pos b hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · show s.view.heap p = none
      cases hp : s.view.heap p with
      | none => rfl
      | some o =>
        have := hap.1 _ o hp; have := (h.objs _ o hp).2; omega
    · exact h.raw_free b hb
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, h.raw_nodup⟩
    obtain ⟨b, hb, hb1⟩ := List.mem_map.mp hm
    have := hap.2.1 b (h.raw_pending b hb); have := h.raw_pos b hb
    simp only at hb1 this; omega
  · rcases List.mem_cons.mp hm with rfl | hm
    · have := hap.2.1 _ (h.resv_pending _ hb); omega
    · exact h.resv_raw b hb hm

theorem CallGlobal.init (h : CallGlobal ext L D s K) (rd' : ByteReader) :
    CallStepSkips s ⟨s.view, rd', s.held, s.raw, s.resv⟩ [] ∧
      CallGlobal ext L D ⟨s.view, rd', s.held, s.raw, s.resv⟩ K ∧
      StepBack G s ⟨s.view, rd', s.held, s.raw, s.resv⟩ :=
  ⟨.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), ⟨h.inv, h.skips, h.objs, h.raw_pending,
    h.raw_pos, h.raw_free, h.raw_nodup, h.resv_pending, h.resv_nodup, h.resv_raw⟩, StepBack.same rfl rfl⟩

theorem CallGlobal.publish (h : CallGlobal ext L D s K) {p : Nat} {o : Obj}
    (hraw : (p, o.extent) ∈ s.raw) (h1 : o.1.rc = 1) (hle : ∀ q, o.2.refs.count q ≤ s.held q) :
    CallStepSkips s ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + (if q = p then 1 else 0), s.raw.erase (p, o.extent),
        s.resv⟩ [] ∧
      CallGlobal ext L D ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + (if q = p then 1 else 0), s.raw.erase (p, o.extent),
        s.resv⟩ K ∧
      StepBack G s ⟨s.view.publish p o, s.bytes,
        fun q => s.held q - o.2.refs.count q + (if q = p then 1 else 0), s.raw.erase (p, o.extent),
        s.resv⟩ := by
  have hp : s.view.heap p = none := h.raw_free _ hraw
  have hnd := nodup_of_fst h.raw_nodup
  have hF := h.inv.1.fillFresh (r := p) hp o (by rw [h1]; decide) (ws := []) (ms := o.2.refs)
    (by simp) (fun w hw => by cases hw) (fun c => by have := hle c; omega)
  have hheap : (s.view.publish p o).heap = s.view.heap.set p o := rfl
  have hkeep : ∀ c oc, s.view.heap c = some oc → (rcKind oc.1.rc).logical = none →
      ∃ o', (s.view.publish p o).heap c = some o' ∧ (rcKind o'.1.rc).logical = none :=
    fun c oc hc hu => by
      have e : c ≠ p := fun e => by rw [e, hp] at hc; cases hc
      exact ⟨oc, by simp only [AllocView.publish, e, ite_false]; exact hc, hu⟩
  have hsame : ∀ c oc, s.view.heap c = some oc → (rcKind oc.1.rc).logical = none →
      (s.view.publish p o).heap c = some oc := fun c oc hc _ => by
    have e : c ≠ p := fun e => by rw [e, hp] at hc; cases hc
    simp only [AllocView.publish, e, ite_false]; exact hc
  refine ⟨.inr (.inr (.inr (.inl ⟨rfl, p, o, hp, rfl, fun q => rfl⟩))), ⟨⟨?_, fun c hc => ?_⟩,
    h.skips.keep hsame, fun c o' hc => ?_,
    fun b hb => ?_, fun b hb => h.raw_pos b (List.mem_of_mem_erase hb), fun b hb => ?_,
    List.Nodup.sublist (List.erase_sublist.map _) h.raw_nodup, fun b hb => ?_, h.resv_nodup,
    fun b hb hm => h.resv_raw b hb (List.mem_of_mem_erase hm)⟩, fun c hc => ?_, hkeep⟩
  · rw [hheap]
    simp only [List.map_nil, List.nil_append] at hF
    refine hF.congr_held fun q => ?_
    have := hle q
    by_cases e : q = p
    · subst e; simp only [single_self, ite_true]; omega
    · simp only [single_ne e, e, ite_false]; omega
  · obtain ⟨n, hn⟩ := h.inv.2 c hc
    exact ⟨n, List.mem_cons_of_mem _ hn⟩
  · by_cases e : c = p
    · subst e
      simp only [AllocView.publish, ite_true, Option.some.injEq] at hc; subst hc
      refine ⟨by rw [h1]; exact ⟨by decide, by decide⟩, h.raw_pos _ hraw⟩
    · simp only [AllocView.publish, e, ite_false] at hc; exact h.objs c o' hc
  · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
    exact (List.mem_erase_of_ne hne).mpr (h.raw_pending b hb)
  · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
    have e : b.1 ≠ p := fun e => hne (nodup_fst_inj h.raw_nodup hb hraw e)
    show (if b.1 = p then some o else s.view.heap b.1) = none
    simp only [e, ite_false]; exact h.raw_free b hb
  · have hne : b ≠ (p, o.extent) := fun e => h.resv_raw b hb (e ▸ hraw)
    exact (List.mem_erase_of_ne hne).mpr (h.resv_pending b hb)
  · refine Reachable.back_fresh (fun q hq => ?_) (fun b ob' c hb hob' hm => ?_) hc
    · rcases hq with hq | hq
      · by_cases e : q = p
        · subst e; exact .inr hp
        · simp only [e, ite_false, Nat.add_zero] at hq; exact .inl (.root (.inl (by omega)))
      · exact .inl (.root (.inr hq))
    · by_cases e : b = p
      · subst e
        simp only [AllocView.publish, ite_true, Option.some.injEq] at hob'; subst hob'
        have := hle c; have := List.count_pos_iff.mpr hm
        exact .inl (.root (.inl (by omega)))
      · simp only [AllocView.publish, e, ite_false] at hob'
        rcases hb with hb | hb
        · exact .inl (.edge hb hob' hm)
        · rw [hb] at hob'; cases hob'

/-- A write in place: one that replaces the object's body asks that no
entry discount an edge of it; one that keeps the body (and, at count 1,
the count) asks nothing. -/
theorem CallGlobal.write (h : CallGlobal ext L D s K) {a : Nat} {o o' : Obj} {rd' : ByteReader}
    (hh : 0 < s.held a) (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) (h1' : o'.1.rc = 1)
    (hext : o'.extent = o.extent) (hle : ∀ q, o'.2.refs.count q ≤ s.held q + o.2.refs.count q)
    (hsrc : o'.2 ≠ o.2 → ∀ x ∈ L, x.src ≠ some a) :
    CallStepSkips s ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩ [] ∧
      CallGlobal ext L D ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩ K ∧
      StepBack G s ⟨{ s.view with heap := s.view.heap.set a o' }, rd',
        fun q => s.held q + o.2.refs.count q - o'.2.refs.count q, s.raw, s.resv⟩ := by
  by_cases eo : o' = o
  · subst eo
    have hset : s.view.heap.set a o' = s.view.heap := funext fun c => by
      by_cases e : c = a
      · subst e; simp [LeanHeap.set, ho]
      · simp [LeanHeap.set, e]
    have hheld : (fun q => s.held q + o'.2.refs.count q - o'.2.refs.count q) = s.held :=
      funext fun q => by omega
    rw [hset, hheld]
    exact h.init rd'
  have hB' : GlobalCount (s.view.heap.set a o')
      (fun q => ext q + (s.held q + o.2.refs.count q - o'.2.refs.count q)) (L ++ K) D := by
    by_cases eb : o'.2 = o.2
    · refine (h.inv.1.congr_heap fun c => ?_).congr_held fun q => by rw [eb]; omega
      by_cases e : c = a
      · subst e; simp [LeanHeap.set, ho, h1, h1', eb]
      · simp [LeanHeap.set, e]
    have hsrc := h.skips.no_src (hsrc eb)
    have hst0 : ∀ c, (L ++ K).count (.stale a c) = 0 := fun c =>
      List.count_eq_zero_of_not_mem fun hm => hsrc _ hm rfl
    have hB := h.inv.1.setBody ho o'.2 (held' := fun q => ext q + (s.held q + o.2.refs.count q -
        o'.2.refs.count q)) (L' := L ++ K)
      (fun c => by have := hle c; push_cast; omega)
      (fun c _ hU => by
        have h0 : ext c + s.held c = 0 := hU.1
        have k := hU.2.2 a o ho
        rw [hst0] at k
        have := hle c
        exact ⟨by omega, by omega, fun x hx _ => .inl hx, fun _ => rfl⟩)
      (fun src c => by
        by_cases e : src = a
        · subst e; rw [hst0]; exact Nat.zero_le _
        · simp only [LeanHeap.set, e, ite_false]; exact h.inv.1.stale_le src c)
    exact hB.congr_heap (H' := s.view.heap.set a o') fun c => by
      by_cases e : c = a
      · subst e; simp [LeanHeap.set, h1, h1']
      · simp [LeanHeap.set, e]
  have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
  have hkeep : ∀ c oc, s.view.heap c = some oc → (rcKind oc.1.rc).logical = none →
      ∃ o₂, (s.view.heap.set a o') c = some o₂ ∧ (rcKind o₂.1.rc).logical = none :=
    fun c oc hc hu => by
      have e : c ≠ a := fun e => by subst e; rw [ho] at hc; cases hc; rw [hu] at hta; cases hta
      exact ⟨oc, by simp only [LeanHeap.set, e, ite_false]; exact hc, hu⟩
  have hsame : ∀ c oc, s.view.heap c = some oc → (rcKind oc.1.rc).logical = none →
      (s.view.heap.set a o') c = some oc := fun c oc hc hu => by
    have e : c ≠ a := fun e => by subst e; rw [ho] at hc; cases hc; rw [hu] at hta; cases hta
    simp only [LeanHeap.set, e, ite_false]; exact hc
  refine ⟨.inr (.inr (.inr (.inr (.inl ⟨rfl, a, o, o', ho, h1, rfl, fun q => rfl⟩)))),
    ⟨⟨hB', h.inv.2⟩, h.skips.keep hsame, fun c o₂ hc => ?_, h.raw_pending, h.raw_pos,
    fun b hb => ?_, h.raw_nodup, h.resv_pending, h.resv_nodup, h.resv_raw⟩, fun c hc => ?_, hkeep⟩
  · by_cases e : c = a
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
      exact ⟨by rw [h1']; exact ⟨by decide, by decide⟩, hext ▸ (h.objs _ o ho).2⟩
    · simp only [LeanHeap.set, e, ite_false] at hc; exact h.objs c o₂ hc
  · have e : b.1 ≠ a := fun e => by have := h.raw_free b hb; rw [e, ho] at this; cases this
    show (if b.1 = a then some o' else s.view.heap b.1) = none
    simp only [e, ite_false]; exact h.raw_free b hb
  · refine Reachable.back_fresh (fun q hq => ?_) (fun b ob' c hb hob' hm => ?_) hc
    · rcases hq with hq | hq
      · by_cases hq' : 0 < s.held q
        · exact .inl (.root (.inl hq'))
        · simp only at hq
          exact .inl (.edge (.root (.inl hh)) ho (List.count_pos_iff.mp (by omega)))
      · exact .inl (.root (.inr hq))
    · by_cases e : b = a
      · subst e
        simp only [LeanHeap.set, ite_true, Option.some.injEq] at hob'; subst hob'
        have := hle c; have := List.count_pos_iff.mpr hm
        by_cases hc' : 0 < s.held c
        · exact .inl (.root (.inl hc'))
        · exact .inl (.edge (.root (.inl hh)) ho (List.count_pos_iff.mp (by omega)))
      · simp only [LeanHeap.set, e, ite_false] at hob'
        rcases hb with hb | hb
        · exact .inl (.edge hb hob' hm)
        · rw [hb] at hob'; cases hob'

theorem CallGlobal.free (h : CallGlobal ext L D s K) {a : Nat} {o : Obj} {V' : AllocView}
    {rd' : ByteReader} (hh : 0 < s.held a) (ho : s.view.heap a = some o) (h1 : o.1.rc = 1)
    (hst : StaleOnly L a) (hsrc : ∀ x ∈ L, x.src ≠ some a)
    (hf : FreeObject a s.view s.bytes (.ok (V', rd'))) :
    CallStepSkips s ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q,
        s.raw, s.resv⟩ [] ∧
      CallGlobal ext L D ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q,
        s.raw, s.resv⟩ K ∧
      StepBack G s ⟨V', rd', fun q => s.held q - (if q = a then 1 else 0) + o.2.refs.count q,
        s.raw, s.resv⟩ := by
  obtain ⟨o₂, n, -, -, rfl, -⟩ := hf
  have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
  obtain ⟨-, -, haD, hG⟩ := h.inv.1.freeOwned_noSrc ho h1 (by show 1 ≤ ext a + s.held a; omega)
    (h.skips.staleOnly ho hta hst) (h.skips.no_src hsrc)
  have hkeep : ∀ c oc, s.view.heap c = some oc → (rcKind oc.1.rc).logical = none →
      ∃ o₃, (s.view.heap.erase a) c = some o₃ ∧ (rcKind o₃.1.rc).logical = none :=
    fun c oc hc hu => by
      have e : c ≠ a := fun e => by subst e; rw [ho] at hc; cases hc; rw [hu] at hta; cases hta
      exact ⟨oc, by simp only [LeanHeap.erase, e, ite_false]; exact hc, hu⟩
  have hsame : ∀ c oc, s.view.heap c = some oc → (rcKind oc.1.rc).logical = none →
      (s.view.heap.erase a) c = some oc := fun c oc hc hu => by
    have e : c ≠ a := fun e => by subst e; rw [ho] at hc; cases hc; rw [hu] at hta; cases hta
    simp only [LeanHeap.erase, e, ite_false]; exact hc
  refine ⟨.inr (.inr (.inr (.inr (.inr ⟨rfl, a, o, ho, h1, rfl, fun q => rfl⟩)))),
    ⟨⟨hG.congr_held fun c => ?_, fun c hc => ?_⟩, h.skips.keep hsame, fun c o₃ hc => ?_,
    h.raw_pending, h.raw_pos, fun b hb => ?_, h.raw_nodup,
    h.resv_pending, h.resv_nodup, h.resv_raw⟩, fun c hc => ?_, hkeep⟩
  · by_cases e : c = a
    · subst e; simp only [single_self, ite_true]; omega
    · simp only [single_ne e, e, ite_false, Nat.sub_zero]; omega
  · obtain ⟨m, hm⟩ := h.inv.2 c hc
    have e : c ≠ a := fun e => haD (e ▸ hc)
    exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [e]⟩⟩
  · have e : c ≠ a := fun e => by subst e; simp [AllocView.freeObj, LeanHeap.erase] at hc
    simp only [AllocView.freeObj, LeanHeap.erase, e, ite_false] at hc; exact h.objs c o₃ hc
  · show (if b.1 = a then none else s.view.heap b.1) = none
    split
    · rfl
    · exact h.raw_free b hb
  · refine Reachable.back_fresh (fun q hq => ?_) (fun b ob' c hb hob' hm => ?_) hc
    · rcases hq with hq | hq
      · by_cases hq' : 0 < s.held q
        · exact .inl (.root (.inl hq'))
        · simp only at hq
          have : 0 < o.2.refs.count q := by split at hq <;> omega
          exact .inl (.edge (.root (.inl hh)) ho (List.count_pos_iff.mp this))
      · exact .inl (.root (.inr hq))
    · have e : b ≠ a := fun e => by
        subst e; simp [AllocView.freeObj, LeanHeap.erase] at hob'
      simp only [AllocView.freeObj, LeanHeap.erase, e, ite_false] at hob'
      rcases hb with hb | hb
      · exact .inl (.edge hb hob' hm)
      · rw [hb] at hob'; cases hob'

theorem CallGlobal.freeRaw (h : CallGlobal ext L D s K) {p n : Nat} {rd' : ByteReader}
    (hraw : (p, n) ∈ s.raw) :
    CallStepSkips s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw.erase (p, n), s.resv⟩ [] ∧
      CallGlobal ext L D ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw.erase (p, n), s.resv⟩ K ∧
      StepBack G s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw.erase (p, n), s.resv⟩ := by
  have hnd := nodup_of_fst h.raw_nodup
  refine ⟨.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), ⟨h.inv, h.skips, h.objs,
    fun b hb => ?_, fun b hb => h.raw_pos b (List.mem_of_mem_erase hb),
    fun b hb => h.raw_free b (List.mem_of_mem_erase hb),
    List.Nodup.sublist (List.erase_sublist.map _) h.raw_nodup, fun b hb => ?_, h.resv_nodup,
    fun b hb hm => h.resv_raw b hb (List.mem_of_mem_erase hm)⟩, StepBack.same rfl rfl⟩
  · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
    exact (List.mem_erase_of_ne hne).mpr (h.raw_pending b hb)
  · have hne : b ≠ (p, n) := fun e => h.resv_raw b hb (e ▸ hraw)
    exact (List.mem_erase_of_ne hne).mpr (h.resv_pending b hb)

theorem CallGlobal.reserve (h : CallGlobal ext L D s K) {p : Nat} {V' : AllocView}
    {rd' : ByteReader} (hr : s.view.Reserved E s.bytes (miMallocExtent 0) p V' rd') :
    CallStepSkips s ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩ [] ∧
      CallGlobal ext L D ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩ K ∧
      StepBack G s ⟨V', rd', s.held, s.raw, (p, miMallocExtent 0) :: s.resv⟩ := by
  obtain ⟨hn, -, -, hap, rfl, -⟩ := hr
  refine ⟨.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), ⟨h.inv, h.skips, h.objs,
    fun b hb => List.mem_cons_of_mem _ (h.raw_pending b hb), h.raw_pos, h.raw_free, h.raw_nodup,
    fun b hb => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, h.resv_nodup⟩, fun b hb hm => ?_⟩,
    StepBack.same rfl rfl⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.resv_pending b hb)
  · have := hap.2.1 _ (h.resv_pending _ hm); omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · have := hap.2.1 _ (h.raw_pending _ hm); omega
    · exact h.resv_raw b hb hm

theorem CallGlobal.freeReserved (h : CallGlobal ext L D s K) {p n : Nat} {rd' : ByteReader}
    (hres : (p, n) ∈ s.resv) :
    CallStepSkips s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held, s.raw,
        s.resv.erase (p, n)⟩ [] ∧
      CallGlobal ext L D ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw, s.resv.erase (p, n)⟩ K ∧
      StepBack G s ⟨{ s.view with pending := s.view.pending.erase (p, n) }, rd', s.held,
        s.raw, s.resv.erase (p, n)⟩ := by
  refine ⟨.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), ⟨h.inv, h.skips, h.objs,
    fun b hb => ?_, h.raw_pos, h.raw_free, h.raw_nodup, fun b hb => ?_, h.resv_nodup.erase _,
    fun b hb => h.resv_raw b (List.mem_of_mem_erase hb)⟩, StepBack.same rfl rfl⟩
  · have hne : b ≠ (p, n) := fun e => h.resv_raw _ hres (e ▸ hb)
    exact (List.mem_erase_of_ne hne).mpr (h.raw_pending b hb)
  · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff h.resv_nodup).mp hb
    exact (List.mem_erase_of_ne hne).mpr (h.resv_pending b hb)

/-! ## Every operation, and a legal run -/

/-- **Each operation of a call keeps its state over the global
invariant** (`CallGlobal`) under its own ledger condition, at the state
where it runs (`StepLedgerOK`), the ledger gaining the skips the
operation records (`CallStepSkips`): a retain's and a drop's, none for
the others. What the next state reads from any roots `G` that include
the call's globals `G₀`, it read before or is fresh (`StepBack`). -/
theorem CallStep.callGlobal {G₀ : Nat → Prop} {t : CallState} (hs : CallStep E G₀ s t)
    (hG : ∀ g, G₀ g → G g) (hok : StepLedgerOK G₀ L D s t) (h : CallGlobal ext L D s K) :
    ∃ K₂, CallStepSkips s t K₂ ∧ CallGlobal ext L D t (K ++ K₂) ∧ StepBack G s t := by
  have nil : ∀ {t : CallState}, CallStepSkips s t [] ∧ CallGlobal ext L D t K ∧ StepBack G s t →
      ∃ K₂, CallStepSkips s t K₂ ∧ CallGlobal ext L D t (K ++ K₂) ∧ StepBack G s t := fun hk =>
    ⟨[], hk.1, by rw [List.append_nil]; exact hk.2.1, hk.2.2⟩
  obtain ⟨hokR, hokD, hokX⟩ := hok
  cases hs with
  | retain hr _ hi =>
    exact h.retain (hokR _ _ hr hi rfl) (Reachable.mono_roots (fun q hq => hq.imp id (hG q)) hr) hi
  | drop hh _ hd => exact h.drop hh (hokD _ hh hd rfl) hd
  | alloc _ _ _ ha => exact nil (h.alloc ha)
  | init => exact nil (h.init _)
  | publish hraw _ h1 _ _ _ hle => exact nil (h.publish hraw h1 hle)
  | write hh ho h1 h1' hext _ _ _ _ hle =>
    exact nil (h.write hh ho h1 h1' hext hle fun e =>
      (hokX _ _ hh ho h1 (.inl (by
        simp only [LeanHeap.set, ite_true, Option.map_some, ne_eq, Option.some.injEq]
        intro k; apply e; rw [← k]))).2)
  | free hh ho h1 _ hf =>
    refine nil (h.free hh ho h1 (hokX _ _ hh ho h1 (.inl ?_)).1 (hokX _ _ hh ho h1 (.inl ?_)).2 hf) <;>
    · obtain ⟨_, _, -, -, rfl, -⟩ := hf
      simp [AllocView.freeObj, LeanHeap.erase]
  | freeRaw hraw => exact nil (h.freeRaw hraw)
  | reserve hr => exact nil (h.reserve hr)
  | freeReserved hres => exact nil (h.freeReserved hres)

/-- A transition keeps, with its body, every object that no drop of a
reference the state holds exhausts. Every operation does
(`CallStep.keeps`). -/
def StepKeeps (s t : CallState) : Prop :=
  ∀ c o, s.view.heap c = some o → (∀ a, 0 < s.held a → ¬ DropExhausts s.view.heap a c) →
    ∃ o', t.view.heap c = some o' ∧ o'.2 = o.2

/-- A drop of a reference the state holds keeps what no such drop exhausts. -/
theorem StepKeeps.of_decRef {s t : CallState} {a : Nat} {rd' : ByteReader}
    (hd : DecRef a s.view s.bytes (.ok (t.view, rd'))) (ha : 0 < s.held a) : StepKeeps s t :=
  fun _ _ hc hnex => hd.keeps_body hc (hnex _ ha)

/-- **Every operation keeps what no drop of the call's exhausts**
(`StepKeeps`): a retain changes a count; a drop frees only what it
exhausts; a write or a free is of an object at count 1 the call holds,
which its drop would exhaust; a publication is at an address with no
object; the others change no object. -/
theorem CallStep.keeps {t : CallState} (hs : CallStep E G s t) (h : CallGlobal ext L D s K) :
    StepKeeps s t := by
  intro c o hc hnex
  cases hs with
  | retain _ _ hi =>
    obtain ⟨o₀, -, rfl, -, -⟩ := hi; exact LeanHeap.setRc_keeps hc
  | drop hh _ hd => exact hd.keeps_body hc (hnex _ hh)
  | alloc _ _ _ ha => obtain ⟨-, -, -, -, rfl, -⟩ := ha; exact ⟨o, hc, rfl⟩
  | init => exact ⟨o, hc, rfl⟩
  | publish hraw =>
    have hp := h.raw_free _ hraw
    refine ⟨o, ?_, rfl⟩
    have hne : ¬ c = _ := fun e => by rw [e] at hc; simp only at hp; rw [hp] at hc; cases hc
    show (if c = _ then _ else _) = _
    simp only [hne, ↓reduceIte]; exact hc
  | write hh ho h1 =>
    have hca : ¬ c = _ := fun e => hnex _ hh (by rw [e]; exact DropExhausts.of_rc_one ho h1)
    exact ⟨o, by show (if c = _ then _ else _) = _; simp only [hca, ↓reduceIte]; exact hc, rfl⟩
  | free hh ho h1 _ hf =>
    have hca : ¬ c = _ := fun e => hnex _ hh (by rw [e]; exact DropExhausts.of_rc_one ho h1)
    obtain ⟨_, _, -, -, rfl, -⟩ := hf
    exact ⟨o, by show (if c = _ then _ else _) = _; simp only [hca, ↓reduceIte]; exact hc, rfl⟩
  | freeRaw => exact ⟨o, hc, rfl⟩
  | reserve hr => obtain ⟨-, -, -, -, rfl, -⟩ := hr; exact ⟨o, hc, rfl⟩
  | freeReserved => exact ⟨o, hc, rfl⟩

/-- **A legal run each of whose steps meets its operation's ledger
condition keeps the call's state over the global invariant**
(`RunLedgerOK`): the ledger at its last state is the one it started with
followed by the skips its steps record, in order (`TraceSkips`). -/
theorem LegalRun.callGlobal {s t : CallState} {tr : List CallState} (hr : LegalRun E G s tr t) :
    ∀ {K : List InFlight}, RunLedgerOK G L D s tr → CallGlobal ext L D s K →
      ∃ K₂, TraceSkips s tr K₂ ∧ CallGlobal ext L D t (K ++ K₂) := by
  induction hr with
  | refl s => exact fun _ h => ⟨[], .nil s, by rw [List.append_nil]; exact h⟩
  | step hs _ ih =>
    intro K hok h
    obtain ⟨hok₁, hok₂⟩ := hok
    obtain ⟨K₁, hk₁, h₁, -⟩ := hs.callGlobal (G := G) (fun _ h => h) hok₁ h
    obtain ⟨K₂, hk₂, h₂⟩ := ih hok₂ h₁
    exact ⟨K₁ ++ K₂, .cons hk₁ hk₂, by rwa [List.append_assoc] at h₂⟩

/-- At every state of such a run, not only its last. -/
theorem LegalRun.callGlobal_states {s t : CallState} {tr : List CallState}
    (hr : LegalRun E G s tr t) :
    ∀ {K : List InFlight}, RunLedgerOK G L D s tr → CallGlobal ext L D s K →
      ∀ u ∈ tr, ∃ K₂, CallGlobal ext L D u (K ++ K₂) := by
  induction hr with
  | refl s => exact fun _ _ u hu => by cases hu
  | step hs _ ih =>
    intro K hok h u hu
    obtain ⟨hok₁, hok₂⟩ := hok
    obtain ⟨K₁, -, h₁, -⟩ := hs.callGlobal (G := G) (fun _ h => h) hok₁ h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨K₁, h₁⟩
    · obtain ⟨K₂, h₂⟩ := ih hok₂ h₁ u hu
      exact ⟨K₁ ++ K₂, by rwa [List.append_assoc] at h₂⟩

/-! ## The ledger premise of a call whose operations are not known -/

/-- **A ledger premise at a call's entry that every operation's
condition follows from**, for the roots `G` (the call's declared
globals, and any other references a caller keeps whose reach the state
should cover), on the ledger `L` the call starts with and the deletion
list `D`, for the base `B` of references outside the call (`Kept`):
- `cleanSource`: no entry discounts an edge of an object the call can
  read (`CallState.Reads`): neither a `stale` entry nor an attributed
  pending increment (`edgeInc`) is from one;
- `edgeBacked`: for each source and object with an attributed pending
  increment (`edgeInc`), the source's attributed increments and `stale`
  entries to it are within its slots to it (for a pair with `stale`
  entries alone the global count bounds them, `GlobalCount.stale_le`);
- `target`: every entry about an object the call can read at a tracked
  count is a `stale` edge, or about a kept object (`Kept`).

No drop of the call's can exhaust a kept object (`Kept.not_exhausts`),
nor is one at count 1 while the call holds it. The premise holds at
every state of a run from one where it does (`CallReads.next`), and
gives every operation's ledger condition where it runs
(`CallGlobal.stepLedgerOK`), so a run whose operations are not known
keeps the invariant (`LegalRun.callGlobal_reads`). A run whose steps
are known is covered by `RunLedgerOK` directly (`CallPost.globalInv`). -/
structure CallReads (G : Nat → Prop) (B : Nat → Nat) (L : List InFlight) (D : List Nat)
    (s : CallState) : Prop where
  cleanSource : ∀ x ∈ L, ∀ c, s.Reads G c → x.src ≠ some c ∧ ∀ b, x ≠ .edgeInc c b
  edgeBacked : ∀ r b, 0 < L.count (.edgeInc r b) → ∃ o, s.view.heap r = some o ∧
    L.count (.stale r b) + L.count (.edgeInc r b) ≤ o.2.refs.count b
  target : ∀ x ∈ L, ∀ c, s.Reads G c → x.target = c → ∀ o, s.view.heap c = some o →
    (rcKind o.1.rc).logical.isSome → x.src.isSome ∨ Kept B L D s.view.heap c

/-- It reads the heap and the tokens only. -/
theorem CallReads.congr {B : Nat → Nat} {s t : CallState} (h : CallReads G B L D s)
    (hh : t.view.heap = s.view.heap) (hd : t.held = s.held) : CallReads G B L D t := by
  have hc' : ∀ c, t.Reads G c → s.Reads G c := fun c hc => by
    unfold CallState.Reads at hc ⊢; rw [← hh, ← hd]; exact hc
  exact ⟨fun x hx c hc => h.cleanSource x hx c (hc' c hc), by rw [hh]; exact h.edgeBacked,
    fun x hx c hc => by rw [hh]; exact h.target x hx c (hc' c hc)⟩

/-- With no ledger from before the call, the premise holds at every
state. -/
theorem CallReads.nil {B : Nat → Nat} {s : CallState} : CallReads G B [] D s :=
  ⟨fun _ h => (nomatch h), fun _ _ h => by simp at h, fun _ h => (nomatch h)⟩

/-- No entry discounts an edge of an object the call reads. -/
theorem CallReads.noFrom {B : Nat → Nat} (hR : CallReads G B L D s) {y : Nat} (hy : s.Reads G y)
    (b : Nat) : L.count (.stale y b) = 0 ∧ L.count (.edgeInc y b) = 0 :=
  ⟨List.count_eq_zero.mpr fun hm => (hR.cleanSource _ hm y hy).1 rfl,
   List.count_eq_zero.mpr fun hm => (hR.cleanSource _ hm y hy).2 b rfl⟩

/-- What the call can read is not being deleted: a reference the call
holds or a global is one some thread holds, and an edge to an object
being deleted is a `stale` one, from an object the call cannot read. -/
theorem CallGlobal.not_mem_D {B : Nat → Nat} (h : CallGlobal ext L D s K)
    (hG : ∀ g, G g → 0 < ext g) (hR : CallReads G B L D s) {a : Nat} (ha : s.Reads G a) :
    a ∉ D := by
  induction ha with
  | root hr =>
    intro hD
    have := (h.inv.1.unref (.inl hD)).1
    simp only at this
    rcases hr with hr | hr
    · omega
    · have := hG _ hr; omega
  | @edge b c ob hb hob hm ih =>
    intro hD
    have k := (h.inv.1.unref (.inl hD)).2.2 b ob hob
    have hpos := List.count_pos_iff.mpr hm
    rw [k] at hpos
    rcases List.mem_append.mp (List.count_pos_iff.mp hpos) with hx | hx
    · exact (hR.cleanSource _ hx b hb).1 rfl
    · have := h.skips.src hx; simp [InFlight.src] at this

/-- No drop of a reference the call holds exhausts a kept object. -/
theorem CallGlobal.kept_not_exhausts {B : Nat → Nat} (h : CallGlobal ext L D s K)
    (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s) {a c : Nat} (ha : 0 < s.held a)
    (hk : Kept B L D s.view.heap c) : ¬ DropExhausts s.view.heap a c :=
  Kept.not_exhausts h.inv.1 h.skips hR.edgeBacked
    (fun q => by
      have := hB q
      split
      · next e => subst e; omega
      · omega)
    (fun y hy b => hR.noFrom (Reachable.mono_roots (fun q e => .inl (by subst e; exact ha))
      hy.reachable) b) hk

/-- Nor a source of an attributed pending increment, which the call
cannot read. -/
theorem CallGlobal.premise_not_exhausts {B : Nat → Nat} (h : CallGlobal ext L D s K)
    (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s) {a c : Nat} (ha : 0 < s.held a)
    (hc : Kept B L D s.view.heap c ∨ ∃ b, 0 < L.count (.edgeInc c b)) :
    ¬ DropExhausts s.view.heap a c := fun hE => hc.elim
  (fun hc => h.kept_not_exhausts hB hR ha hc hE)
  (fun ⟨b, hp⟩ => (hR.cleanSource _ (List.count_pos_iff.mp hp) c
    (Reachable.mono_roots (fun q e => .inl (by subst e; exact ha)) hE.reachable)).2 b rfl)

/-- The drop's condition of a reference the call holds: what the drop
can exhaust the call reads, and is not kept. -/
theorem CallGlobal.dropLedgerOK {B : Nat → Nat} (h : CallGlobal ext L D s K)
    (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s) {a : Nat}
    (ha : 0 < s.held a) : DropLedgerOK L s.view.heap a := fun x hx c hE => by
  have hc : s.Reads G c :=
    Reachable.mono_roots (fun q e => .inl (by subst e; exact ha)) hE.reachable
  refine ⟨fun e => ?_, (hR.cleanSource x hx c hc).1⟩
  by_cases hcD : c ∈ D
  · exact (h.inv.1.unref (.inl hcD)).2.1 x (List.mem_append_left _ hx) e
  obtain ⟨o, ho⟩ : ∃ o, s.view.heap c = some o := by
    cases hE with
    | mk _ ho _ _ _ _ => exact ⟨_, ho⟩
  rcases hR.target x hx c hc e o ho (hE.tracked ho) with hs | hk
  · exact hs
  · exact absurd hE (h.kept_not_exhausts hB hR ha hk)

/-- The condition of a write or a free of an object the call holds at
count 1: it is not kept, since its drop would exhaust it. -/
theorem CallGlobal.exclusiveOK {B : Nat → Nat} (h : CallGlobal ext L D s K)
    (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s) {a : Nat}
    {o : Obj} (ha : 0 < s.held a) (ho : s.view.heap a = some o) (h1 : o.1.rc = 1) :
    StaleOnly L a ∧ ∀ x ∈ L, x.src ≠ some a := by
  have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
  refine ⟨fun x hx e => ?_, fun x hx => (hR.cleanSource x hx a (.root (.inl ha))).1⟩
  rcases hR.target x hx a (.root (.inl ha)) e o ho hta with hs | hk
  · exact hs
  · exact absurd (DropExhausts.of_rc_one ho h1) (h.kept_not_exhausts hB hR ha hk)

/-- **Every operation's ledger condition follows from the premise**
(`CallReads`), at a state over the invariant, with the globals referred
to from outside and the base among the references outside the call. -/
theorem CallGlobal.stepLedgerOK {B : Nat → Nat} {G₀ : Nat → Prop} {t : CallState}
    (h : CallGlobal ext L D s K) (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s) : StepLedgerOK G₀ L D s t :=
  ⟨fun _ _ hr _ _ => h.not_mem_D hG hR (Reachable.mono_roots (fun q hq => hq.imp id (hG₀ q)) hr),
    fun _ ha _ _ => h.dropLedgerOK hB hR ha, fun _ _ ha ho h1 _ => h.exclusiveOK hB hR ha ho h1⟩

/-- **The premise carries over to the next state**: what it reads, the
state read, or is at an address that had no object, about which every
entry is `stale`, discounting no edge of it; an object at a tracked
count after the step was at one before it; and the transition keeps
kept each kept target of an entry without a source at a tracked count,
and each source of an attributed pending increment with its body, so
each source keeps its slots. -/
theorem CallReads.next_kept {B held : Nat → Nat} (hG : GlobalCount s.view.heap held (L ++ K) D)
    (hR : CallReads G B L D s) {t : CallState} (hb : StepBack G s t)
    (hkt : ∀ x ∈ L, x.src = none → ∀ o, s.view.heap x.target = some o →
      (rcKind o.1.rc).logical.isSome → Kept B L D s.view.heap x.target →
      Kept B L D t.view.heap x.target)
    (hes : ∀ c o b, 0 < L.count (.edgeInc c b) → s.view.heap c = some o →
      ∃ o', t.view.heap c = some o' ∧ o'.2 = o.2) :
    CallReads G B L D t := by
  have hfresh : ∀ x ∈ L, ∀ c, s.view.heap c = none →
      x.src ≠ some c ∧ (∀ b, x ≠ .edgeInc c b) ∧ (x.target = c → x.src.isSome) := fun x hx c hn => by
    have hU := hG.unref (.inr hn)
    refine ⟨fun hs => ?_, fun b e => ?_, fun ht => hU.2.1 x (List.mem_append_left _ hx) ht⟩
    · obtain ⟨y, hy⟩ := InFlight.eq_stale (a := x.target) rfl (by rw [hs]; rfl)
      rw [hy] at hs hx
      simp only [InFlight.src, Option.some.injEq] at hs
      subst hs
      have := hG.stale_le y x.target
      rw [hn] at this
      simp only [Option.map_none, Option.getD_none, Nat.le_zero, List.count_eq_zero] at this
      exact this (List.mem_append_left K hx)
    · subst e
      obtain ⟨o, ho, -⟩ := hR.edgeBacked c b (List.count_pos_iff.mpr hx)
      rw [hn] at ho; cases ho
  refine ⟨fun x hx c hc => ?_, fun r b hp => ?_, fun x hx c hc ht o' ho' htr => ?_⟩
  · rcases hb.1 c hc with hr | hn
    · exact hR.cleanSource x hx c hr
    · exact ⟨(hfresh x hx c hn).1, (hfresh x hx c hn).2.1⟩
  · obtain ⟨o, ho, hle⟩ := hR.edgeBacked r b hp
    obtain ⟨o', ho', hb'⟩ := hes r o b hp ho
    exact ⟨o', ho', by rw [hb']; exact hle⟩
  · rcases hb.1 c hc with hr | hn
    · cases hs : s.view.heap c with
      | none => exact .inl ((hfresh x hx c hs).2.2 ht)
      | some o =>
        cases hu : (rcKind o.1.rc).logical with
        | some _ =>
          rcases hR.target x hx c hr ht o hs (by simp [hu]) with h1 | h1
          · exact .inl h1
          · cases hsrc : x.src with
            | some _ => exact .inl rfl
            | none => subst ht; exact .inr (hkt x hx hsrc o hs (by simp [hu]) h1)
        | none =>
          obtain ⟨o'', ho'', hu'⟩ := hb.2 c o hs hu
          rw [ho'] at ho''; cases ho''; rw [hu'] at htr; cases htr
    · exact .inl ((hfresh x hx c hn).2.2 ht)

/-- On a transition that keeps each kept object and each source of an
attributed pending increment with its body. -/
theorem CallReads.next_gen {B held : Nat → Nat} (hG : GlobalCount s.view.heap held (L ++ K) D)
    (hR : CallReads G B L D s) {t : CallState} (hb : StepBack G s t)
    (hkk : ∀ c o, (Kept B L D s.view.heap c ∨ ∃ b, 0 < L.count (.edgeInc c b)) →
      s.view.heap c = some o → ∃ o', t.view.heap c = some o' ∧ o'.2 = o.2) :
    CallReads G B L D t :=
  hR.next_kept hG hb (fun _ _ _ _ _ _ h1 =>
      Kept.transport (fun c o hk ho => hkk c o (.inl hk) ho) hb.2 h1)
    fun c o b hp ho => hkk c o (.inr ⟨b, hp⟩) ho

/-- **Over one operation**: a kept object is one no drop of the call's
exhausts, and a source of an attributed pending increment one the call
cannot read, so the step keeps either with its body (`StepKeeps`). -/
theorem CallReads.next {B : Nat → Nat} (h : CallGlobal ext L D s K) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads G B L D s) {t : CallState} (hb : StepBack G s t) (hk : StepKeeps s t) :
    CallReads G B L D t :=
  hR.next_gen h.inv.1 hb fun c o hc ho => hk c o ho fun _ ha => h.premise_not_exhausts hB hR ha hc

/-- **A legal run keeps the call's state over the global invariant from
the premise at its entry** (`CallReads`), whatever its operations: each
step meets its operation's condition (`RunLedgerOK`), and the premise
holds at the last state, for the same roots `G`, which may include
references the caller keeps beyond the call's globals `G₀`. -/
theorem LegalRun.callGlobal_reads {B : Nat → Nat} {G₀ : Nat → Prop} {s t : CallState}
    {tr : List CallState}
    (hr : LegalRun E G₀ s tr t) (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) :
    ∀ {K : List InFlight}, CallReads G B L D s → CallGlobal ext L D s K →
      RunLedgerOK G₀ L D s tr ∧
        ∃ K₂, TraceSkips s tr K₂ ∧ CallGlobal ext L D t (K ++ K₂) ∧ CallReads G B L D t := by
  induction hr with
  | refl s => exact fun hR h => ⟨trivial, [], .nil s, by rw [List.append_nil]; exact h, hR⟩
  | step hs _ ih =>
    intro K hR h
    obtain ⟨K₁, hk₁, h₁, hb⟩ := hs.callGlobal hG₀ (h.stepLedgerOK hG₀ hG hB hR) h
    obtain ⟨hok₂, K₂, hk₂, h₂, hR₂⟩ := ih (CallReads.next h hB hR hb (hs.keeps h)) h₁
    exact ⟨⟨h.stepLedgerOK hG₀ hG hB hR, hok₂⟩, K₁ ++ K₂, .cons hk₁ hk₂,
      by rwa [List.append_assoc] at h₂, hR₂⟩

/-! ## Entry and the call's ends -/

/-- **The call's state over the global invariant at entry**
(`CallState.entry`), after skips `K` the caller's earlier operations
recorded: from the invariant with the arguments' references
(`argRefs`) among the threads', the skips at untracked counts, the
counts in range and the extents positive. -/
theorem CallGlobal.entry {args : List Nat} {V : AllocView} {rd : ByteReader}
    (h : GlobalInv V (fun q => ext q + argRefs args q) (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hobjs : ∀ c o, V.heap c = some o → RcRange o.1.rc ∧ 0 < o.extent) :
    CallGlobal ext L D (CallState.entry args V rd) K :=
  ⟨h, hK, hobjs, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    List.nodup_nil, (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h)⟩

/-- The counts in range and the extents positive follow from a
consistent view. -/
theorem CallGlobal.entry_of_wf {args : List Nat} {V : AllocView} {rd : ByteReader}
    (hV : V.WF A rd) (h : GlobalInv V (fun q => ext q + argRefs args q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) :
    CallGlobal ext L D (CallState.entry args V rd) K :=
  CallGlobal.entry h hK fun c o ho => by
    have hw := (hV.1.1 c o ho).2.1
    exact ⟨Obj.rcRange hw, by have := Obj.extent_ge hw; omega⟩

/-- **A call's return over the global invariant**, each of its steps
under its operation's ledger condition (`RunLedgerOK`): a return of `r`
(`CallPost`) leaves the invariant with the caller's references and the
result's (`resultRefs`), and the ledger `L`, the skips `K` before the
call, and the skips the run recorded (`TraceSkips`), each at an
untracked count after the call, where no later drop frees its object
(`UntrackedSkips.not_freed`). -/
theorem CallPost.globalInv {P : CallPolicy} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r : Nat} {obs : CallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : RunLedgerOK G L D (CallState.entry args V rd) obs.states)
    (h : CallPost E G P args V rd obs (.ok (r, V', rd'))) :
    ∃ K₂, TraceSkips (CallState.entry args V rd) obs.states K₂ ∧ UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D := by
  obtain ⟨-, -, t, hrun, rfl, -, hheld, -⟩ := h
  obtain ⟨K₂, hk, ht⟩ := hrun.callGlobal hok h₀
  refine ⟨K₂, hk, ht.skips, ?_⟩
  have := ht.inv; rw [hheld] at this; exact this

/-- **A call's return over the global invariant, from the premise at its
entry** (`CallReads`), whatever its operations: every step meets its
condition (`RunLedgerOK`), and the premise holds at the return, on the
result's reference, for the same roots `G`. -/
theorem CallPost.globalInv_reads {B : Nat → Nat} {G₀ : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {obs : CallObs}
    (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads G B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (h : CallPost E G₀ P args V rd obs (.ok (r, V', rd'))) :
    RunLedgerOK G₀ L D (CallState.entry args V rd) obs.states ∧
      ∃ K₂, TraceSkips (CallState.entry args V rd) obs.states K₂ ∧
        UntrackedSkips V'.heap (K ++ K₂) ∧
        GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D ∧
        CallReads G B L D ⟨V', rd', resultRefs r, [], []⟩ := by
  obtain ⟨-, -, t, hrun, rfl, -, hheld, -⟩ := h
  obtain ⟨hok, K₂, hk, ht, hRt⟩ := hrun.callGlobal_reads hG₀ hG hB hR h₀
  refine ⟨hok, K₂, hk, ht.skips, ?_, hRt.congr rfl hheld.symm⟩
  have := ht.inv; rw [hheld] at this; exact this

/-- An aborted call ends in a state over the global invariant too, with
the call's tokens at the abort and the run's skips. -/
theorem CallPost.globalInv_abort {P : CallPolicy} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {obs : CallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : RunLedgerOK G L D (CallState.entry args V rd) obs.states)
    (h : CallPost E G P args V rd obs .abort) :
    ∃ t K₂, LegalRun E G (CallState.entry args V rd) obs.states t ∧
      TraceSkips (CallState.entry args V rd) obs.states K₂ ∧ CallGlobal ext L D t (K ++ K₂) := by
  obtain ⟨⟨t, hrun⟩, -⟩ := h
  obtain ⟨K₂, hk, ht⟩ := hrun.callGlobal hok h₀
  exact ⟨t, K₂, hrun, hk, ht⟩

/-! ## Sequential calls with marks (SEQMARK)

A sequential call's own `lean_mark_mt`s among its operations
(`CallEvent.Seq`): a mark rewrites the counts it marks, and resets an
over-large one to `LEAN_RC_STICKY`, whose global count the ledger then
corrects by a `reset` entry (`markResetLedger`, `GlobalInv.markMt`).
The resets the call's marks record join the ledger the call started
with: the run's state is `CallGlobal` over `L ++ R`, `R` the call's
resets so far, each at an untracked count (`UntrackedResets`), and the
old layer's steps (`CallStep.callGlobal`) apply to it unchanged, each
under its condition on `L` alone (`StepLedgerOK.resets`). A mark's
condition is `MarkQuiet` (`EventLedgerOK`); from the premise at entry
(`CallReads`) it is derived (`CallGlobal.markQuiet_resets`), as every
operation's is. -/

/-- **Resets at untracked counts** (trusted, docs/TRUST.md): each entry
of `R` is a `reset` correction (`InFlight.reset`, a call's own
`lean_mark_mt`'s, `markResetLedger`) about an object at an untracked
count, which no drop exhausts and every operation keeps untracked. -/
def UntrackedResets (H : LeanHeap) (R : List InFlight) : Prop :=
  ∀ x ∈ R, (∃ c d, x = .reset c d) ∧ ∃ o, H x.target = some o ∧ (rcKind o.1.rc).logical = none

/-- **Each event's ledger condition** along a sequential call's events
from `s` (trusted, docs/TRUST.md): an operation's, `StepLedgerOK` on the
ledger `L` the call started with, at the state where it runs; a mark's
(`lean_mark_mt(w)` from the state `s` it starts at), that every object
it marks, and each object a marked one refers to, is live and not being
deleted, and so is `w` if it is an object (`MarkQuiet`, the premise of
`GlobalInv.markMt`); a ref exchange's (`RefSwapEffect`, either path, on
the ref `x`), that `x` is not being deleted and no entry is from it (no
`stale` edge of its slot nor attributed pending increment of one), so the
slot's owning edge moves to the call and the call's to the slot, every
count untouched (`CallGlobal.refSwap`). Other threads' changes are not
events of a sequential call (`CallEvent.SeqX`). -/
def EventLedgerOK (G : Nat → Prop) (L : List InFlight) (D : List Nat) :
    CallState → List CallEvent → Prop
  | _, [] => True
  | s, .own t :: evs => StepLedgerOK G L D s t ∧ EventLedgerOK G L D t evs
  | _, .env _ _ :: _ => False
  | s, .mark w _ V rd :: evs =>
      (∀ M, MarkSet isUnshared s.view.heap w M → MarkQuiet s.view.heap D w M) ∧
        EventLedgerOK G L D (s.withView V rd) evs
  | _, .refSwap _ x t :: evs =>
      x ∉ D ∧ (∀ e ∈ L, e.src ≠ some x ∧ ∀ b, e ≠ .edgeInc x b) ∧ EventLedgerOK G L D t evs

/-- **A mark's resets** (trusted, docs/TRUST.md), of the objects `M` it
marks in the heap `H` at its start (`markResetLedger`, `GlobalInv.markMt`):
`reset` entries, each about one of `M` whose count it resets
(`markMtResets`), of a nonzero correction, at most one per object. The
correction of a tracked count `n` is exact, `LEAN_RC_STICKY`'s
`0x70000000` less `n`, and every reset tracked count other than
`0x70000000` has one. An overflowed single-threaded count
(`LEAN_RC_STUCK_ST` and below) is untracked (`rawCount`): its
correction is `resetGap`, `0x70000000` less its physical incoming edges
(`edgesFrom`), the references held to it (outside the call and the
call's) and the ledger's existing signed balance for it (`ledgerAt`),
which the global invariant after the mark fixes (`CallGlobal.markMt`,
`IRun.callGlobal`), not the heap alone. -/
def MarkResets (H : LeanHeap) (M : List Nat) (R₁ : List InFlight) : Prop :=
  (∀ x ∈ R₁, ∃ c ∈ M, (H c).any (markMtResets ·.1.rc) = true ∧ ∃ d, d ≠ 0 ∧ x = .reset c d) ∧
    (R₁.map InFlight.target).Nodup ∧
    (∀ c d, InFlight.reset c d ∈ R₁ → ∀ o n, H c = some o → rawCount o.1.rc = some n →
      d = 0x70000000 - (n : Int)) ∧
    ∀ c ∈ M, ∀ o n, H c = some o → markMtResets o.1.rc = true → rawCount o.1.rc = some n →
      (n : Int) ≠ 0x70000000 → InFlight.reset c (0x70000000 - (n : Int)) ∈ R₁

/-- **The entries a sequential call's events record** (trusted,
docs/TRUST.md), from `s`: `R` its marks' resets, in order, and `K` its
operations' skips, in order (`CallStepSkips`, as `TraceSkips`). A
mark's resets are its `MarkResets` over the objects it marks (its
`MarkSet`); a ref exchange records nothing: it changes no count. -/
inductive EventSkips : CallState → List CallEvent → List InFlight → List InFlight → Prop
  | nil (s : CallState) : EventSkips s [] [] []
  | own {s t : CallState} {evs : List CallEvent} {R K₁ K₂ : List InFlight} :
      CallStepSkips s t K₁ → EventSkips t evs R K₂ → EventSkips s (.own t :: evs) R (K₁ ++ K₂)
  | mark {s : CallState} {w : Nat} {reqs : List Nat} {V : AllocView} {rd : ByteReader}
      {evs : List CallEvent} {M : List Nat} {R₁ R K : List InFlight} :
      MarkSet isUnshared s.view.heap w M → MarkResets s.view.heap M R₁ →
      EventSkips (s.withView V rd) evs R K → EventSkips s (.mark w reqs V rd :: evs) (R₁ ++ R) K
  | refSwap {s t : CallState} {k : RefOp} {x : Nat} {evs : List CallEvent} {R K : List InFlight} :
      EventSkips t evs R K → EventSkips s (.refSwap k x t :: evs) R K

/-- **The old layer is the mark-free case**: a sequential observation's
ledger conditions are its events' (`CallObs.toI`). -/
theorem RunLedgerOK.eventLedgerOK {G : Nat → Prop} {L : List InFlight} {D : List Nat} :
    ∀ {s : CallState} {tr : List CallState}, RunLedgerOK G L D s tr →
      EventLedgerOK G L D s (tr.map .own)
  | _, [], _ => trivial
  | _, _ :: _, ⟨h₁, h₂⟩ => ⟨h₁, RunLedgerOK.eventLedgerOK h₂⟩

/-- And conversely: a mark-free run's event conditions are its steps'. -/
theorem EventLedgerOK.runLedgerOK {G : Nat → Prop} {L : List InFlight} {D : List Nat} :
    ∀ {s : CallState} {tr : List CallState}, EventLedgerOK G L D s (tr.map .own) →
      RunLedgerOK G L D s tr
  | _, [], _ => trivial
  | _, _ :: _, ⟨h₁, h₂⟩ => ⟨h₁, EventLedgerOK.runLedgerOK h₂⟩

/-- A mark-free run's skips are its events' entries, with no resets. -/
theorem TraceSkips.eventSkips {s : CallState} {tr : List CallState} {K : List InFlight}
    (h : TraceSkips s tr K) : EventSkips s (tr.map .own) [] K := by
  induction h with
  | nil s => exact .nil s
  | cons h₁ _ ih => exact .own h₁ ih

/-- And conversely: the entries of a run of operations alone are no
resets and its steps' skips. -/
theorem EventSkips.traceSkips_own :
    ∀ {s : CallState} {tr : List CallState} {R K : List InFlight},
      EventSkips s (tr.map .own) R K → R = [] ∧ TraceSkips s tr K
  | _, [], _, _, h => by cases h; exact ⟨rfl, .nil _⟩
  | _, _ :: _, _, _, h => by
    cases h with
    | own h₁ h₂ =>
      obtain ⟨hR, hT⟩ := EventSkips.traceSkips_own h₂
      exact ⟨hR, .cons h₁ hT⟩

theorem UntrackedResets.nil (H : LeanHeap) : UntrackedResets H [] := fun _ h => by cases h

theorem UntrackedResets.append {H : LeanHeap} {R R' : List InFlight} (h : UntrackedResets H R)
    (h' : UntrackedResets H R') : UntrackedResets H (R ++ R') := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- The resets carry over to a heap that keeps every object at an
untracked count at one. -/
theorem UntrackedResets.mono {H H' : LeanHeap} {R : List InFlight} (h : UntrackedResets H R)
    (hk : ∀ c o, H c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H' c = some o' ∧ (rcKind o'.1.rc).logical = none) :
    UntrackedResets H' R := fun x hx => by
  obtain ⟨hs, o, ho, hu⟩ := h x hx
  exact ⟨hs, hk _ o ho hu⟩

theorem UntrackedResets.src {H : LeanHeap} {R : List InFlight} (h : UntrackedResets H R)
    {x : InFlight} (hx : x ∈ R) : x.src = none := by
  obtain ⟨⟨c, d, rfl⟩, -⟩ := h x hx; rfl

theorem UntrackedResets.not_exhausts {H : LeanHeap} {R : List InFlight} (h : UntrackedResets H R)
    {x : InFlight} (hx : x ∈ R) (a : Nat) : ¬ DropExhausts H a x.target := fun hE => by
  obtain ⟨-, o, ho, hu⟩ := h x hx
  have := hE.tracked ho; rw [hu] at this; cases this

/-- The resets add nothing to a drop's ledger condition. -/
theorem UntrackedResets.dropLedgerOK {H : LeanHeap} {R L : List InFlight} (h : UntrackedResets H R)
    {a : Nat} (hL : DropLedgerOK L H a) : DropLedgerOK (L ++ R) H a := fun x hx c hc => by
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx c hc
  · refine ⟨fun e => absurd (e ▸ hc) (h.not_exhausts hx a), ?_⟩
    rw [h.src hx]; simp

/-- Nor to `StaleOnly` of an object at a tracked count. -/
theorem UntrackedResets.staleOnly {H : LeanHeap} {R L : List InFlight} (h : UntrackedResets H R)
    {c : Nat} {o : Obj} (hc : H c = some o) (ht : (rcKind o.1.rc).logical.isSome)
    (hL : StaleOnly L c) : StaleOnly (L ++ R) c := fun x hx hxc => by
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx hxc
  · obtain ⟨-, o', ho', hu⟩ := h x hx
    rw [hxc, hc] at ho'; cases ho'; rw [hu] at ht; cases ht

/-- **An operation's condition on the ledger the call started with is
its condition with the call's resets added**: a reset is about an object
at an untracked count, which no drop exhausts and no write or free at
count 1 touches, and discounts no edge. -/
theorem StepLedgerOK.resets {G : Nat → Prop} {L R : List InFlight} {D : List Nat} {s t : CallState}
    (h : StepLedgerOK G L D s t) (hR : UntrackedResets s.view.heap R) :
    StepLedgerOK G (L ++ R) D s t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun a ha hd ht => hR.dropLedgerOK (h2 a ha hd ht), fun a o ha ho hrc hch => ?_⟩
  obtain ⟨hs, hsrc⟩ := h3 a o ha ho hrc hch
  refine ⟨hR.staleOnly ho (by rw [hrc]; decide) hs, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hsrc x hx
  · rw [hR.src hx]; simp

/-- The call's entries, resets and skips, correct no count at a tracked
count, and are no `stale` entry nor attributed pending increment. -/
theorem UntrackedResets.count_edge {H : LeanHeap} {R K : List InFlight} (hR : UntrackedResets H R)
    (hK : UntrackedSkips H K) (y b : Nat) :
    (R ++ K).count (.stale y b) = 0 ∧ (R ++ K).count (.edgeInc y b) = 0 := by
  have hr : ∀ x ∈ R, (∀ y b, x ≠ .stale y b) ∧ ∀ y b, x ≠ .edgeInc y b := fun x hx => by
    obtain ⟨⟨c, d, rfl⟩, -⟩ := hR x hx
    refine ⟨fun y b e => ?_, fun y b e => ?_⟩ <;> cases e
  rw [List.count_append, List.count_append, (hK.count_edge y b).1, (hK.count_edge y b).2]
  exact ⟨List.count_eq_zero.mpr fun hm => (hr _ hm).1 y b rfl,
    List.count_eq_zero.mpr fun hm => (hr _ hm).2 y b rfl⟩

theorem UntrackedResets.ledgerAt_tracked {H : LeanHeap} {R : List InFlight} (h : UntrackedResets H R)
    {c : Nat} {o : Obj} (hc : H c = some o) (ht : (rcKind o.1.rc).logical.isSome) :
    ledgerAt R c = 0 :=
  ledgerAt_of_target_ne fun x hx e => by
    obtain ⟨-, o', ho', hu⟩ := h x hx
    rw [e, hc] at ho'; cases ho'; rw [hu] at ht; cases ht

theorem UntrackedResets.staleTo {H : LeanHeap} {R : List InFlight} (h : UntrackedResets H R)
    (c : Nat) : staleTo R c = 0 := by
  unfold LeanObjectModel.staleTo
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx; simp [h.src hx]

theorem UntrackedResets.edgeIncTo {H : LeanHeap} {R : List InFlight} (h : UntrackedResets H R)
    (c : Nat) : edgeIncTo R c = 0 := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold LeanObjectModel.edgeIncTo at ih ⊢
    obtain ⟨⟨c', d, rfl⟩, -⟩ := h x List.mem_cons_self
    simpa using ih

/-- **No drop exhausts a kept object** (`Kept.not_exhausts`), in the
global count over the ledger, the call's resets and its skips. -/
theorem Kept.not_exhausts_resets {B held : Nat → Nat} {R K : List InFlight} {H : LeanHeap}
    (h : GlobalCount H held (L ++ (R ++ K)) D) (hR : UntrackedResets H R) (hK : UntrackedSkips H K)
    (hpend : ∀ r b, 0 < L.count (.edgeInc r b) → ∃ o, H r = some o ∧
      L.count (.stale r b) + L.count (.edgeInc r b) ≤ o.2.refs.count b)
    {a : Nat} (hB : ∀ q, B q + (if q = a then 1 else 0) ≤ held q)
    (hno : ∀ y, DropExhausts H a y → ∀ b, L.count (.stale y b) = 0 ∧ L.count (.edgeInc y b) = 0)
    {c : Nat} (hk : Kept B L D H c) : ¬ DropExhausts H a c := by
  have hRe : ∀ y b, R.count (.stale y b) = 0 ∧ R.count (.edgeInc y b) = 0 := fun y b => by
    have := hR.count_edge (UntrackedSkips.nil H) y b
    simpa using this
  have hKe := hK.count_edge
  have main : ∀ {c : Nat}, c ∉ D → ∀ k : Nat, k ≤ 1 → (k = 1 → ∃ y oy, ¬ DropExhausts H a y ∧
      H y = some oy ∧ L.count (.stale y c) + L.count (.edgeInc y c) < oy.2.refs.count c) →
      1 ≤ keptBalance B L c + k → ¬ DropExhausts H a c := by
    intro c hcD k hk1 hlend hbal hE
    obtain ⟨o, ho⟩ : ∃ o, H c = some o := by
      cases hE with
      | mk _ ho _ _ _ _ => exact ⟨_, ho⟩
    have ht := hE.tracked ho
    have e1 : ledgerAt (L ++ (R ++ K)) c = ledgerAt L c := by
      rw [ledgerAt_append, ledgerAt_append, hR.ledgerAt_tracked ho ht, hK.ledgerAt_tracked ho ht]
      omega
    have e2 : staleTo (L ++ (R ++ K)) c = staleTo L c := by
      have h1 := hR.staleTo c
      have h2 := hK.staleTo c
      unfold LeanObjectModel.staleTo at h1 h2 ⊢
      rw [List.filter_append, List.filter_append, List.length_append, List.length_append, h1, h2]
      rfl
    have e3 : edgeIncTo (L ++ (R ++ K)) c = edgeIncTo L c := by
      rw [edgeIncTo_append, edgeIncTo_append, hR.edgeIncTo c, hK.edgeIncTo c]
      rfl
    refine h.not_exhausts (fun r b hp => ?_) hcD (fun y hy => ?_) hk1 (fun e => ?_) ?_ hE
    · simp only [List.count_append, (hRe r b).2, (hKe r b).2, Nat.add_zero] at hp
      obtain ⟨o, ho, hle⟩ := hpend r b hp
      refine ⟨o, ho, ?_⟩
      simp only [List.count_append, (hRe r b).1, (hRe r b).2, (hKe r b).1, (hKe r b).2, Nat.add_zero]
      omega
    · simp only [List.count_append, (hRe y c).1, (hRe y c).2, (hKe y c).1, (hKe y c).2, Nat.add_zero]
      exact ⟨by simpa using (hno y hy c).1, by simpa using (hno y hy c).2⟩
    · obtain ⟨y, oy, hy, hoy, hlt⟩ := hlend e
      refine ⟨y, oy, hy, hoy, ?_⟩
      simp only [List.count_append, (hRe y c).1, (hRe y c).2, (hKe y c).1, (hKe y c).2, Nat.add_zero]
      omega
    · have hl := ledgerAt_eq_counts (L ++ (R ++ K)) c
      unfold acquiring at hl
      have hb := hB c
      unfold keptBalance at hbal
      rw [e1, e2, e3] at hl
      by_cases e : c = a
      · subst e; simp only [ite_true] at hb ⊢; omega
      · simp only [e, ite_false] at hb ⊢; omega
  induction hk with
  | root hcD hb => exact main hcD 0 (by omega) (fun e => absurd e (by omega)) (by omega)
  | untracked ho hu => exact fun hE => by have := hE.tracked ho; rw [hu] at this; cases this
  | @edge y _ oy _ hoy hlt hcD hb ih =>
    exact main hcD 1 (Nat.le_refl _) (fun _ => ⟨y, oy, ih, hoy, hlt⟩) (by omega)

/-- **A kept object stays kept with the call's resets in the ledger**: a
reset is about an object at an untracked count, kept as such; elsewhere
the balance and the edges' discounts are as they were. -/
theorem Kept.resets {B : Nat → Nat} {H : LeanHeap} {Rs : List InFlight} (hR : UntrackedResets H Rs)
    {c : Nat} (hk : Kept B L D H c) : Kept B (L ++ Rs) D H c := by
  have hcnt : ∀ y a, (L ++ Rs).count (.stale y a) = L.count (.stale y a) ∧
      (L ++ Rs).count (.edgeInc y a) = L.count (.edgeInc y a) := fun y a => by
    have := hR.count_edge (UntrackedSkips.nil H) y a
    simp only [List.append_nil] at this
    rw [List.count_append, List.count_append, this.1, this.2]; exact ⟨rfl, rfl⟩
  have hbal : ∀ a, (∀ x ∈ Rs, x.target ≠ a) → keptBalance B (L ++ Rs) a = keptBalance B L a :=
    fun a ha => by
      unfold keptBalance
      have h1 := hR.staleTo a
      have h2 := hR.edgeIncTo a
      have h3 : staleTo (L ++ Rs) a = staleTo L a := by
        unfold LeanObjectModel.staleTo at h1 ⊢
        rw [List.filter_append, List.length_append, h1]; rfl
      rw [ledgerAt_append, ledgerAt_of_target_ne ha, h3, edgeIncTo_append, h2]; simp
  have hcase : ∀ a, (∃ x ∈ Rs, x.target = a) → Kept B (L ++ Rs) D H a := fun a ⟨x, hx, e⟩ => by
    obtain ⟨-, o, ho, hu⟩ := hR x hx
    rw [e] at ho; exact .untracked ho hu
  induction hk with
  | @root a hcD hb =>
    by_cases ha : ∃ x ∈ Rs, x.target = a
    · exact hcase a ha
    · exact .root hcD (by rw [hbal a fun x hx e => ha ⟨x, hx, e⟩]; exact hb)
  | untracked ho hu => exact .untracked ho hu
  | @edge y a oy _ hoy hlt hcD hb ih =>
    by_cases ha : ∃ x ∈ Rs, x.target = a
    · exact hcase a ha
    · exact .edge ih hoy (by rw [(hcnt y a).1, (hcnt y a).2]; exact hlt) hcD
        (by rw [hbal a fun x hx e => ha ⟨x, hx, e⟩]; exact hb)

/-- **The premise holds with the call's resets in the ledger**
(`CallReads`): a reset discounts no edge, is no attributed pending
increment, and is about an object at an untracked count; what was kept
is kept (`Kept.resets`). A call's return composes with the old layer's
results over the ledger with its resets (`L ++ R`). -/
theorem CallReads.resets {B : Nat → Nat} {Rs : List InFlight} (hR : CallReads G B L D s)
    (hRs : UntrackedResets s.view.heap Rs) : CallReads G B (L ++ Rs) D s := by
  have hcnt : ∀ y a, (L ++ Rs).count (.stale y a) = L.count (.stale y a) ∧
      (L ++ Rs).count (.edgeInc y a) = L.count (.edgeInc y a) := fun y a => by
    have := hRs.count_edge (UntrackedSkips.nil _) y a
    simp only [List.append_nil] at this
    rw [List.count_append, List.count_append, this.1, this.2]; exact ⟨rfl, rfl⟩
  refine ⟨fun x hx c hc => ?_, fun r b hp => ?_, fun x hx c hc ht o ho htr => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hR.cleanSource x hx c hc
    · obtain ⟨⟨c', d, rfl⟩, -⟩ := hRs _ hx
      exact ⟨by simp [InFlight.src], fun b e => by cases e⟩
  · rw [(hcnt r b).2] at hp
    obtain ⟨o, ho, hle⟩ := hR.edgeBacked r b hp
    exact ⟨o, ho, by rw [(hcnt r b).1, (hcnt r b).2]; exact hle⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact (hR.target x hx c hc ht o ho htr).imp id (Kept.resets hRs)
    · obtain ⟨-, o', ho', hu⟩ := hRs x hx
      rw [ht, ho] at ho'; cases ho'; rw [hu] at htr; cases htr

/-! ## Resets as skips

The old layer's ledger promise (`CallGlobal ext L D s (K ++ K₂)`, some
skips at untracked counts) asks no particular entries: a reset at an
untracked count with a raw count is, for the count, `|d|` skips of the
same object (`skippedDrop`, weight `1`, or `skippedInc`, weight `-1`),
and one at a count with no raw count corrects no count at all
(`rawCount`). So the invariant over the ledger with a call's resets is
the invariant over one with skips in their place. -/

/-- **A call's resets, padded as skips**: a list of skips at untracked
counts, each about an object a reset is about, of the resets' ledger on
every object with a raw count. -/
theorem UntrackedResets.pad {H : LeanHeap} : ∀ {R : List InFlight}, UntrackedResets H R →
    ∃ K, UntrackedSkips H K ∧
      (∀ a o n, H a = some o → rawCount o.1.rc = some n → ledgerAt K a = ledgerAt R a) ∧
      ∀ x ∈ K, ∃ y ∈ R, x.target = y.target
  | [], _ => ⟨[], UntrackedSkips.nil _, fun _ _ _ _ _ => rfl, fun _ h => by cases h⟩
  | x :: R, hR => by
    obtain ⟨K, hK, hbal, htgt⟩ := UntrackedResets.pad (R := R) fun y hy => hR y (List.mem_cons_of_mem _ hy)
    obtain ⟨⟨c, d, rfl⟩, o, ho, hu⟩ := hR _ List.mem_cons_self
    have ho : H c = some o := ho
    have htl : ∀ z ∈ K, ∃ y ∈ InFlight.reset c d :: R, z.target = y.target := fun z hz => by
      obtain ⟨y, hy, e⟩ := htgt z hz; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
    by_cases hr : (rawCount o.1.rc).isSome
    · let Y : List InFlight := if 0 ≤ d then List.replicate d.toNat (.skippedDrop c)
        else List.replicate (-d).toNat (.skippedInc c)
      have hY : ∀ z ∈ Y, z = .skippedDrop c ∨ z = .skippedInc c := fun z hz => by
        simp only [Y] at hz
        split at hz
        · exact .inl (List.eq_of_mem_replicate hz)
        · exact .inr (List.eq_of_mem_replicate hz)
      refine ⟨Y ++ K, UntrackedSkips.append (fun z hz => ?_) hK, fun a o' n ho' hn => ?_,
        fun z hz => ?_⟩
      · rcases hY z hz with rfl | rfl
        · exact ⟨⟨c, .inr rfl⟩, o, ho, hu, hr⟩
        · exact ⟨⟨c, .inl rfl⟩, o, ho, hu, hr⟩
      · rw [ledgerAt_append, ledgerAt_cons, hbal a o' n ho' hn]
        have hYa : ledgerAt Y a = if c = a then d else 0 := by
          simp only [Y]
          split
          · rw [ledgerAt_replicate]
            by_cases e : c = a <;> simp [InFlight.target, InFlight.weight, e] <;> omega
          · rw [ledgerAt_replicate]
            by_cases e : c = a <;> simp [InFlight.target, InFlight.weight, e] <;> omega
        rw [hYa]; by_cases e : c = a <;> simp [e, InFlight.target, InFlight.weight]
      · rcases List.mem_append.mp hz with hz | hz
        · exact ⟨.reset c d, List.mem_cons_self, by rcases hY z hz with rfl | rfl <;> rfl⟩
        · exact htl z hz
    · refine ⟨K, hK, fun a o' n ho' hn => ?_, htl⟩
      rw [ledgerAt_cons, hbal a o' n ho' hn]
      by_cases e : c = a
      · subst e; rw [ho] at ho'; cases ho'; rw [hn] at hr; simp at hr
      · simp [InFlight.target, e]

/-- **The global count with a call's resets is the count with skips in
their place** (`UntrackedResets.pad`): the same count on every object
with a raw count, and no `stale` entry or entry about an object being
deleted or freed added (a reset is about an object neither, the
count's `Unreferenced`). -/
theorem GlobalCount.pad_resets {H : LeanHeap} {held : Nat → Nat} {L R K K' : List InFlight}
    {D : List Nat} (h : GlobalCount H held (L ++ (R ++ K)) D) (hR : UntrackedResets H R)
    (hK' : UntrackedSkips H K')
    (hbal : ∀ a o n, H a = some o → rawCount o.1.rc = some n → ledgerAt K' a = ledgerAt R a)
    (htgt : ∀ x ∈ K', ∃ y ∈ R, x.target = y.target) :
    GlobalCount H held (L ++ (K' ++ K)) D := by
  obtain ⟨S, hS, hc, hnd, hDl, hU0, hst⟩ := h
  have hcnt : ∀ y b, (L ++ (K' ++ K)).count (.stale y b) = (L ++ (R ++ K)).count (.stale y b) :=
    fun y b => by
      have h1 := (hK'.count_edge y b).1
      have h2 := (hR.count_edge (UntrackedSkips.nil H) y b).1
      simp only [List.append_nil] at h2
      simp only [List.count_append, h1, h2]
  refine ⟨S, hS, fun a o n ho haD hn => ?_, hnd, hDl, fun c hc => ?_, fun y b => by
    rw [hcnt]; exact hst y b⟩
  · have := hc a o n ho haD hn
    rw [ledgerAt_append, ledgerAt_append] at this ⊢
    rw [hbal a o n ho hn]; exact this
  · have hU := hU0 c hc
    refine hU.of_ledger rfl (fun x hx hxc => ?_) (fun src => hcnt src c)
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.mem_append_left _ hx)
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, e⟩ := htgt x hx
      have hs := hU.2.1 y (List.mem_append_right _ (List.mem_append_left _ hy)) (e ▸ hxc)
      obtain ⟨⟨c', d, rfl⟩, -⟩ := hR y hy
      simp [InFlight.src] at hs
    · exact .inl (List.mem_append_right _ (List.mem_append_right _ hx))

/-- **A state over the invariant with a call's resets is over it with
skips in their place**: the old layer's promise (`CallGlobal ext L`,
some skips at untracked counts appended). -/
theorem CallGlobal.pad_resets {ext : Nat → Nat} {L R K : List InFlight} {D : List Nat}
    {s : CallState} (h : CallGlobal ext (L ++ R) D s K) (hR : UntrackedResets s.view.heap R) :
    ∃ K', UntrackedSkips s.view.heap K' ∧ CallGlobal ext L D s (K ++ K') := by
  obtain ⟨K', hK', hbal, htgt⟩ := hR.pad
  have hc : GlobalCount s.view.heap (fun q => ext q + s.held q) (L ++ (R ++ K)) D := by
    have := h.inv.1; rwa [List.append_assoc] at this
  have hc' := hc.pad_resets hR hK' hbal htgt
  have hp : (L ++ (K' ++ K)).Perm (L ++ (K ++ K')) := List.Perm.append_left _ List.perm_append_comm
  exact ⟨K', hK', { h with inv := ⟨hc'.perm hp, h.inv.2⟩, skips := h.skips.append hK' }⟩

/-- **A kept object is kept on the ledger without the call's resets**:
a reset is about an object at an untracked count, kept as such;
elsewhere the balance and the edges' discounts are as they were (the
converse of `Kept.resets`). -/
theorem Kept.of_resets {B : Nat → Nat} {L : List InFlight} {D : List Nat} {H : LeanHeap}
    {Rs : List InFlight} (hR : UntrackedResets H Rs)
    {c : Nat} (hk : Kept B (L ++ Rs) D H c) : Kept B L D H c := by
  have hcnt : ∀ y a, (L ++ Rs).count (.stale y a) = L.count (.stale y a) ∧
      (L ++ Rs).count (.edgeInc y a) = L.count (.edgeInc y a) := fun y a => by
    have := hR.count_edge (UntrackedSkips.nil H) y a
    simp only [List.append_nil] at this
    rw [List.count_append, List.count_append, this.1, this.2]; exact ⟨rfl, rfl⟩
  have hbal : ∀ a, (∀ x ∈ Rs, x.target ≠ a) → keptBalance B (L ++ Rs) a = keptBalance B L a :=
    fun a ha => by
      unfold keptBalance
      have h1 := hR.staleTo a
      have h2 := hR.edgeIncTo a
      have h3 : staleTo (L ++ Rs) a = staleTo L a := by
        unfold LeanObjectModel.staleTo at h1 ⊢
        rw [List.filter_append, List.length_append, h1]; rfl
      rw [ledgerAt_append, ledgerAt_of_target_ne ha, h3, edgeIncTo_append, h2]; simp
  have hcase : ∀ a, (∃ x ∈ Rs, x.target = a) → Kept B L D H a := fun a ⟨x, hx, e⟩ => by
    obtain ⟨-, o, ho, hu⟩ := hR x hx
    rw [e] at ho; exact .untracked ho hu
  induction hk with
  | @root a hcD hb =>
    by_cases ha : ∃ x ∈ Rs, x.target = a
    · exact hcase a ha
    · exact .root hcD (by rw [← hbal a fun x hx e => ha ⟨x, hx, e⟩]; exact hb)
  | untracked ho hu => exact .untracked ho hu
  | @edge y a oy _ hoy hlt hcD hb ih =>
    by_cases ha : ∃ x ∈ Rs, x.target = a
    · exact hcase a ha
    · exact .edge ih hoy (by rw [← (hcnt y a).1, ← (hcnt y a).2]; exact hlt) hcD
        (by rw [← hbal a fun x hx e => ha ⟨x, hx, e⟩]; exact hb)

/-- **The premise on the ledger without the call's resets** (the
converse of `CallReads.resets`): a reset discounts no edge and is no
attributed pending increment, and what is kept with it is kept without
(`Kept.of_resets`). -/
theorem CallReads.of_resets {G : Nat → Prop} {B : Nat → Nat} {L : List InFlight} {D : List Nat}
    {s : CallState} {Rs : List InFlight} (hR : CallReads G B (L ++ Rs) D s)
    (hRs : UntrackedResets s.view.heap Rs) : CallReads G B L D s := by
  have hcnt : ∀ y a, (L ++ Rs).count (.stale y a) = L.count (.stale y a) ∧
      (L ++ Rs).count (.edgeInc y a) = L.count (.edgeInc y a) := fun y a => by
    have := hRs.count_edge (UntrackedSkips.nil _) y a
    simp only [List.append_nil] at this
    rw [List.count_append, List.count_append, this.1, this.2]; exact ⟨rfl, rfl⟩
  refine ⟨fun x hx c hc => hR.cleanSource x (List.mem_append_left _ hx) c hc,
    fun r b hp => ?_, fun x hx c hc ht o ho htr => ?_⟩
  · obtain ⟨o, ho, hle⟩ := hR.edgeBacked r b (by rw [(hcnt r b).2]; exact hp)
    exact ⟨o, ho, by rw [← (hcnt r b).1, ← (hcnt r b).2]; exact hle⟩
  · exact (hR.target x (List.mem_append_left _ hx) c hc ht o ho htr).imp id (Kept.of_resets hRs)

section Resets

variable {R : List InFlight}

/-- The global count of a state with resets, its ledger regrouped. -/
theorem CallGlobal.count_resets (h : CallGlobal ext (L ++ R) D s K) :
    GlobalCount s.view.heap (fun q => ext q + s.held q) (L ++ (R ++ K)) D := by
  have := h.inv.1; rwa [List.append_assoc] at this

/-- **What the call reads has no entry from it, and is neither being
deleted nor freed**: an edge from an object the call reads to one being
deleted, or to an address without an object, is a `stale` entry
(`Unreferenced`, the global count's condition on `D` and on addresses
without an object, `GlobalCount.unref`), and none is from an object the
call reads: not of the ledger the call started with (`CallReads`), nor
of its resets or skips, which discount no edge. A root is held, by the
call or (a global) outside it, and an unreferenced object is held by no
thread. -/
theorem CallGlobal.reads_live_resets {B : Nat → Nat} (h : CallGlobal ext (L ++ R) D s K)
    (hRs : UntrackedResets s.view.heap R) (hG : ∀ g, G g → 0 < ext g) (hR : CallReads G B L D s)
    {a : Nat} (ha : s.Reads G a) : a ∉ D ∧ (s.view.heap a).isSome := by
  have hU : a ∈ D ∨ s.view.heap a = none → False := fun hD => by
    induction ha with
    | root hr =>
      have := (h.count_resets.unref hD).1
      simp only at this
      rcases hr with hr | hr
      · omega
      · have := hG _ hr; omega
    | @edge b c ob hb hob hm ih =>
      have k := (h.count_resets.unref hD).2.2 b ob hob
      have hpos := List.count_pos_iff.mpr hm
      rw [k] at hpos
      rcases List.mem_append.mp (List.count_pos_iff.mp hpos) with hx | hx
      · exact (hR.cleanSource _ hx b hb).1 rfl
      · rcases List.mem_append.mp hx with hx | hx
        · have := hRs.src hx; simp [InFlight.src] at this
        · have := h.skips.src hx; simp [InFlight.src] at this
  refine ⟨fun hD => hU (.inl hD), ?_⟩
  cases e : s.view.heap a with
  | none => exact (hU (.inr e)).elim
  | some _ => rfl

/-- No drop of a reference the call holds exhausts a kept object. -/
theorem CallGlobal.kept_not_exhausts_resets {B : Nat → Nat} (h : CallGlobal ext (L ++ R) D s K)
    (hRs : UntrackedResets s.view.heap R) (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s)
    {a c : Nat} (ha : 0 < s.held a) (hk : Kept B L D s.view.heap c) : ¬ DropExhausts s.view.heap a c :=
  Kept.not_exhausts_resets h.count_resets hRs h.skips hR.edgeBacked
    (fun q => by
      have := hB q
      split
      · next e => subst e; omega
      · omega)
    (fun y hy b => hR.noFrom (Reachable.mono_roots (fun q e => .inl (by subst e; exact ha))
      hy.reachable) b) hk

theorem CallGlobal.premise_not_exhausts_resets {B : Nat → Nat} (h : CallGlobal ext (L ++ R) D s K)
    (hRs : UntrackedResets s.view.heap R) (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s)
    {a c : Nat} (ha : 0 < s.held a)
    (hc : Kept B L D s.view.heap c ∨ ∃ b, 0 < L.count (.edgeInc c b)) :
    ¬ DropExhausts s.view.heap a c := fun hE => hc.elim
  (fun hc => h.kept_not_exhausts_resets hRs hB hR ha hc hE)
  (fun ⟨b, hp⟩ => (hR.cleanSource _ (List.count_pos_iff.mp hp) c
    (Reachable.mono_roots (fun q e => .inl (by subst e; exact ha)) hE.reachable)).2 b rfl)

/-- **Every operation's ledger condition follows from the premise**
(`CallGlobal.stepLedgerOK`), with the call's resets in the ledger. -/
theorem CallGlobal.stepLedgerOK_resets {B : Nat → Nat} {G₀ : Nat → Prop} {t : CallState}
    (h : CallGlobal ext (L ++ R) D s K) (hRs : UntrackedResets s.view.heap R)
    (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s) : StepLedgerOK G₀ L D s t := by
  refine ⟨fun _ _ hr _ _ => (h.reads_live_resets hRs hG hR
      (Reachable.mono_roots (fun q hq => hq.imp id (hG₀ q)) hr)).1,
    fun a ha _ _ => ?_, fun a o ha ho h1 _ => ?_⟩
  · intro x hx c hE
    have hc : s.Reads G c :=
      Reachable.mono_roots (fun q e => .inl (by subst e; exact ha)) hE.reachable
    refine ⟨fun e => ?_, (hR.cleanSource x hx c hc).1⟩
    by_cases hcD : c ∈ D
    · exact (h.count_resets.unref (.inl hcD)).2.1 x (List.mem_append_left _ hx) e
    obtain ⟨o, ho⟩ : ∃ o, s.view.heap c = some o := by
      cases hE with
      | mk _ ho _ _ _ _ => exact ⟨_, ho⟩
    rcases hR.target x hx c hc e o ho (hE.tracked ho) with hs | hk
    · exact hs
    · exact absurd hE (h.kept_not_exhausts_resets hRs hB hR ha hk)
  · have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
    refine ⟨fun x hx e => ?_, fun x hx => (hR.cleanSource x hx a (.root (.inl ha))).1⟩
    rcases hR.target x hx a (.root (.inl ha)) e o ho hta with hs | hk
    · exact hs
    · exact absurd (DropExhausts.of_rc_one ho h1) (h.kept_not_exhausts_resets hRs hB hR ha hk)

/-- **A mark's condition follows from the premise** (`MarkQuiet`): what
it marks it reads, from a root it holds, and what the call reads is live
and not being deleted (`CallGlobal.reads_live_resets`), and so is each
object a read object refers to, itself read. A mark of a tagged scalar
marks nothing. -/
theorem CallGlobal.markQuiet_resets {B : Nat → Nat} (h : CallGlobal ext (L ++ R) D s K)
    (hRs : UntrackedResets s.view.heap R) (hG : ∀ g, G g → 0 < ext g) (hR : CallReads G B L D s)
    {w : Nat} (hw : ¬ IsScalar w → 0 < s.held w)
    (hsc : IsScalar w → ∀ M, MarkSet isUnshared s.view.heap w M → ∀ c ∈ M, False) :
    ∀ M, MarkSet isUnshared s.view.heap w M → MarkQuiet s.view.heap D w M := by
  intro M hM
  by_cases hs : IsScalar w
  · exact ⟨fun hn => absurd hs hn, fun c hc => (hsc hs M hM c hc).elim⟩
  have hread : ∀ c, MarkReach isUnshared s.view.heap w c → s.Reads G c := by
    intro c hc
    induction hc with
    | root _ _ => exact .root (.inl (hw hs))
    | child _ ha hb _ _ ih => exact .edge ih ha hb
  have hlive := fun {a} (ha : s.Reads G a) => h.reads_live_resets hRs hG hR ha
  refine ⟨fun _ => ⟨(hlive (.root (.inl (hw hs)))).2, (hlive (.root (.inl (hw hs)))).1⟩,
    fun c hc => ⟨(hlive (hread c (hM.sound c hc))).1, fun o ho b hb => ?_⟩⟩
  have hbr : s.Reads G b := .edge (hread c (hM.sound c hc)) ho hb
  exact ⟨(hlive hbr).2, (hlive hbr).1⟩

/-- A mark that leaves the view as it was marks nothing: every count it
marks it would rewrite to a shared one. -/
theorem MarkMtResult.nil_of_same {w : Nat} {V : AllocView} {rd rd' : ByteReader}
    (hm : MarkMtResult w V rd (.ret V rd')) :
    ∀ M, MarkSet isUnshared V.heap w M → ∀ c ∈ M, False := by
  obtain ⟨M₀, hM₀, hW, -⟩ := hm
  intro M hM c hc
  have hc₀ : c ∈ M₀ := (hM.mem_iff hM₀ c).mp hc
  obtain ⟨o, ho, hu⟩ := hM₀.live hc₀
  have hH : V.heap.markRc M₀ markMtRc c = V.heap c := by
    have := congrArg (fun V : AllocView => V.heap c) hW
    simp only at this; exact this.symm
  rw [LeanHeap.markRc_of_mem hc₀ ho, ho] at hH
  simp only [Option.some.injEq] at hH
  have hrc := congrArg (fun o : Obj => o.1.rc) hH
  simp only at hrc
  have := isUnshared_markMtRc hu
  rw [hrc] at this; rw [hu] at this; cases this

/-- A mark's resets are about distinct objects. -/
theorem markResetLedger_map_target {H : LeanHeap} {S : List Nat} {held : Nat → Nat}
    {L : List InFlight} (M : List Nat) :
    (markResetLedger H S held L M).map InFlight.target =
      M.filter fun c => (H c).any (markMtResets ·.1.rc) && decide (resetGap H S held L c ≠ 0) := by
  induction M with
  | nil => rfl
  | cons c M ih =>
    simp only [markResetLedger] at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    by_cases hc : (H c).any (markMtResets ·.1.rc) = true ∧ resetGap H S held L c ≠ 0
    · simp only [hc, ne_eq, not_false_eq_true, and_self, ite_true, List.map_cons, InFlight.target,
        decide_true, Bool.and_true]
      rw [ih]
    · have hc' : ((H c).any (markMtResets ·.1.rc) && decide (resetGap H S held L c ≠ 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not]
        by_cases h1 : (H c).any (markMtResets ·.1.rc) = true
        · exact .inr (Classical.byContradiction fun h2 => hc ⟨h1, h2⟩)
        · exact .inl (by simpa using h1)
      simp only [hc, ite_false, hc', Bool.false_eq_true]
      exact ih

theorem markResetLedger_nodup_target {H : LeanHeap} {S : List Nat} {held : Nat → Nat}
    {L : List InFlight} {M : List Nat} (hnd : M.Nodup) :
    ((markResetLedger H S held L M).map InFlight.target).Nodup := by
  rw [markResetLedger_map_target]; exact hnd.filter _

/-- **`lean_mark_mt`'s writes keep the global count**, of any objects
`N` it writes (each once, live at an unshared count, not being deleted),
its return's (`MarkSet`) or a failure's (`MarkFails`): each count it
does not reset reads as before, and each it resets is corrected by its
`reset` entry (`markResetLedger`, as `GlobalInv.markMtInv`). -/
theorem GlobalCount.markMtWrites {H : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S) {N : List Nat}
    (hnd : N.Nodup) (hlive : ∀ c ∈ N, ∃ o, H c = some o ∧ isUnshared o.1.rc = true)
    (hD : ∀ c ∈ N, c ∉ D) :
    GlobalCount (H.markRc N markMtRc) held (L ++ markResetLedger H S held L N) D := by
  refine h.markRc_ledger hS (fun x hx => ?_) fun c hc hcD o n ho hn => ?_
  · obtain ⟨htM, hsrc⟩ := markResetLedger_target hx
    obtain ⟨o, ho, -⟩ := hlive _ htM
    exact ⟨htM, hD _ htM, by simp [LeanHeap.Live, ho], hsrc⟩
  · obtain ⟨o₀, h₀, hu⟩ := hlive c hc
    rw [ho] at h₀; cases h₀
    rw [ledgerAt_markResetLedger hnd]
    cases hres : markMtResets o.1.rc
    · obtain ⟨h1, h2⟩ := markMtRc_not_resets hu hres
      rw [(markMtRc_logical h1 h2).2.2.2] at hn
      simp only [ho, Option.any_some, hres, Bool.false_eq_true, and_false, ite_false]
      rw [h.count_eq hS ho hcD hn]; omega
    · rw [markMtRc_of_resets hres, rawCount_rcSticky] at hn
      cases hn
      simp only [ho, Option.any_some, hres, hc, and_self, ite_true, resetGap]
      omega

/-- **`lean_mark_mt`'s writes keep the call's state over the global
invariant**, of any objects `N` (each once, live at an unshared count,
not being deleted), its return's or a failure's: its resets
(`markResetLedger`, over a support of the heap, its `MarkResets`) join
the ledger, each at an untracked count after it; the call's tokens and
blocks are kept, and so are its skips, at counts it does not write. -/
theorem CallGlobal.markWrites (h : CallGlobal ext L D s K) {N : List Nat} {V : AllocView}
    {rd : ByteReader} (hnd : N.Nodup)
    (hlive : ∀ c ∈ N, ∃ o, s.view.heap c = some o ∧ isUnshared o.1.rc = true)
    (hD : ∀ c ∈ N, c ∉ D) (hW : MarkWrites N markMtRc s.view s.bytes V rd) :
    ∃ R₁, MarkResets s.view.heap N R₁ ∧
      CallGlobal ext (L ++ R₁) D (s.withView V rd) K ∧ UntrackedResets V.heap R₁ := by
  obtain ⟨S, hS, -⟩ := h.inv.1
  have hheap : V.heap = s.view.heap.markRc N markMtRc := by rw [hW.1]
  have hpend : V.pending = s.view.pending := by rw [hW.1]
  have hblocks : V.blocks = s.view.blocks := by rw [hW.1]
  have hG : GlobalInv V (fun q => ext q + s.held q)
      ((L ++ K) ++ markResetLedger s.view.heap S (fun q => ext q + s.held q) (L ++ K) N) D :=
    ⟨by rw [hheap]; exact h.inv.1.markMtWrites hS hnd hlive hD, by rw [hblocks]; exact h.inv.2⟩
  have hR₁ : UntrackedResets V.heap
      (markResetLedger s.view.heap S (fun q => ext q + s.held q) (L ++ K) N) := fun x hx => by
    obtain ⟨c, hc, hr, -, rfl⟩ := markResetLedger_mem hx
    obtain ⟨o, ho, -⟩ := hlive c hc
    rw [ho] at hr
    simp only [Option.any_some] at hr
    refine ⟨⟨c, _, rfl⟩, _, by rw [hheap]; exact LeanHeap.markRc_of_mem hc ho, ?_⟩
    simp only
    rw [markMtRc_of_resets hr]; exact rcKind_rcSticky_logical
  have hgap : ∀ c ∈ N, ∀ o n, s.view.heap c = some o → rawCount o.1.rc = some n →
      resetGap s.view.heap S (fun q => ext q + s.held q) (L ++ K) c = 0x70000000 - (n : Int) :=
    fun c hc o n ho hn => by
      have := h.inv.1.count_eq hS ho (hD c hc) hn
      simp only [resetGap]; omega
  refine ⟨markResetLedger s.view.heap S (fun q => ext q + s.held q) (L ++ K) N,
    ⟨fun x hx => ?_, markResetLedger_nodup_target hnd, fun c d hx o n ho hn => ?_,
      fun c hc o n ho hr hn hne => ?_⟩,
    ⟨?_, ?_, fun c o' hc => ?_, ?_, h.raw_pos, ?_, h.raw_nodup, ?_, h.resv_nodup, h.resv_raw⟩, hR₁⟩
  · obtain ⟨c, hc, hr, hne, rfl⟩ := markResetLedger_mem hx
    exact ⟨c, hc, hr, _, hne, rfl⟩
  · obtain ⟨c', hc', -, -, he⟩ := markResetLedger_mem hx
    cases he
    exact hgap c hc' o n ho hn
  · refine List.mem_filterMap.mpr ⟨c, hc, ?_⟩
    simp only [ho, Option.any_some, hr, hgap c hc o n ho hn]
    split
    · rfl
    · next hc' => exact absurd ⟨trivial, by omega⟩ hc'
  · have hp : ((L ++ K) ++ markResetLedger s.view.heap S (fun q => ext q + s.held q) (L ++ K) N).Perm
        ((L ++ markResetLedger s.view.heap S (fun q => ext q + s.held q) (L ++ K) N) ++ K) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left L List.perm_append_comm
    exact ⟨hG.1.perm hp, hG.2⟩
  · refine h.skips.mono fun c o hc hu hr => ?_
    by_cases hcM : c ∈ N
    · obtain ⟨o₀, h₀, hu₀⟩ := hlive c hcM
      rw [hc] at h₀; cases h₀
      cases hres : markMtResets o.1.rc
      · obtain ⟨h1, h2⟩ := markMtRc_not_resets hu₀ hres
        have := (markMtRc_logical h1 h2).2.2.1
        rw [hu] at this; cases this
      · refine ⟨_, show V.heap c = _ by rw [hheap]; exact LeanHeap.markRc_of_mem hcM hc, ?_, ?_⟩ <;>
          simp only [markMtRc_of_resets hres]
        · exact rcKind_rcSticky_logical
        · rw [rawCount_rcSticky]; rfl
    · exact ⟨o, show V.heap c = _ by rw [hheap, LeanHeap.markRc_of_not_mem hcM]; exact hc, hu, hr⟩
  · simp only [CallState.withView] at hc
    rw [hheap] at hc
    obtain ⟨o, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some hc
    obtain ⟨o₁, h1, he⟩ := LeanHeap.markRc_extent hc
    rw [h0] at h1; cases h1
    refine ⟨?_, by rw [he]; exact (h.objs c o h0).2⟩
    rw [hrc]; split
    · exact markMtRc_range (h.objs c o h0).1
    · exact (h.objs c o h0).1
  · intro b hb; simp only [CallState.withView]; rw [hpend]; exact h.raw_pending b hb
  · intro b hb; simp only [CallState.withView]; rw [hheap]
    exact LeanHeap.markRc_none.mpr (h.raw_free b hb)
  · intro b hb; simp only [CallState.withView]; rw [hpend]; exact h.resv_pending b hb

/-- **A mark keeps the call's state over the global invariant**, under
its condition (`MarkQuiet`): `CallGlobal.markWrites` of what it marks,
a `MarkSet`. -/
theorem CallGlobal.markMt (h : CallGlobal ext L D s K) {w : Nat} {V : AllocView} {rd : ByteReader}
    (hm : MarkMtResult w s.view s.bytes (.ret V rd))
    (hq : ∀ M, MarkSet isUnshared s.view.heap w M → MarkQuiet s.view.heap D w M) :
    ∃ M R₁, MarkSet isUnshared s.view.heap w M ∧ MarkResets s.view.heap M R₁ ∧
      CallGlobal ext (L ++ R₁) D (s.withView V rd) K ∧ UntrackedResets V.heap R₁ := by
  obtain ⟨M, hM, hW⟩ := hm
  obtain ⟨R₁, h₁⟩ := h.markWrites hM.nodup (fun c hc => hM.live hc)
    (fun c hc => ((hq M hM).2 c hc).1) hW
  exact ⟨M, R₁, hM, h₁⟩

/-- A failing walk of `lean_mark_mt` starts at an object: from a tagged
scalar the walk pops it and stops, requesting nothing. -/
theorem MarkFails.not_scalar {P : Int → Bool} {f : Int → Int} {H : LeanHeap} {w k : Nat}
    {t : MarkWalk} (h : MarkFails P f H w k t) : ¬ IsScalar w := by
  intro hw
  obtain ⟨s, hr, hst, hlt, hle⟩ := h
  have hstart : ∀ u, MarkStep P f (.start H w) u → u.todo = [] ∧ u.reqs = [] := by
    intro u hu
    cases hu with
    | skip he _ => simp only [MarkWalk.start, List.cons.injEq] at he; exact ⟨he.2.symm, rfl⟩
    | mark he hx _ _ => simp only [MarkWalk.start, List.cons.injEq] at he; exact absurd (he.1 ▸ hw) hx
  cases hr with
  | refl =>
    have := (hstart t hst).2
    rw [this] at hle; simp only [List.length_nil] at hle; omega
  | step h1 hr' =>
    have ht := (hstart _ h1).1
    cases hr' with
    | refl => exact hst.todo_ne ht
    | step h2 _ => exact h2.todo_ne ht

/-- What a failing walk of `lean_mark_mt` has written: distinct objects
it reaches (`MarkReach`), each written once. -/
theorem MarkFails.done {H : LeanHeap} {w k : Nat} {t : MarkWalk}
    (h : MarkFails isUnshared markMtRc H w k t) :
    t.done.Nodup ∧ ∀ c ∈ t.done, MarkReach isUnshared H w c := by
  have hw : IsScalar w → H w = none := fun hs => (h.not_scalar hs).elim
  obtain ⟨s, hr, hst, -⟩ := h
  obtain ⟨-, hnd, hreach⟩ := MarkRun.heap_eq (fun _ hu => isUnshared_markMtRc hu) hw (hr.snoc hst)
  exact ⟨hnd, hreach⟩

/-- `lean_mark_mt`'s writes keep every object at an untracked count at
one. -/
theorem MarkWrites.untracked {N : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : MarkWrites N markMtRc V rd V' rd') :
    ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  intro c o hc hu
  rw [hW.1]
  by_cases hcM : c ∈ N
  · exact ⟨_, LeanHeap.markRc_of_mem hcM hc, markMtRc_untracked hu⟩
  · exact ⟨o, (LeanHeap.markRc_of_not_mem hcM).trans hc, hu⟩

/-- **A failed mark leaves the call's state over the global invariant**
(`lean_mark_mt`'s failure, `MarkMtResult.failed`), under its condition:
what the walk wrote before the refused request (`MarkFails`) is not
being deleted. Those are distinct objects at unshared counts
(`MarkFails.done`), so `CallGlobal.markWrites` applies to them. -/
theorem CallGlobal.markFailed_of (h : CallGlobal ext (L ++ R) D s K)
    (hRs : UntrackedResets s.view.heap R) {w k : Nat} {V : AllocView} {rd : ByteReader}
    (hq : ∀ tw, MarkFails isUnshared markMtRc s.view.heap w k tw → ∀ c ∈ tw.done, c ∉ D)
    (hm : MarkMtResult w s.view s.bytes (.failed k V rd)) :
    ∃ N R₁, (∃ tw, MarkFails isUnshared markMtRc s.view.heap w k tw ∧ tw.done = N) ∧
      MarkResets s.view.heap N R₁ ∧ CallGlobal ext ((L ++ R) ++ R₁) D (s.withView V rd) K ∧
      UntrackedResets V.heap (R ++ R₁) := by
  obtain ⟨tw, hf, hW⟩ := hm
  obtain ⟨hnd, hreach⟩ := hf.done
  obtain ⟨R₁, hR₁, h₁, hU₁⟩ := h.markWrites hnd (fun c hc => (hreach c hc).live) (hq tw hf) hW
  exact ⟨tw.done, R₁, ⟨tw, hf, rfl⟩, hR₁, h₁, (hRs.mono hW.untracked).append hU₁⟩

/-- A failed mark's condition follows from the premise at the mark
(`CallReads`) and a root the call holds: what the walk wrote it reads,
and what the call reads is not being deleted
(`CallGlobal.reads_live_resets`). -/
theorem CallGlobal.markFailedOK {B : Nat → Nat} (h : CallGlobal ext (L ++ R) D s K)
    (hRs : UntrackedResets s.view.heap R) (hG : ∀ g, G g → 0 < ext g) (hR : CallReads G B L D s)
    {w k : Nat} (hw : IsScalar w ∨ 0 < s.held w) :
    ∀ tw, MarkFails isUnshared markMtRc s.view.heap w k tw → ∀ c ∈ tw.done, c ∉ D := by
  intro tw hf c hc
  have hheld := hw.resolve_left hf.not_scalar
  have hread : ∀ c, MarkReach isUnshared s.view.heap w c → s.Reads G c := by
    intro c hc
    induction hc with
    | root _ _ => exact .root (.inl hheld)
    | child _ ha hb _ _ ih => exact .edge ih ha hb
  exact (h.reads_live_resets hRs hG hR (hread c (hf.done.2 c hc))).1

/-- `CallGlobal.markFailed_of` from the premise at the mark
(`CallGlobal.markFailedOK`). -/
theorem CallGlobal.markFailed {B : Nat → Nat} (h : CallGlobal ext (L ++ R) D s K)
    (hRs : UntrackedResets s.view.heap R) (hG : ∀ g, G g → 0 < ext g) (hR : CallReads G B L D s)
    {w k : Nat} {V : AllocView} {rd : ByteReader} (hw : IsScalar w ∨ 0 < s.held w)
    (hm : MarkMtResult w s.view s.bytes (.failed k V rd)) :
    ∃ N R₁, (∃ tw, MarkFails isUnshared markMtRc s.view.heap w k tw ∧ tw.done = N) ∧
      MarkResets s.view.heap N R₁ ∧ CallGlobal ext ((L ++ R) ++ R₁) D (s.withView V rd) K ∧
      UntrackedResets V.heap (R ++ R₁) :=
  h.markFailed_of hRs (h.markFailedOK hRs hG hR hw) hm

/-- A mark reads what the state before it read, and keeps every object
at an untracked count at one. -/
theorem StepBack.markMt {w : Nat} {V : AllocView} {rd : ByteReader}
    (hm : MarkMtResult w s.view s.bytes (.ret V rd)) : StepBack G s (s.withView V rd) := by
  obtain ⟨M, -, hV, -⟩ := hm
  have hsh : ∀ c, SameShape (s.withView V rd).view.heap s.view.heap c := fun c => by
    simp only [CallState.withView]; rw [hV]; exact (LeanHeap.markRc_sameShape c).symm
  refine ⟨fun c hc => .inl (Reachable.of_shape (fun c _ => hsh c) hc), fun c o hc hu => ?_⟩
  simp only [CallState.withView]; rw [hV]
  by_cases hcM : c ∈ M
  · exact ⟨_, LeanHeap.markRc_of_mem hcM hc, markMtRc_untracked hu⟩
  · exact ⟨o, (LeanHeap.markRc_of_not_mem hcM).trans hc, hu⟩

/-- A mark keeps every object with its body. -/
theorem MarkMtResult.keeps {w : Nat} {V : AllocView} {rd : ByteReader}
    (hm : MarkMtResult w s.view s.bytes (.ret V rd)) :
    ∀ c o, s.view.heap c = some o → ∃ o', V.heap c = some o' ∧ o'.2 = o.2 := by
  obtain ⟨M, -, hV, -⟩ := hm
  intro c o hc
  rw [hV]
  by_cases hcM : c ∈ M
  · exact ⟨_, LeanHeap.markRc_of_mem hcM hc, rfl⟩
  · exact ⟨o, (LeanHeap.markRc_of_not_mem hcM).trans hc, rfl⟩

/-- **A sequential run of events keeps the call's state over the global
invariant**, each event under its condition (`EventLedgerOK`): each
operation by `CallStep.callGlobal` over the ledger and the resets so far
(its condition with them, `StepLedgerOK.resets`), each mark by
`CallGlobal.markMt`. The ledger at the last state is the one it
started with, the resets before and the run's (`EventSkips`), each at an
untracked count; its skips follow the skips before. -/
theorem IRun.callGlobal {s t : CallState} {evs : List CallEvent} (hr : IRun E G s evs t) :
    ∀ {R K : List InFlight}, CallEvent.Seq s evs → EventLedgerOK G L D s evs →
      CallGlobal ext (L ++ R) D s K → UntrackedResets s.view.heap R →
      ∃ R₂ K₂, EventSkips s evs R₂ K₂ ∧ CallGlobal ext (L ++ (R ++ R₂)) D t (K ++ K₂) ∧
        UntrackedResets t.view.heap (R ++ R₂) := by
  induction hr with
  | nil s => exact fun _ _ h hR => ⟨[], [], .nil s, by simpa using h, by simpa using hR⟩
  | own hs _ ih =>
    intro R K hseq hok h hR
    obtain ⟨hok₁, hok₂⟩ := hok
    obtain ⟨K₁, hk₁, h₁, hb⟩ := hs.callGlobal (G := G) (fun _ h => h) (hok₁.resets hR) h
    obtain ⟨R₂, K₂, hk₂, h₂, hR₂⟩ := ih hseq hok₂ h₁ (hR.mono hb.2)
    exact ⟨R₂, K₁ ++ K₂, .own hk₁ hk₂, by rwa [List.append_assoc] at h₂, hR₂⟩
  | env _ _ => exact fun h _ _ _ => h.elim
  | mark _ _ _ _ _ _ ih =>
    intro R K hseq hok h hR
    obtain ⟨hm, hseq'⟩ := hseq
    obtain ⟨hq, hok₂⟩ := hok
    obtain ⟨M, R₁, hM, hR₁, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    obtain ⟨R₂, K₂, hk₂, h₂, hR₂⟩ := ih hseq' hok₂ h₁
      ((hR.mono (StepBack.markMt (G := G) hm).2).append hU₁)
    refine ⟨R₁ ++ R₂, K₂, .mark hM hR₁ hk₂, ?_, ?_⟩
    · rwa [List.append_assoc] at h₂
    · rwa [List.append_assoc] at hR₂
  | refSwap _ _ _ => exact fun h _ _ _ => h.elim

/-- **From the premise at entry** (`CallReads`), whatever the call's
operations and marks (`LegalRun.callGlobal_reads`): every event meets its
condition (`EventLedgerOK`), a mark's derived as an operation's is
(`CallGlobal.markQuiet_resets`), and the premise holds at the last state. -/
theorem IRun.callGlobal_reads {B : Nat → Nat} {G₀ : Nat → Prop} {s t : CallState}
    {evs : List CallEvent}
    (hr : IRun E G₀ s evs t) (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) :
    ∀ {R K : List InFlight}, CallEvent.Seq s evs → CallReads G B L D s →
      CallGlobal ext (L ++ R) D s K → UntrackedResets s.view.heap R →
      EventLedgerOK G₀ L D s evs ∧
        ∃ R₂ K₂, EventSkips s evs R₂ K₂ ∧ CallGlobal ext (L ++ (R ++ R₂)) D t (K ++ K₂) ∧
          UntrackedResets t.view.heap (R ++ R₂) ∧ CallReads G B L D t := by
  induction hr with
  | nil s =>
    exact fun _ hRd h hR => ⟨trivial, [], [], .nil s, by simpa using h, by simpa using hR, hRd⟩
  | @own s₁ t₁ u₁ evs₁ hs _ ih =>
    intro R K hseq hRd h hR
    have hok₁ : StepLedgerOK G₀ L D s₁ t₁ := h.stepLedgerOK_resets hR hG₀ hG hB hRd
    obtain ⟨K₁, hk₁, h₁, hb⟩ := hs.callGlobal hG₀ (hok₁.resets hR) h
    have hRd₁ := hRd.next_gen h.count_resets hb fun c o hc ho =>
      hs.keeps h c o ho fun _ ha => h.premise_not_exhausts_resets hR hB hRd ha hc
    obtain ⟨hok₂, R₂, K₂, hk₂, h₂, hR₂, hRd₂⟩ := ih hseq hRd₁ h₁ (hR.mono hb.2)
    exact ⟨⟨hok₁, hok₂⟩, R₂, K₁ ++ K₂, .own hk₁ hk₂, by rwa [List.append_assoc] at h₂, hR₂, hRd₂⟩
  | env _ _ => exact fun h _ _ _ => h.elim
  | mark hw _ _ hsame _ _ ih =>
    intro R K hseq hRd h hR
    obtain ⟨hm, hseq'⟩ := hseq
    have hq := h.markQuiet_resets hR hG hRd (fun hs => hw.resolve_left hs) fun hs => by
      obtain ⟨hV, hrd⟩ := hsame (.inl hs)
      subst hV hrd
      exact MarkMtResult.nil_of_same hm
    obtain ⟨M, R₁, hM, hR₁, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    have hb := StepBack.markMt (G := G) hm
    have hRd₁ := hRd.next_gen h.count_resets hb fun c o _ ho => MarkMtResult.keeps hm c o ho
    obtain ⟨hok₂, R₂, K₂, hk₂, h₂, hR₂, hRd₂⟩ := ih hseq' hRd₁ h₁ ((hR.mono hb.2).append hU₁)
    refine ⟨⟨hq, hok₂⟩, R₁ ++ R₂, K₂, .mark hM hR₁ hk₂, ?_, ?_, hRd₂⟩
    · rwa [List.append_assoc] at h₂
    · rwa [List.append_assoc] at hR₂
  | refSwap _ _ _ => exact fun h _ _ _ => h.elim

/-- **A sequential call's return over the global invariant**, its marks
among its operations, each event under its condition (`CallPost.globalInv`):
the invariant with the caller's references and the result's, and the
ledger `L`, the run's resets, the skips before the call and the run's. -/
theorem SCallPost.globalInv {P : CallPolicy} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : EventLedgerOK G L D (CallState.entry args V rd) io.events)
    (h : SCallPost E G P args V rd io (.ok (r, V', rd'))) :
    ∃ R₂ K₂, EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      UntrackedResets V'.heap R₂ ∧ UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (R₂ ++ (K ++ K₂))) D := by
  obtain ⟨⟨-, -, t, hrun, rfl, -, hheld, -⟩, hseq, -⟩ := h
  obtain ⟨R₂, K₂, hk, ht, hR⟩ := hrun.callGlobal hseq hok (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hR
  refine ⟨R₂, K₂, hk, hR, ht.skips, ?_⟩
  have := ht.inv; rw [hheld, List.append_assoc] at this; exact this

/-- **And from the premise at entry** (`CallPost.globalInv_reads`),
whatever the call's operations and marks. -/
theorem SCallPost.globalInv_reads {B : Nat → Nat} {G₀ : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads G B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (h : SCallPost E G₀ P args V rd io (.ok (r, V', rd'))) :
    EventLedgerOK G₀ L D (CallState.entry args V rd) io.events ∧
      ∃ R₂ K₂, EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
        UntrackedResets V'.heap R₂ ∧ UntrackedSkips V'.heap (K ++ K₂) ∧
        GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (R₂ ++ (K ++ K₂))) D ∧
        CallReads G B L D ⟨V', rd', resultRefs r, [], []⟩ := by
  obtain ⟨⟨-, -, t, hrun, rfl, -, hheld, -⟩, hseq, -⟩ := h
  obtain ⟨hok, R₂, K₂, hk, ht, hRs, hRt⟩ :=
    hrun.callGlobal_reads hG₀ hG hB hseq hR (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hRs
  refine ⟨hok, R₂, K₂, hk, hRs, ht.skips, ?_, hRt.congr rfl hheld.symm⟩
  have := ht.inv; rw [hheld, List.append_assoc] at this; exact this

/-- An aborted sequential call's events end in a state over the global
invariant too (`CallPost.globalInv_abort`), with the call's tokens at
the abort, the run's resets and its skips. That state is the one the
events reach: a failed mark's own writes, before its refused request,
come after it (`SCallPost.globalInv_markFailed`). -/
theorem SCallPost.globalInv_abort {P : CallPolicy} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {io : ICallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : EventLedgerOK G L D (CallState.entry args V rd) io.events)
    (h : SCallPost E G P args V rd io .abort) :
    ∃ t R₂ K₂, IRun E G (CallState.entry args V rd) io.events t ∧
      EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      CallGlobal ext (L ++ R₂) D t (K ++ K₂) ∧ UntrackedResets t.view.heap R₂ := by
  obtain ⟨⟨t, hrun, -⟩, hseq, -⟩ := h
  obtain ⟨R₂, K₂, hk, ht, hR⟩ := hrun.callGlobal hseq hok (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hR
  exact ⟨t, R₂, K₂, hrun, hk, ht, hR⟩

/-- **A sequential call ending in a failed mark leaves a state over the
global invariant** at the failure, each event under its condition
(`EventLedgerOK`) and the failing walk under its own
(`CallGlobal.markFailed_of`: what it wrote is not being deleted), at the
state the events reach: the view and bytes of the failure
(`ICallEnd.markFailed`), the counts the failing walk wrote included,
with the ledger `L`, the run's resets and the failed mark's
(`MarkResets`, of what it wrote), the skips before the call and the
run's, and the call's tokens at the failure. -/
theorem SCallPost.globalInv_markFailed_of {P : CallPolicy} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {io : ICallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : EventLedgerOK G L D (CallState.entry args V rd) io.events)
    (h : SCallPost E G P args V rd io .abort) {w : Nat} {prior : List Nat} {n : Nat}
    {Vf : AllocView} {rdf : ByteReader} (he : io.ending = some (.markFailed w prior n Vf rdf))
    (hq : ∀ tw, MarkFails isUnshared markMtRc
      (CallEvent.after (CallState.entry args V rd) io.events).view.heap w (prior.length + 1) tw →
        ∀ c ∈ tw.done, c ∉ D) :
    ∃ t R₂ K₂ N R₃, IRun E G (CallState.entry args V rd) io.events t ∧
      EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      (∃ tw, MarkFails isUnshared markMtRc t.view.heap w (prior.length + 1) tw ∧ tw.done = N) ∧
      MarkResets t.view.heap N R₃ ∧
      CallGlobal ext (L ++ (R₂ ++ R₃)) D (t.withView Vf rdf) (K ++ K₂) ∧
      UntrackedResets Vf.heap (R₂ ++ R₃) := by
  obtain ⟨⟨t, hrun, e, he', -⟩, hseq, hend⟩ := h
  rw [he] at he'; cases he'
  have hm := hend _ he
  rw [hrun.after] at hm hq
  obtain ⟨R₂, K₂, hk, ht, hRs⟩ := hrun.callGlobal hseq hok (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hRs
  obtain ⟨N, R₃, hN, hR₃, h₃, hU₃⟩ := ht.markFailed_of hRs hq hm
  rw [List.append_assoc] at h₃
  exact ⟨t, R₂, K₂, N, R₃, hrun, hk, hN, hR₃, h₃, hU₃⟩

/-- **And from the premise at entry** (`CallReads`,
`SCallPost.globalInv_markFailed_of`): the failing walk's condition is
derived (`CallGlobal.markFailedOK`), as each event's is. -/
theorem SCallPost.globalInv_markFailed {B : Nat → Nat} {G₀ : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V : AllocView} {rd : ByteReader} {io : ICallObs}
    (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads G B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (h : SCallPost E G₀ P args V rd io .abort) {w : Nat} {prior : List Nat} {n : Nat}
    {Vf : AllocView} {rdf : ByteReader} (he : io.ending = some (.markFailed w prior n Vf rdf)) :
    ∃ t R₂ K₂ N R₃, IRun E G₀ (CallState.entry args V rd) io.events t ∧
      EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      (∃ tw, MarkFails isUnshared markMtRc t.view.heap w (prior.length + 1) tw ∧ tw.done = N) ∧
      MarkResets t.view.heap N R₃ ∧
      CallGlobal ext (L ++ (R₂ ++ R₃)) D (t.withView Vf rdf) (K ++ K₂) ∧
      UntrackedResets Vf.heap (R₂ ++ R₃) := by
  obtain ⟨⟨t, hrun, e, he', hP⟩, hseq, hend⟩ := h
  rw [he] at he'; cases he'
  have hm := hend _ he
  rw [hrun.after] at hm
  obtain ⟨-, R₂, K₂, hk, ht, hRs, hRt⟩ :=
    hrun.callGlobal_reads hG₀ hG hB hseq hR (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hRs
  obtain ⟨N, R₃, hN, hR₃, h₃, hU₃⟩ := ht.markFailed hRs hG hRt hP.1 hm
  rw [List.append_assoc] at h₃
  exact ⟨t, R₂, K₂, N, R₃, hrun, hk, hN, hR₃, h₃, hU₃⟩

end Resets

/-! ## Sequential calls with ref exchanges (REFST)

A sequential call's own exchanges of a reference (`CallEvent.SeqX`,
`RefSwapEffect`, either path) among its operations and marks. An
exchange changes no count: the ref's owning edge to its old word moves
to the call, and the call's reference to the new word to the slot
(`CallGlobal.refSwap`), under its condition (`EventLedgerOK`: the ref
not being deleted, no entry from it). Its effect on the premise at entry
(`CallReads`) is a cut, not a count: a kept path through the ref's slot
ends at it, so the premise carries over only where each exchange keeps
every kept target kept (`RefSwapKeepsKept`, `IRun.callGlobal_readsX`). -/

section Exchanges

variable {R : List InFlight}

/-- **An exchange keeps kept every kept target of an entry without a
source** at a tracked count (`CallReads.next_kept`'s `hkt` at it): the
cut it makes in the slot ends no kept path a target of the ledger needs. -/
def RefSwapKeepsKept (B : Nat → Nat) (L : List InFlight) (D : List Nat)
    (s : CallState) (_ : RefOp) (_ : Nat) (t : CallState) : Prop :=
  ∀ e ∈ L, e.src = none → ∀ o, s.view.heap e.target = some o → (rcKind o.1.rc).logical.isSome →
    Kept B L D s.view.heap e.target → Kept B L D t.view.heap e.target

/-- **An exchange that takes no edge out of its ref keeps every kept
object kept** (`RefSwapKeepsKept`'s sufficient condition): when the ref's
new body has at least its old body's edges to each object, every path
keeping an object is still there, the ref's header being unchanged. -/
theorem RefSwapEffect.keepsKept_of_refs {B : Nat → Nat} {L : List InFlight} {D : List Nat}
    {k : RefOp} {x : Nat} {t : CallState} (he : RefSwapEffect A G k s x t)
    (hle : ∀ o, s.view.heap x = some o → ∀ o', t.view.heap x = some o' →
      ∀ a, o.2.refs.count a ≤ o'.2.refs.count a) :
    RefSwapKeepsKept B L D s k x t := by
  intro _ _ _ _ _ _ hk
  obtain ⟨o, size, v, v', rd', -, hx, -, -, -, -, -, -, rfl⟩ := he
  have hH' : ∀ c, s.view.heap.set x (o.1, .sealed .ref size [v']) c =
      if c = x then some (o.1, .sealed .ref size [v']) else s.view.heap c := fun _ => rfl
  refine Kept.transport_refs (fun c oc _ hc => ?_) (fun c oc hc hl => ?_) hk
  · by_cases hcx : c = x
    · subst hcx
      have ht : ({ s.view with heap := s.view.heap.set c (o.1, .sealed .ref size [v']) } :
          AllocView).heap c = some (o.1, .sealed .ref size [v']) := by simp [hH']
      exact ⟨_, ht, hle oc hc _ ht⟩
    · exact ⟨oc, by simp [hH', hcx]; exact hc, fun _ => Nat.le_refl _⟩
  · by_cases hcx : c = x
    · subst hcx
      rw [hx] at hc; cases hc
      have ht : ({ s.view with heap := s.view.heap.set c (o.1, .sealed .ref size [v']) } :
          AllocView).heap c = some (o.1, .sealed .ref size [v']) := by simp [hH']
      exact ⟨_, ht, hl⟩
    · exact ⟨oc, by simp [hH', hcx]; exact hc, hl⟩

/-- **An exchange out of a slot holding no reference keeps every kept
object kept** (`RefSwapEffect.keepsKept_of_refs`): a scalar's or the
empty slot's, a scalar-for-scalar swap or a put into an empty slot, at
any ledger. -/
theorem RefSwapEffect.keepsKept_of_nil {B : Nat → Nat} {L : List InFlight} {D : List Nat}
    {k : RefOp} {x : Nat} {t : CallState} (he : RefSwapEffect A G k s x t)
    (hnil : ∀ o, s.view.heap x = some o → o.2.refs = []) :
    RefSwapKeepsKept B L D s k x t :=
  he.keepsKept_of_refs fun o ho _ _ a => by rw [hnil o ho]; exact Nat.zero_le _

/-- An exchange is of a ref the call reads. -/
theorem RefSwapEffect.reads {k : RefOp} {x : Nat} {t : CallState} (he : RefSwapEffect A G k s x t) :
    s.Reads G x := by
  obtain ⟨-, -, -, -, -, hx, -⟩ := he; exact hx

/-- **A ref exchange keeps the call's state over the global invariant**,
the ref not being deleted and no entry from it (`EventLedgerOK`'s
exchange clause): the ref's edge to the old word moves to the call and
the call's reference to the new word to the slot, so every count is its
references, held and ledger still; no count, header or extent changes;
and what the state after it reads, the state before it read (the old
word through the ref's slot). -/
theorem CallGlobal.refSwap {L' : List InFlight} {G' : Nat → Prop} (h : CallGlobal ext L' D s K)
    {k : RefOp} {x : Nat} {t : CallState} (he : RefSwapEffect A G k s x t) (hxD : x ∉ D)
    (hsrc : ∀ e ∈ L', e.src ≠ some x) (hG' : ∀ g, G g → G' g) :
    CallGlobal ext L' D t K ∧ StepBack G' s t := by
  obtain ⟨⟨hdr, body⟩, size, v, v', rd', hx, ho, hb, -, -, hheld, -, -, rfl⟩ := he
  simp only at hb; subst hb
  have hx' : s.Reads G' x := Reachable.mono_roots (fun q hq => hq.imp id (hG' q)) hx
  have hsrcK : ∀ e ∈ L' ++ K, e.src ≠ some x := fun e hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact hsrc e hm
    · rw [h.skips.src hm]; simp
  have hst0 : ∀ c, (L' ++ K).count (.stale x c) = 0 := fun c =>
    List.count_eq_zero_of_not_mem fun hm => hsrcK _ hm rfl
  have hB := h.inv.1.setBody ho (.sealed .ref size [v'])
    (held' := fun q => ext q + (s.held q + (ObjBody.sealed .ref size [v]).refs.count q -
      (ObjBody.sealed .ref size [v']).refs.count q)) (L' := L' ++ K)
    (fun c => by have := hheld c; push_cast; omega)
    (fun c _ hU => by
      have h0 : ext c + s.held c = 0 := hU.1
      have k := hU.2.2 x _ ho
      rw [hst0] at k
      have := hheld c
      simp only at k ⊢
      exact ⟨by omega, by omega, fun x hx _ => .inl hx, fun _ => trivial⟩)
    (fun src c => by
      by_cases e : src = x
      · subst e; rw [hst0]; exact Nat.zero_le _
      · simp only [LeanHeap.set, e, ite_false]; exact h.inv.1.stale_le src c)
  refine ⟨⟨⟨hB, h.inv.2⟩, h.skips.mono fun c o hc hu hr => ?_, fun c o₂ hc => ?_, h.raw_pending,
    h.raw_pos, fun b hb => ?_, h.raw_nodup, h.resv_pending, h.resv_nodup, h.resv_raw⟩,
    fun c hc => ?_, fun c o hc hu => ?_⟩
  · by_cases e : c = x
    · subst e; rw [ho] at hc; cases hc
      exact ⟨(hdr, .sealed .ref size [v']), by simp [LeanHeap.set], hu, hr⟩
    · exact ⟨o, by simp only [LeanHeap.set, e, ite_false]; exact hc, hu, hr⟩
  · by_cases e : c = x
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
      have := h.objs _ _ ho; exact this
    · simp only [LeanHeap.set, e, ite_false] at hc; exact h.objs c o₂ hc
  · have e : b.1 ≠ x := fun e => by have := h.raw_free b hb; rw [e, ho] at this; cases this
    show (if b.1 = x then some _ else s.view.heap b.1) = none
    simp only [e, ite_false]; exact h.raw_free b hb
  · refine Reachable.back_fresh (fun q hq => ?_) (fun b ob' c hb hob' hm => ?_) hc
    · rcases hq with hq | hq
      · by_cases hq' : 0 < s.held q
        · exact .inl (.root (.inl hq'))
        · simp only at hq
          exact .inl (.edge hx' ho (List.count_pos_iff.mp
            (show 0 < List.count q (ObjBody.sealed .ref size [v]).refs by omega)))
      · exact .inl (.root (.inr hq))
    · by_cases e : b = x
      · subst e
        simp only [LeanHeap.set, ite_true, Option.some.injEq] at hob'; subst hob'
        have := hheld c
        have := List.count_pos_iff.mpr (show c ∈ (ObjBody.sealed .ref size [v']).refs from hm)
        exact .inl (.root (.inl (by omega)))
      · simp only [LeanHeap.set, e, ite_false] at hob'
        rcases hb with hb | hb
        · exact .inl (.edge hb hob' hm)
        · rw [hb] at hob'; cases hob'
  · by_cases e : c = x
    · subst e; rw [ho] at hc; cases hc
      exact ⟨(hdr, .sealed .ref size [v']), by simp [LeanHeap.set], hu⟩
    · exact ⟨o, by simp only [LeanHeap.set, e, ite_false]; exact hc, hu⟩

/-- **The premise carries over an exchange** (`CallReads`) that keeps
every kept target kept (`RefSwapKeepsKept`): no attributed pending
increment is from the ref (`EventLedgerOK`'s exchange clause), so every
source of one keeps its body. -/
theorem CallReads.refSwap {B held : Nat → Nat} {K' : List InFlight} {G₀ : Nat → Prop}
    (hG : GlobalCount s.view.heap held (L ++ K') D) (hR : CallReads G B L D s) {k : RefOp} {x : Nat}
    {t : CallState} (he : RefSwapEffect A G₀ k s x t) (hb : StepBack G s t)
    (hinc : ∀ e ∈ L, ∀ b, e ≠ .edgeInc x b) (hkk : RefSwapKeepsKept B L D s k x t) :
    CallReads G B L D t := by
  refine hR.next_kept hG hb hkk fun c o b hp ho => ?_
  have e : c ≠ x := fun e => by subst e; exact hinc _ (List.count_pos_iff.mp hp) b rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := he
  exact ⟨o, by simp only [LeanHeap.set, e, ite_false]; exact ho, rfl⟩

/-- **The ledger-free part of `CallGlobal`**: every object's count in
`m_rc`'s range and its extent positive, and the raw and reserved blocks
as `CallGlobal` has them. Every operation, mark and exchange keeps it
whatever the ledger (`CallStep.fresh`), with every object at an
untracked count. -/
structure CallFresh (s : CallState) : Prop where
  objs : ∀ c o, s.view.heap c = some o → RcRange o.1.rc ∧ 0 < o.extent
  raw_pending : ∀ b ∈ s.raw, b ∈ s.view.pending
  raw_pos : ∀ b ∈ s.raw, 0 < b.2
  raw_free : ∀ b ∈ s.raw, s.view.heap b.1 = none
  raw_nodup : (s.raw.map (·.1)).Nodup
  resv_pending : ∀ b ∈ s.resv, b ∈ s.view.pending
  resv_nodup : s.resv.Nodup
  resv_raw : ∀ b ∈ s.resv, b ∉ s.raw

theorem CallGlobal.fresh {L' : List InFlight} (h : CallGlobal ext L' D s K) : CallFresh s :=
  ⟨h.objs, h.raw_pending, h.raw_pos, h.raw_free, h.raw_nodup, h.resv_pending, h.resv_nodup,
    h.resv_raw⟩

/-- **Every operation keeps the ledger-free part of the call's state**,
whatever the ledger, and every object at an untracked count at one: a
retain's count stays untracked (`setRc_incRefN_keep`), a drop leaves it
(`DecRef.keep_untracked`), a write or a free is of an object at count
1, and a publication at an address with no object. -/
theorem CallStep.fresh {t : CallState} (hs : CallStep E G s t) (h : CallFresh s) :
    CallFresh t ∧ ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  cases hs with
  | @retain a n V' rd' _ _ hi =>
    obtain ⟨o, ho, rfl, -, -⟩ := hi
    have hra := (h.objs a o ho).1
    refine ⟨⟨fun c o' hc => ?_, h.raw_pending, h.raw_pos,
      fun b hb => LeanHeap.setRc_none.mpr (h.raw_free b hb), h.raw_nodup, h.resv_pending,
      h.resv_nodup, h.resv_raw⟩, setRc_incRefN_keep (n := n) ho hra⟩
    obtain ⟨o₀, h₀, -, he, hne⟩ := setRc_some hc
    refine ⟨?_, he ▸ (h.objs c o₀ h₀).2⟩
    by_cases e : c = a
    · subst e
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
      subst hc
      exact incRefN_range n hra
    · rw [hne e]; exact (h.objs c o₀ h₀).1
  | drop _ _ hd =>
    have hp := hd.pending
    refine ⟨⟨fun c o' hc => ?_, fun b hb => by simp only [hp]; exact h.raw_pending b hb, h.raw_pos,
      fun b hb => hd.none (h.raw_free b hb), h.raw_nodup,
      fun b hb => by simp only [hp]; exact h.resv_pending b hb, h.resv_nodup, h.resv_raw⟩,
      fun c o hc hu => ⟨o, hd.keep_untracked hc hu, hu⟩⟩
    obtain ⟨o, ho, -, he, k, hk⟩ := hd.back hc
    exact ⟨decN_range (h.objs c o ho).1 hk, he ▸ (h.objs c o ho).2⟩
  | @alloc n p V' rd' _ _ _ ha =>
    obtain ⟨hn, -, -, hap, rfl, -⟩ := ha
    refine ⟨⟨h.objs, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, ?_,
      fun b hb => List.mem_cons_of_mem _ (h.resv_pending b hb), h.resv_nodup, fun b hb hm => ?_⟩,
      fun c o hc hu => ⟨o, hc, hu⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.raw_pending b hb)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hn
      · exact h.raw_pos b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · show s.view.heap p = none
        cases hp : s.view.heap p with
        | none => rfl
        | some o =>
          have := hap.1 _ o hp; have := (h.objs _ o hp).2; omega
      · exact h.raw_free b hb
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, h.raw_nodup⟩
      obtain ⟨b, hb, hb1⟩ := List.mem_map.mp hm
      have := hap.2.1 b (h.raw_pending b hb); have := h.raw_pos b hb
      simp only at hb1 this; omega
    · rcases List.mem_cons.mp hm with rfl | hm
      · have := hap.2.1 _ (h.resv_pending _ hb); omega
      · exact h.resv_raw b hb hm
  | init => exact ⟨⟨h.objs, h.raw_pending, h.raw_pos, h.raw_free, h.raw_nodup, h.resv_pending,
      h.resv_nodup, h.resv_raw⟩, fun c o hc hu => ⟨o, hc, hu⟩⟩
  | @publish p o hraw _ h1 =>
    have hp : s.view.heap p = none := h.raw_free _ hraw
    have hnd := nodup_of_fst h.raw_nodup
    refine ⟨⟨fun c o' hc => ?_, fun b hb => ?_, fun b hb => h.raw_pos b (List.mem_of_mem_erase hb),
      fun b hb => ?_, List.Nodup.sublist (List.erase_sublist.map _) h.raw_nodup, fun b hb => ?_,
      h.resv_nodup, fun b hb hm => h.resv_raw b hb (List.mem_of_mem_erase hm)⟩,
      fun c oc hc hu => ?_⟩
    · by_cases e : c = p
      · subst e
        simp only [AllocView.publish, ite_true, Option.some.injEq] at hc; subst hc
        exact ⟨by rw [h1]; exact ⟨by decide, by decide⟩, h.raw_pos _ hraw⟩
      · simp only [AllocView.publish, e, ite_false] at hc; exact h.objs c o' hc
    · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
      exact (List.mem_erase_of_ne hne).mpr (h.raw_pending b hb)
    · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
      have e : b.1 ≠ p := fun e => hne (nodup_fst_inj h.raw_nodup hb hraw e)
      show (if b.1 = p then some o else s.view.heap b.1) = none
      simp only [e, ite_false]; exact h.raw_free b hb
    · have hne : b ≠ (p, o.extent) := fun e => h.resv_raw b hb (e ▸ hraw)
      exact (List.mem_erase_of_ne hne).mpr (h.resv_pending b hb)
    · have e : c ≠ p := fun e => by rw [e, hp] at hc; cases hc
      exact ⟨oc, by simp only [AllocView.publish, e, ite_false]; exact hc, hu⟩
  | @write a o o' rd' _ ho h1 h1' hext =>
    have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
    refine ⟨⟨fun c o₂ hc => ?_, h.raw_pending, h.raw_pos, fun b hb => ?_, h.raw_nodup,
      h.resv_pending, h.resv_nodup, h.resv_raw⟩, fun c oc hc hu => ?_⟩
    · by_cases e : c = a
      · subst e
        simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
        exact ⟨by rw [h1']; exact ⟨by decide, by decide⟩, hext ▸ (h.objs _ o ho).2⟩
      · simp only [LeanHeap.set, e, ite_false] at hc; exact h.objs c o₂ hc
    · have e : b.1 ≠ a := fun e => by have := h.raw_free b hb; rw [e, ho] at this; cases this
      show (if b.1 = a then some o' else s.view.heap b.1) = none
      simp only [e, ite_false]; exact h.raw_free b hb
    · have e : c ≠ a := fun e => by subst e; rw [ho] at hc; cases hc; rw [hu] at hta; cases hta
      exact ⟨oc, by simp only [LeanHeap.set, e, ite_false]; exact hc, hu⟩
  | @free a o V' rd' _ ho h1 _ hf =>
    obtain ⟨o₂, n, -, -, rfl, -⟩ := hf
    have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
    refine ⟨⟨fun c o₃ hc => ?_, h.raw_pending, h.raw_pos, fun b hb => ?_, h.raw_nodup,
      h.resv_pending, h.resv_nodup, h.resv_raw⟩, fun c oc hc hu => ?_⟩
    · have e : c ≠ a := fun e => by subst e; simp [AllocView.freeObj, LeanHeap.erase] at hc
      simp only [AllocView.freeObj, LeanHeap.erase, e, ite_false] at hc; exact h.objs c o₃ hc
    · show (if b.1 = a then none else s.view.heap b.1) = none
      split
      · rfl
      · exact h.raw_free b hb
    · have e : c ≠ a := fun e => by subst e; rw [ho] at hc; cases hc; rw [hu] at hta; cases hta
      exact ⟨oc, by simp only [AllocView.freeObj, LeanHeap.erase, e, ite_false]; exact hc, hu⟩
  | @freeRaw p n rd' hraw =>
    have hnd := nodup_of_fst h.raw_nodup
    refine ⟨⟨h.objs, fun b hb => ?_, fun b hb => h.raw_pos b (List.mem_of_mem_erase hb),
      fun b hb => h.raw_free b (List.mem_of_mem_erase hb),
      List.Nodup.sublist (List.erase_sublist.map _) h.raw_nodup, fun b hb => ?_, h.resv_nodup,
      fun b hb hm => h.resv_raw b hb (List.mem_of_mem_erase hm)⟩, fun c o hc hu => ⟨o, hc, hu⟩⟩
    · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
      exact (List.mem_erase_of_ne hne).mpr (h.raw_pending b hb)
    · have hne : b ≠ (p, n) := fun e => h.resv_raw b hb (e ▸ hraw)
      exact (List.mem_erase_of_ne hne).mpr (h.resv_pending b hb)
  | @reserve p V' rd' hr =>
    obtain ⟨hn, -, -, hap, rfl, -⟩ := hr
    refine ⟨⟨h.objs, fun b hb => List.mem_cons_of_mem _ (h.raw_pending b hb), h.raw_pos, h.raw_free,
      h.raw_nodup, fun b hb => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, h.resv_nodup⟩,
      fun b hb hm => ?_⟩, fun c o hc hu => ⟨o, hc, hu⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.resv_pending b hb)
    · have := hap.2.1 _ (h.resv_pending _ hm); omega
    · rcases List.mem_cons.mp hb with rfl | hb
      · have := hap.2.1 _ (h.raw_pending _ hm); omega
      · exact h.resv_raw b hb hm
  | @freeReserved p n rd' hres =>
    refine ⟨⟨h.objs, fun b hb => ?_, h.raw_pos, h.raw_free, h.raw_nodup, fun b hb => ?_,
      h.resv_nodup.erase _, fun b hb => h.resv_raw b (List.mem_of_mem_erase hb)⟩,
      fun c o hc hu => ⟨o, hc, hu⟩⟩
    · have hne : b ≠ (p, n) := fun e => h.resv_raw _ hres (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (h.raw_pending b hb)
    · obtain ⟨hne, hb⟩ := (List.Nodup.mem_erase_iff h.resv_nodup).mp hb
      exact (List.mem_erase_of_ne hne).mpr (h.resv_pending b hb)

/-- A mark keeps the ledger-free part (`CallGlobal.markWrites`'s): it
writes counts only, each into `m_rc`'s range. -/
theorem CallFresh.markMt (h : CallFresh s) {w : Nat} {V : AllocView} {rd : ByteReader}
    (hm : MarkMtResult w s.view s.bytes (.ret V rd)) : CallFresh (s.withView V rd) := by
  obtain ⟨M, -, hW⟩ := hm
  have hheap : V.heap = s.view.heap.markRc M markMtRc := by rw [hW.1]
  have hpend : V.pending = s.view.pending := by rw [hW.1]
  refine ⟨fun c o' hc => ?_, ?_, h.raw_pos, ?_, h.raw_nodup, ?_, h.resv_nodup, h.resv_raw⟩
  · simp only [CallState.withView] at hc
    rw [hheap] at hc
    obtain ⟨o, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some hc
    obtain ⟨o₁, h1, he⟩ := LeanHeap.markRc_extent hc
    rw [h0] at h1; cases h1
    refine ⟨?_, by rw [he]; exact (h.objs c o h0).2⟩
    rw [hrc]; split
    · exact markMtRc_range (h.objs c o h0).1
    · exact (h.objs c o h0).1
  · intro b hb; simp only [CallState.withView]; rw [hpend]; exact h.raw_pending b hb
  · intro b hb; simp only [CallState.withView]; rw [hheap]
    exact LeanHeap.markRc_none.mpr (h.raw_free b hb)
  · intro b hb; simp only [CallState.withView]; rw [hpend]; exact h.resv_pending b hb

/-- An exchange keeps it, and every object at an untracked count at one:
it replaces only the ref, header and extent kept. -/
theorem CallFresh.refSwap (h : CallFresh s) {k : RefOp} {x : Nat} {t : CallState}
    (he : RefSwapEffect A G k s x t) :
    CallFresh t ∧ ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  obtain ⟨⟨hdr, body⟩, size, v, v', rd', -, ho, hb, -, -, -, -, -, rfl⟩ := he
  simp only at hb; subst hb
  refine ⟨⟨fun c o₂ hc => ?_, h.raw_pending, h.raw_pos, fun b hb => ?_, h.raw_nodup,
    h.resv_pending, h.resv_nodup, h.resv_raw⟩, fun c o hc hu => ?_⟩
  · by_cases e : c = x
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
      have := h.objs _ _ ho; exact this
    · simp only [LeanHeap.set, e, ite_false] at hc; exact h.objs c o₂ hc
  · have e : b.1 ≠ x := fun e => by have := h.raw_free b hb; rw [e, ho] at this; cases this
    show (if b.1 = x then some _ else s.view.heap b.1) = none
    simp only [e, ite_false]; exact h.raw_free b hb
  · by_cases e : c = x
    · subst e; rw [ho] at hc; cases hc
      exact ⟨(hdr, .sealed .ref size [v']), by simp [LeanHeap.set], hu⟩
    · exact ⟨o, by simp only [LeanHeap.set, e, ite_false]; exact hc, hu⟩

/-- **A sequential run with ref exchanges keeps every object at an
untracked count so** (`IRun.keepsUntracked_reads`), whatever the ledger:
no operation frees or retracks such an object (`CallStep.fresh`), a mark
leaves its count untracked (`StepBack.markMt`), and an exchange its
header. -/
theorem IRun.keepsUntrackedX {s t : CallState} {evs : List CallEvent} (hr : IRun E G s evs t) :
    CallEvent.SeqX s evs → CallFresh s →
      ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
        ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  induction hr with
  | nil s => exact fun _ _ c o hc hu => ⟨o, hc, hu⟩
  | own hs _ ih =>
    intro hseq h c o hc hu
    obtain ⟨h₁, hk⟩ := hs.fresh h
    obtain ⟨o₁, hc₁, hu₁⟩ := hk c o hc hu
    exact ih hseq h₁ c o₁ hc₁ hu₁
  | env _ _ => exact fun h _ => h.elim
  | mark _ _ _ _ _ _ ih =>
    intro hseq h c o hc hu
    obtain ⟨hm, hseq'⟩ := hseq
    obtain ⟨o₁, hc₁, hu₁⟩ := (StepBack.markMt (G := G) hm).2 c o hc hu
    exact ih hseq' (h.markMt hm) c o₁ hc₁ hu₁
  | refSwap hs _ ih =>
    intro hseq h c o hc hu
    obtain ⟨h₁, hk⟩ := h.refSwap hs
    obtain ⟨o₁, hc₁, hu₁⟩ := hk c o hc hu
    exact ih hseq h₁ c o₁ hc₁ hu₁

/-- **A sequential run of events with ref exchanges keeps the call's
state over the global invariant** (`IRun.callGlobal`), each event under
its condition (`EventLedgerOK`), each exchange by `CallGlobal.refSwap`,
recording nothing (`EventSkips.refSwap`). -/
theorem IRun.callGlobalX {s t : CallState} {evs : List CallEvent} (hr : IRun E G s evs t) :
    ∀ {R K : List InFlight}, CallEvent.SeqX s evs → EventLedgerOK G L D s evs →
      CallGlobal ext (L ++ R) D s K → UntrackedResets s.view.heap R →
      ∃ R₂ K₂, EventSkips s evs R₂ K₂ ∧ CallGlobal ext (L ++ (R ++ R₂)) D t (K ++ K₂) ∧
        UntrackedResets t.view.heap (R ++ R₂) := by
  induction hr with
  | nil s => exact fun _ _ h hR => ⟨[], [], .nil s, by simpa using h, by simpa using hR⟩
  | own hs _ ih =>
    intro R K hseq hok h hR
    obtain ⟨hok₁, hok₂⟩ := hok
    obtain ⟨K₁, hk₁, h₁, hb⟩ := hs.callGlobal (G := G) (fun _ h => h) (hok₁.resets hR) h
    obtain ⟨R₂, K₂, hk₂, h₂, hR₂⟩ := ih hseq hok₂ h₁ (hR.mono hb.2)
    exact ⟨R₂, K₁ ++ K₂, .own hk₁ hk₂, by rwa [List.append_assoc] at h₂, hR₂⟩
  | env _ _ => exact fun h _ _ _ => h.elim
  | mark _ _ _ _ _ _ ih =>
    intro R K hseq hok h hR
    obtain ⟨hm, hseq'⟩ := hseq
    obtain ⟨hq, hok₂⟩ := hok
    obtain ⟨M, R₁, hM, hR₁, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    obtain ⟨R₂, K₂, hk₂, h₂, hR₂⟩ := ih hseq' hok₂ h₁
      ((hR.mono (StepBack.markMt (G := G) hm).2).append hU₁)
    refine ⟨R₁ ++ R₂, K₂, .mark hM hR₁ hk₂, ?_, ?_⟩
    · rwa [List.append_assoc] at h₂
    · rwa [List.append_assoc] at hR₂
  | refSwap hs _ ih =>
    intro R K hseq hok h hR
    obtain ⟨hxD, hcl, hok₂⟩ := hok
    obtain ⟨h₁, hb⟩ := h.refSwap hs hxD (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact (hcl e he).1
      · rw [hR.src he]; simp) (G' := G) fun _ h => h
    obtain ⟨R₂, K₂, hk₂, h₂, hR₂⟩ := ih hseq hok₂ h₁ (hR.mono hb.2)
    exact ⟨R₂, K₂, .refSwap hk₂, h₂, hR₂⟩

/-- **From the premise at entry, with ref exchanges**
(`IRun.callGlobal_reads`): where each exchange keeps every kept target
kept (`RefSwapKeepsKept`), every event meets its condition
(`EventLedgerOK`), an exchange's from the premise (`cleanSource`: no
entry from a ref the call reads; `CallGlobal.reads_live_resets`: nor is
it being deleted), and the premise holds at the last state. Without
the exchanges' premise the conclusion fails: an exchange can cut the
only kept path to a ledger target (`RefST.lean`). -/
theorem IRun.callGlobal_readsX {B : Nat → Nat} {G₀ : Nat → Prop} {s t : CallState}
    {evs : List CallEvent}
    (hr : IRun E G₀ s evs t) (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) :
    ∀ {R K : List InFlight}, CallEvent.SeqX s evs → CallEvent.SwapsAll (RefSwapKeepsKept B L D) s evs →
      CallReads G B L D s → CallGlobal ext (L ++ R) D s K → UntrackedResets s.view.heap R →
      EventLedgerOK G₀ L D s evs ∧
        ∃ R₂ K₂, EventSkips s evs R₂ K₂ ∧ CallGlobal ext (L ++ (R ++ R₂)) D t (K ++ K₂) ∧
          UntrackedResets t.view.heap (R ++ R₂) ∧ CallReads G B L D t := by
  induction hr with
  | nil s =>
    exact fun _ _ hRd h hR => ⟨trivial, [], [], .nil s, by simpa using h, by simpa using hR, hRd⟩
  | @own s₁ t₁ u₁ evs₁ hs _ ih =>
    intro R K hseq hsw hRd h hR
    have hok₁ : StepLedgerOK G₀ L D s₁ t₁ := h.stepLedgerOK_resets hR hG₀ hG hB hRd
    obtain ⟨K₁, hk₁, h₁, hb⟩ := hs.callGlobal hG₀ (hok₁.resets hR) h
    have hRd₁ := hRd.next_gen h.count_resets hb fun c o hc ho =>
      hs.keeps h c o ho fun _ ha => h.premise_not_exhausts_resets hR hB hRd ha hc
    obtain ⟨hok₂, R₂, K₂, hk₂, h₂, hR₂, hRd₂⟩ := ih hseq hsw hRd₁ h₁ (hR.mono hb.2)
    exact ⟨⟨hok₁, hok₂⟩, R₂, K₁ ++ K₂, .own hk₁ hk₂, by rwa [List.append_assoc] at h₂, hR₂, hRd₂⟩
  | env _ _ => exact fun h _ _ _ _ => h.elim
  | mark hw _ _ hsame _ _ ih =>
    intro R K hseq hsw hRd h hR
    obtain ⟨hm, hseq'⟩ := hseq
    have hq := h.markQuiet_resets hR hG hRd (fun hs => hw.resolve_left hs) fun hs => by
      obtain ⟨hV, hrd⟩ := hsame (.inl hs)
      subst hV hrd
      exact MarkMtResult.nil_of_same hm
    obtain ⟨M, R₁, hM, hR₁, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    have hb := StepBack.markMt (G := G) hm
    have hRd₁ := hRd.next_gen h.count_resets hb fun c o _ ho => MarkMtResult.keeps hm c o ho
    obtain ⟨hok₂, R₂, K₂, hk₂, h₂, hR₂, hRd₂⟩ := ih hseq' hsw hRd₁ h₁ ((hR.mono hb.2).append hU₁)
    refine ⟨⟨hq, hok₂⟩, R₁ ++ R₂, K₂, .mark hM hR₁ hk₂, ?_, ?_, hRd₂⟩
    · rwa [List.append_assoc] at h₂
    · rwa [List.append_assoc] at hR₂
  | refSwap hs _ ih =>
    intro R K hseq hsw hRd h hR
    obtain ⟨hkk, hsw'⟩ := hsw
    have hx := Reachable.mono_roots (fun q hq => hq.imp id (hG₀ q)) hs.reads
    have hxD := (h.reads_live_resets hR hG hRd hx).1
    have hcl : ∀ e ∈ L, e.src ≠ some _ ∧ ∀ b, e ≠ .edgeInc _ b := fun e he => hRd.cleanSource e he _ hx
    obtain ⟨h₁, hb⟩ := h.refSwap hs hxD (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact (hcl e he).1
      · rw [hR.src he]; simp) hG₀
    have hRd₁ := hRd.refSwap h.count_resets hs hb (fun e he => (hcl e he).2) hkk
    obtain ⟨hok₂, R₂, K₂, hk₂, h₂, hR₂, hRd₂⟩ := ih hseq hsw' hRd₁ h₁ (hR.mono hb.2)
    exact ⟨⟨hxD, hcl, hok₂⟩, R₂, K₂, .refSwap hk₂, h₂, hR₂, hRd₂⟩

/-! ### Sequential calls with ref exchanges (REFST-APPLY) -/

/-- **A return of a sequential call with ref exchanges over the global
invariant** (`SCallPost.globalInv`), each event under its condition
(`EventLedgerOK`'s exchange clause), whatever refs it exchanges
(`IRun.callGlobalX`). -/
theorem SCallPostX.globalInv {P : CallPolicy} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : EventLedgerOK G L D (CallState.entry args V rd) io.events)
    (h : SCallPostX E G P args V rd io (.ok (r, V', rd'))) :
    ∃ R₂ K₂, EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      UntrackedResets V'.heap R₂ ∧ UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (R₂ ++ (K ++ K₂))) D := by
  obtain ⟨⟨-, -, t, hrun, rfl, -, hheld, -⟩, hseq, -⟩ := h
  obtain ⟨R₂, K₂, hk, ht, hR⟩ := hrun.callGlobalX hseq hok (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hR
  refine ⟨R₂, K₂, hk, hR, ht.skips, ?_⟩
  have := ht.inv; rw [hheld, List.append_assoc] at this; exact this

/-- **And from the premise at entry** (`SCallPost.globalInv_reads`), when
each exchange keeps every kept target kept (`RefSwapKeepsKept`,
`IRun.callGlobal_readsX`). -/
theorem SCallPostX.globalInv_reads {B : Nat → Nat} {G₀ : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads G B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (h : SCallPostX E G₀ P args V rd io (.ok (r, V', rd')))
    (hsw : CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry args V rd) io.events) :
    EventLedgerOK G₀ L D (CallState.entry args V rd) io.events ∧
      ∃ R₂ K₂, EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
        UntrackedResets V'.heap R₂ ∧ UntrackedSkips V'.heap (K ++ K₂) ∧
        GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (R₂ ++ (K ++ K₂))) D ∧
        CallReads G B L D ⟨V', rd', resultRefs r, [], []⟩ := by
  obtain ⟨⟨-, -, t, hrun, rfl, -, hheld, -⟩, hseq, -⟩ := h
  obtain ⟨hok, R₂, K₂, hk, ht, hRs, hRt⟩ :=
    hrun.callGlobal_readsX hG₀ hG hB hseq hsw hR (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hRs
  refine ⟨hok, R₂, K₂, hk, hRs, ht.skips, ?_, hRt.congr rfl hheld.symm⟩
  have := ht.inv; rw [hheld, List.append_assoc] at this; exact this

/-- An aborted sequential call with ref exchanges ends in a state over
the global invariant (`SCallPost.globalInv_abort`), whatever refs. -/
theorem SCallPostX.globalInv_abort {P : CallPolicy} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {io : ICallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : EventLedgerOK G L D (CallState.entry args V rd) io.events)
    (h : SCallPostX E G P args V rd io .abort) :
    ∃ t R₂ K₂, IRun E G (CallState.entry args V rd) io.events t ∧
      EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      CallGlobal ext (L ++ R₂) D t (K ++ K₂) ∧ UntrackedResets t.view.heap R₂ := by
  obtain ⟨⟨t, hrun, -⟩, hseq, -⟩ := h
  obtain ⟨R₂, K₂, hk, ht, hR⟩ := hrun.callGlobalX hseq hok (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hR
  exact ⟨t, R₂, K₂, hrun, hk, ht, hR⟩

/-- A sequential call with ref exchanges ending in a failed mark leaves a
state over the global invariant at the failure
(`SCallPost.globalInv_markFailed_of`), whatever refs. -/
theorem SCallPostX.globalInv_markFailed_of {P : CallPolicy} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {io : ICallObs}
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (hok : EventLedgerOK G L D (CallState.entry args V rd) io.events)
    (h : SCallPostX E G P args V rd io .abort) {w : Nat} {prior : List Nat} {n : Nat}
    {Vf : AllocView} {rdf : ByteReader} (he : io.ending = some (.markFailed w prior n Vf rdf))
    (hq : ∀ tw, MarkFails isUnshared markMtRc
      (CallEvent.after (CallState.entry args V rd) io.events).view.heap w (prior.length + 1) tw →
        ∀ c ∈ tw.done, c ∉ D) :
    ∃ t R₂ K₂ N R₃, IRun E G (CallState.entry args V rd) io.events t ∧
      EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      (∃ tw, MarkFails isUnshared markMtRc t.view.heap w (prior.length + 1) tw ∧ tw.done = N) ∧
      MarkResets t.view.heap N R₃ ∧
      CallGlobal ext (L ++ (R₂ ++ R₃)) D (t.withView Vf rdf) (K ++ K₂) ∧
      UntrackedResets Vf.heap (R₂ ++ R₃) := by
  obtain ⟨⟨t, hrun, e, he', -⟩, hseq, hend⟩ := h
  rw [he] at he'; cases he'
  have hm := hend _ he
  rw [hrun.after] at hm hq
  obtain ⟨R₂, K₂, hk, ht, hRs⟩ := hrun.callGlobalX hseq hok (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hRs
  obtain ⟨N, R₃, hN, hR₃, h₃, hU₃⟩ := ht.markFailed_of hRs hq hm
  rw [List.append_assoc] at h₃
  exact ⟨t, R₂, K₂, N, R₃, hrun, hk, hN, hR₃, h₃, hU₃⟩

/-- **And from the premise at entry** (`SCallPost.globalInv_markFailed`),
when each exchange keeps every kept target kept. -/
theorem SCallPostX.globalInv_markFailed {B : Nat → Nat} {G₀ : Nat → Prop} {P : CallPolicy}
    {args : List Nat} {V : AllocView} {rd : ByteReader} {io : ICallObs}
    (hG₀ : ∀ g, G₀ g → G g) (hG : ∀ g, G g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hR : CallReads G B L D (CallState.entry args V rd))
    (h₀ : CallGlobal ext L D (CallState.entry args V rd) K)
    (h : SCallPostX E G₀ P args V rd io .abort)
    (hsw : CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry args V rd) io.events)
    {w : Nat} {prior : List Nat} {n : Nat}
    {Vf : AllocView} {rdf : ByteReader} (he : io.ending = some (.markFailed w prior n Vf rdf)) :
    ∃ t R₂ K₂ N R₃, IRun E G₀ (CallState.entry args V rd) io.events t ∧
      EventSkips (CallState.entry args V rd) io.events R₂ K₂ ∧
      (∃ tw, MarkFails isUnshared markMtRc t.view.heap w (prior.length + 1) tw ∧ tw.done = N) ∧
      MarkResets t.view.heap N R₃ ∧
      CallGlobal ext (L ++ (R₂ ++ R₃)) D (t.withView Vf rdf) (K ++ K₂) ∧
      UntrackedResets Vf.heap (R₂ ++ R₃) := by
  obtain ⟨⟨t, hrun, e, he', hP⟩, hseq, hend⟩ := h
  rw [he] at he'; cases he'
  have hm := hend _ he
  rw [hrun.after] at hm
  obtain ⟨-, R₂, K₂, hk, ht, hRs, hRt⟩ :=
    hrun.callGlobal_readsX hG₀ hG hB hseq hsw hR (by simpa using h₀) (UntrackedResets.nil _)
  simp only [List.nil_append] at ht hRs
  obtain ⟨N, R₃, hN, hR₃, h₃, hU₃⟩ := ht.markFailed hRs hG hRt hP.1 hm
  rw [List.append_assoc] at h₃
  exact ⟨t, R₂, K₂, N, R₃, hrun, hk, hN, hR₃, h₃, hU₃⟩

end Exchanges

end Run

end LeanObjectModel
