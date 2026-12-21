/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps
public import LeanObjectModel.Headroom
public import LeanObjectModel.BigNum

/-!
# A big-number call's temporary references, at call granularity (milestone 5)

The big-number primitives (rc1's `BigRuntime`, compiled Lean) take
temporary references to their arguments: balanced `lean_inc`/`lean_dec`
pairs during the call (`BigNum.lean`, the audit note before
`tempDepth`). On a tracked count outside the frozen band they commit and
cancel, leaving no ledger entry once both have run. At a frozen tracked
count (`rcKind rc = .mtFrozen`, `(LEAN_RC_STUCK_ST, LEAN_RC_STICKY]`)
each of them skips (`tempStep_frozen`), and as RC steps they record
exactly one entry each (`incSkipped_frozen`, `DropSkips.frozen`): a
`skippedInc` with the reference the call acquires, a `skippedDrop` with
the one it releases (`tempSkips`). Their number is data-dependent (a
Newton division retains up to 56 times) and fixed by the compiler's RC
insertion, and the call's transition is the same for every number: no
contract over the call's states before and after can fix it.

So the big-number contracts' ledger (`BigNumGlobal.lean`) is defined at
the call's granularity: the call's own temporaries are erased, each open
`skippedInc` together with the private reference it accounts for, and
each completed pair together. Nothing else is: a shared result's
`lean_inc` and its skips (`SharedBig`, `IncEachSkips`) stay, as do
the other threads' entries, `stale` edges, `reset` corrections and
references. This file proves the erasure sound, as a projection of the
RC-step model's states, at every state of the call's window:

- `GlobalCount.tempProject`: the counts balance with the temporaries
  (their held references and their entries) exactly when they balance
  without them, for an argument that is an object outside the deletion
  worklist.
- The guards that decide which steps may run next are unaffected, for
  an argument at a frozen count: `Headroom` (`Headroom.tempProject`:
  the open `skippedInc` makes the argument `Undercounts`, which the bound
  consults only above `LEAN_RC_STICKY`), `DropLedgerOK`
  (`DropLedgerOK.tempProject`: a frozen count has no logical count, so
  no drop exhausts it), and `StaleOnly` of every other object
  (`StaleOnly.tempProject`); `StaleOnly` of the argument itself is
  asked only of an exclusive object, at the count 1
  (`rcKind_frozen_ne_one`).
- `BigTempQuiet.project`: under the interference assumption for
  big-number calls (`BigTempQuiet`, trusted: docs/TRUST.md), every state
  of the window is such a projection of a state with the temporaries
  erased.

The assumption is not a consequence of the ownership discipline
(`RelySteps.lean`'s `Discipline` and `OtherStep`): those keep the
temporaries private (no other thread consumes the call's references),
but they let another thread commit a drop it checked earlier, which
moves a frozen count from `LEAN_RC_STICKY` to `LEAN_RC_STICKY + 1`, into
the sticky-drop band. There, an open `skippedInc` makes `Headroom`
bound the pending drops (`Undercounts`), which the erased state does
not; and a later temporary increment writes while its drop still skips.
Erasing it there is unsound
(`tests/LeanObjectModelTests/BigTemp.lean`), so the assumption asks
that the argument stay frozen through the temporaries' checks, and that
no marking (`lean_mark_mt`, whose reset correction is computed from the
references) run on it meanwhile.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## The temporaries' skips -/

/-- The entries the temporary references of the steps `w` (`true` an
increment, `false` a drop, as `tempStep`) record at a frozen tracked
count of `a`: a `skippedInc a` per increment, a `skippedDrop a` per
drop, each as its RC step records it (`incSkipped_frozen`,
`DropSkips.frozen`). -/
def tempSkips (a : Nat) (w : List Bool) : List InFlight :=
  w.map fun b => if b then .skippedInc a else .skippedDrop a

/-- **The interference assumption for a big-number call** (trusted,
docs/TRUST.md), for an argument `a` frozen at the call's entry `s₀`,
over the states `win` of the call's run, each with the temporary steps
the call has made on `a` by then (`p.2`, a prefix of its `TempWord`):
- `a` stays an object at a frozen tracked count (`rcKind = .mtFrozen`),
  outside the deletion worklist, through the temporaries' checks: no
  other thread's committed drop moves it into the sticky-drop band;
- the temporaries are private: the ones open are among the call's own
  references (`mine`), which no other thread consumes, and the ledger
  holds the skips they recorded (`tempSkips`), with the others;
- no marking runs on `a` meanwhile: its `reset` corrections are those
  of the entry. -/
def BigTempQuiet (a : Nat) (s₀ : RunState) (win : List (RunState × List Bool)) : Prop :=
  ∀ p ∈ win,
    (∃ o, p.1.g.V.heap a = some o ∧ rcKind o.1.rc = .mtFrozen) ∧ a ∉ p.1.g.D ∧
    0 ≤ tempExcess p.2 ∧ (tempExcess p.2).toNat ≤ p.1.mine a ∧
    (∃ L₀, p.1.g.L.Perm (L₀ ++ tempSkips a p.2)) ∧
    ∀ d, p.1.g.L.count (.reset a d) = s₀.g.L.count (.reset a d)

/-! ## The skips at a frozen count -/

theorem rcKind_frozen_iff {rc : Int} :
    rcKind rc = .mtFrozen ↔ Layout.rcStuckSt < rc ∧ rc ≤ Layout.rcSticky := by
  have h1 : Layout.rcSticky < Layout.rcStickyDrop := by decide
  have h2 : Layout.rcStuckSt < Layout.rcSticky := by decide
  unfold rcKind
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · constructor <;> omega
            · cases h
  · rintro ⟨hl, hh⟩
    have hneg : rc < 0 := by
      have : Layout.rcSticky < 0 := by decide
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true hl)]

/-- An exclusive object's count, 1, is not frozen. -/
theorem rcKind_frozen_ne_one {rc : Int} (h : rcKind rc = .mtFrozen) : rc ≠ 1 := by
  have := (rcKind_frozen_iff.mp h).2
  have : Layout.rcSticky < 0 := by decide
  omega

theorem rawCount_frozen {rc : Int} (h : rcKind rc = .mtFrozen) : (rawCount rc).isSome := by
  obtain ⟨hl, hh⟩ := rcKind_frozen_iff.mp h
  have : Layout.rcSticky < 0 := by decide
  simp only [rawCount, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ 0 < rc by omega)), ite_eq_left_of_eq_true _ _ (eq_true (show rc < 0 ∧ _ from ⟨by omega, hl⟩)),
    Option.isSome_some]

/-- A frozen count has no logical count. -/
theorem logical_frozen {rc : Int} (h : rcKind rc = .mtFrozen) : (rcKind rc).logical = none := by
  rw [h]; rfl

/-- A temporary step leaves a frozen count as it is. -/
theorem tempStep_frozen {rc : Int} (h : rcKind rc = .mtFrozen) (b : Bool) :
    tempStep (some rc) b = some rc := by
  obtain ⟨hl, hh⟩ := rcKind_frozen_iff.mp h
  have hsd : Layout.rcSticky < Layout.rcStickyDrop := by decide
  have h0 : Layout.rcSticky < 0 := by decide
  cases b
  · simp only [tempStep, Option.bind_some, Bool.false_eq_true, ite_false, decRef,
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬ 1 < rc by omega)), ite_eq_left_of_eq_true _ _ (eq_true (show rc ≠ 0 by omega)), decRefCold,
      ite_eq_left_of_eq_true _ _ (eq_true (show rc ≠ 1 by omega)), ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop by omega))]
  · simp only [tempStep, Option.bind_some, ite_true, incRefN_one, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ 0 < rc by omega))]
    have : isUnstuckMt rc = false := by simp [isUnstuckMt]; omega
    simp [this]

/-- A temporary increment at a frozen count records one skip. -/
theorem incSkipped_frozen {rc : Int} (h : rcKind rc = .mtFrozen) : incSkipped rc 1 = 1 := by
  have hs := tempStep_frozen h true
  simp only [tempStep, Option.bind_some, ite_true, Option.some.injEq] at hs
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (rawCount_frozen h)
  simp only [incSkipped, hs, hm]; omega

/-- A temporary drop at a frozen count records one skip: the live
decrement leaves the count as it is. -/
theorem DropSkips.frozen {H : LeanHeap} {a : Nat} {o : Obj} (ho : H a = some o)
    (h : rcKind o.1.rc = .mtFrozen) : DropSkips H H a [.skippedDrop a] :=
  .inl ⟨o, o, ho, ho, by simp [rawCount_frozen h]⟩

/-! ## The ledger of the temporaries -/

theorem tempSkips_target {a : Nat} {w : List Bool} {x : InFlight} (hx : x ∈ tempSkips a w) :
    x.target = a ∧ x.src = none := by
  simp only [tempSkips, List.mem_map] at hx
  obtain ⟨b, -, rfl⟩ := hx
  cases b <;> exact ⟨rfl, rfl⟩

theorem ledgerAt_tempSkips (a : Nat) (w : List Bool) (c : Nat) :
    ledgerAt (tempSkips a w) c = if c = a then -tempExcess w else 0 := by
  induction w with
  | nil => simp [tempSkips, ledgerAt_nil, tempExcess]
  | cons b w ih =>
    simp only [tempSkips, List.map_cons] at ih ⊢
    rw [ledgerAt_cons, ih]
    by_cases hc : c = a
    · subst hc
      cases b <;> simp [InFlight.target, InFlight.weight, tempExcess] <;> omega
    · cases b <;> simp [InFlight.target, hc, Ne.symm hc]

theorem count_tempSkips_other {a : Nat} {w : List Bool} {x : InFlight}
    (hx : x.target ≠ a ∨ x.src.isSome) : (tempSkips a w).count x = 0 :=
  List.count_eq_zero_of_not_mem fun hm => by
    obtain ⟨ht, hs⟩ := tempSkips_target hm
    rcases hx with hx | hx
    · exact hx ht
    · rw [hs] at hx; cases hx

/-! ## The projection -/

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

/-- **The counts balance with a call's temporaries exactly when they
balance without them**: `k` temporary references held on `a`, the steps
`w` recorded (`tempSkips`), `k` their excess, for `a` an object outside
the deletion worklist. -/
theorem GlobalCount.tempProject {a : Nat} {w : List Bool} (hk : 0 ≤ tempExcess w)
    (ha : (H a).isSome) (hD : a ∉ D) :
    GlobalCount H (fun c => held c + if c = a then (tempExcess w).toNat else 0)
        (L ++ tempSkips a w) D ↔ GlobalCount H held L D := by
  have hun : ∀ (hd : Nat → Nat) (c : Nat), c ∈ D ∨ H c = none → c ≠ a →
      (Unreferenced H (fun c => hd c + if c = a then (tempExcess w).toNat else 0)
        (L ++ tempSkips a w) c ↔ Unreferenced H hd L c) := by
    intro hd c _ hca
    unfold Unreferenced
    simp only [hca, ite_false, Nat.add_zero, List.count_append,
      count_tempSkips_other (x := .stale _ c) (.inr rfl), Nat.add_zero]
    refine and_congr Iff.rfl (and_congr ⟨fun h x hx => h x (List.mem_append_left _ hx), ?_⟩ Iff.rfl)
    intro h x hx ht
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx ht
    · exact absurd ((tempSkips_target hx).1.symm.trans ht).symm hca
  have hca : ∀ c, c ∈ D ∨ H c = none → c ≠ a := fun c hc e => by
    subst e
    rcases hc with hc | hc
    · exact hD hc
    · rw [hc] at ha; cases ha
  unfold GlobalCount
  constructor
  · rintro ⟨S, hS, heq, hnd, hlive, hU, hst⟩
    refine ⟨S, hS, fun c o n hc hcD hr => ?_, hnd, hlive, fun c hc => (hun held c hc (hca c hc)).mp (hU c hc),
      fun src c => ?_⟩
    · have := heq c o n hc hcD hr
      have ht := Int.toNat_of_nonneg hk
      rw [ledgerAt_append, ledgerAt_tempSkips] at this
      by_cases e : c = a
      · subst e; simp only [ite_true] at this; omega
      · simp only [e, ite_false] at this; omega
    · have := hst src c
      rwa [List.count_append, count_tempSkips_other (.inr rfl), Nat.add_zero] at this
  · rintro ⟨S, hS, heq, hnd, hlive, hU, hst⟩
    refine ⟨S, hS, fun c o n hc hcD hr => ?_, hnd, hlive, fun c hc => (hun held c hc (hca c hc)).mpr (hU c hc),
      fun src c => ?_⟩
    · have := heq c o n hc hcD hr
      have ht := Int.toNat_of_nonneg hk
      rw [ledgerAt_append, ledgerAt_tempSkips]
      by_cases e : c = a
      · subst e; simp only [ite_true]; omega
      · simp only [e, ite_false]; omega
    · rw [List.count_append, count_tempSkips_other (.inr rfl), Nat.add_zero]; exact hst src c

theorem count_tempSkips_of_ne {a : Nat} {w : List Bool} {x : InFlight} (h1 : x ≠ .skippedInc a)
    (h2 : x ≠ .skippedDrop a) : (tempSkips a w).count x = 0 :=
  List.count_eq_zero_of_not_mem fun hm => by
    simp only [tempSkips, List.mem_map] at hm
    obtain ⟨b, -, rfl⟩ := hm
    cases b
    · exact h2 rfl
    · exact h1 rfl

/-- Whether the ledger undercounts an object other than `a` is
unaffected by `a`'s temporaries. -/
theorem undercounts_tempSkips {a c : Nat} {w : List Bool} (hc : c ≠ a) :
    Undercounts (L ++ tempSkips a w) c ↔ Undercounts L c := by
  unfold Undercounts
  have hT : ∀ x ∈ tempSkips a w, x.target = a := fun x hx => (tempSkips_target hx).1
  constructor
  · rintro (h | ⟨d, hd, h⟩)
    · rcases List.mem_append.mp h with h | h
      · exact .inl h
      · exact absurd (hT _ h).symm (Ne.symm hc)
    · rcases List.mem_append.mp h with h | h
      · exact .inr ⟨d, hd, h⟩
      · exact absurd (hT _ h).symm (Ne.symm hc)
  · rintro (h | ⟨d, hd, h⟩)
    · exact .inl (List.mem_append_left _ h)
    · exact .inr ⟨d, hd, List.mem_append_left _ h⟩

/-- The headroom bound is unaffected by a call's temporaries on a frozen
`a`: the open `skippedInc` makes `a` undercount, which the bound
consults only above `LEAN_RC_STICKY`; the temporaries add no pending
increment or drop. -/
theorem Headroom.tempProject {a : Nat} {w : List Bool} {o : Obj} (ho : H a = some o)
    (hf : rcKind o.1.rc = .mtFrozen) :
    Headroom H (L ++ tempSkips a w) D ↔ Headroom H L D := by
  have hfz := (rcKind_frozen_iff.mp hf).2
  have hip : ∀ c, (L ++ tempSkips a w).count (.incPending c) = L.count (.incPending c) := fun c => by
    rw [List.count_append, count_tempSkips_of_ne (by simp) (by simp), Nat.add_zero]
  have hdp : ∀ c, (L ++ tempSkips a w).count (.decPending c) = L.count (.decPending c) := fun c => by
    rw [List.count_append, count_tempSkips_of_ne (by simp) (by simp), Nat.add_zero]
  have hu : ∀ c oc, H c = some oc →
      (oc.1.rc ≤ Layout.rcSticky ∨ Undercounts (L ++ tempSkips a w) c ↔
        oc.1.rc ≤ Layout.rcSticky ∨ Undercounts L c) := fun c oc hc => by
    by_cases e : c = a
    · subst e; rw [ho] at hc; cases hc
      exact ⟨fun _ => .inl hfz, fun _ => .inl hfz⟩
    · rw [undercounts_tempSkips e]
  unfold Headroom
  simp only [hip, hdp]
  constructor
  · intro h c oc hc hcD h0 h1
    obtain ⟨k1, k2⟩ := h c oc hc hcD h0 h1
    exact ⟨k1, fun hs => k2 ((hu c oc hc).mpr hs)⟩
  · intro h c oc hc hcD h0 h1
    obtain ⟨k1, k2⟩ := h c oc hc hcD h0 h1
    exact ⟨k1, fun hs => k2 ((hu c oc hc).mp hs)⟩

/-- The drop's ledger condition is unaffected by temporaries on a frozen
`a`: a frozen count has no logical count, so no drop exhausts it. -/
theorem DropLedgerOK.tempProject {a b : Nat} {w : List Bool} {o : Obj} (ho : H a = some o)
    (hf : rcKind o.1.rc = .mtFrozen) :
    DropLedgerOK (L ++ tempSkips a w) H b ↔ DropLedgerOK L H b := by
  have hne : ¬ DropExhausts H b a := fun hx => by
    cases hx with
    | mk R hc hl _ _ _ =>
      rw [ho] at hc; cases hc
      rw [logical_frozen hf] at hl; cases hl
  constructor
  · exact fun h x hx => h x (List.mem_append_left _ hx)
  · intro h x hx c hc
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx c hc
    · obtain ⟨ht, hs⟩ := tempSkips_target hx
      refine ⟨fun e => absurd (ht ▸ e ▸ hc) hne, by rw [hs]; simp⟩

/-- `StaleOnly` of every object but `a` is unaffected by `a`'s
temporaries (that of `a` is asked only at the count 1, which a frozen
count is not: `rcKind_frozen_ne_one`). -/
theorem StaleOnly.tempProject {a c : Nat} {w : List Bool} (hc : c ≠ a) :
    StaleOnly (L ++ tempSkips a w) c ↔ StaleOnly L c := by
  constructor
  · exact fun h x hx => h x (List.mem_append_left _ hx)
  · intro h x hx ht
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx ht
    · exact absurd ((tempSkips_target hx).1.symm.trans ht).symm hc

/-- The invariant with the temporaries, and without them. -/
theorem GlobalInv.tempProject {V : AllocView} {a : Nat} {w : List Bool} (hk : 0 ≤ tempExcess w)
    (ha : (V.heap a).isSome) (hD : a ∉ D) :
    GlobalInv V (fun c => held c + if c = a then (tempExcess w).toNat else 0)
        (L ++ tempSkips a w) D ↔ GlobalInv V held L D := by
  unfold GlobalInv; rw [GlobalCount.tempProject hk ha hD]

/-! ## Every state of the window -/

/-- **Under the interference assumption, every state of a big-number
call's window projects onto one without the call's temporaries on `a`**:
its ledger is, up to order, one `L₀` with them appended, `L₀` keeping
every other entry (the other threads' skips, `stale` edges, `reset`
corrections), and the threads hold the open ones beside the others. The
invariant holds with them exactly when it holds without them, and so do
the headroom bound, every drop's ledger condition, and `StaleOnly` of
every object but `a`. -/
theorem BigTempQuiet.project {a : Nat} {s₀ : RunState} {win : List (RunState × List Bool)}
    (hq : BigTempQuiet a s₀ win) {p : RunState × List Bool} (hp : p ∈ win)
    (hmine : p.1.mine a ≤ p.1.g.held a) :
    ∃ L₀, p.1.g.L.Perm (L₀ ++ tempSkips a p.2) ∧
      (∀ x, x ∉ tempSkips a p.2 → L₀.count x = p.1.g.L.count x) ∧
      (GlobalInv p.1.g.V p.1.g.held p.1.g.L p.1.g.D ↔
        GlobalInv p.1.g.V (fun c => p.1.g.held c - if c = a then (tempExcess p.2).toNat else 0)
          L₀ p.1.g.D) ∧
      (Headroom p.1.g.V.heap p.1.g.L p.1.g.D ↔ Headroom p.1.g.V.heap L₀ p.1.g.D) ∧
      (∀ b, DropLedgerOK p.1.g.L p.1.g.V.heap b ↔ DropLedgerOK L₀ p.1.g.V.heap b) ∧
      (∀ c, c ≠ a → (StaleOnly p.1.g.L c ↔ StaleOnly L₀ c)) := by
  obtain ⟨⟨o, ho, hf⟩, hD, hk, hm, ⟨L₀, hL⟩, -⟩ := hq p hp
  have hheld : p.1.g.held = fun c => (p.1.g.held c - if c = a then (tempExcess p.2).toNat else 0) +
      if c = a then (tempExcess p.2).toNat else 0 := funext fun c => by
    by_cases e : c = a
    · subst e; simp only [ite_true]; omega
    · simp [e]
  refine ⟨L₀, hL, fun x hx => ?_, ?_, ?_, fun b => ?_, fun c hc => ?_⟩
  · rw [hL.count_eq, List.count_append, List.count_eq_zero_of_not_mem hx, Nat.add_zero]
  · rw [show GlobalInv p.1.g.V p.1.g.held p.1.g.L p.1.g.D ↔
        GlobalInv p.1.g.V p.1.g.held (L₀ ++ tempSkips a p.2) p.1.g.D from
      ⟨fun h => ⟨h.1.perm hL, h.2⟩, fun h => ⟨h.1.perm hL.symm, h.2⟩⟩]
    conv => lhs; rw [hheld]
    exact GlobalInv.tempProject hk (by simp [ho]) hD
  · have e : Headroom p.1.g.V.heap p.1.g.L p.1.g.D ↔
        Headroom p.1.g.V.heap (L₀ ++ tempSkips a p.2) p.1.g.D := by
      unfold Headroom Undercounts; simp only [hL.count_eq, hL.mem_iff]
    rw [e]; exact Headroom.tempProject ho hf
  · have e : DropLedgerOK p.1.g.L p.1.g.V.heap b ↔
        DropLedgerOK (L₀ ++ tempSkips a p.2) p.1.g.V.heap b := by
      unfold DropLedgerOK; simp only [hL.mem_iff]
    rw [e]; exact DropLedgerOK.tempProject ho hf
  · have e : StaleOnly p.1.g.L c ↔ StaleOnly (L₀ ++ tempSkips a p.2) c := by
      unfold StaleOnly; simp only [hL.mem_iff]
    rw [e]; exact StaleOnly.tempProject hc

end LeanObjectModel
