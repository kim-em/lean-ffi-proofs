/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelyAccounting
public import LeanObjectModel.Headroom
public import LeanObjectModel.BigNum

/-!
# A big-number call's temporary references, at call granularity (milestone 5)

The big-number primitives (rc1's `BigRuntime`, compiled Lean) take
temporary references to their arguments: balanced `lean_inc`/`lean_dec`
pairs during the call (`BigNum.lean`, the audit note before
`tempDepth`). On a live count `TempSafeRc` admits at the call's entry
(single-threaded, or multi-threaded within `2 ^ 30` of zero; the
sticky-drop band is excluded, since there an increment writes and a
drop skips), they commit and cancel, leaving no
ledger entry once both have run (an open increment there has changed the
count, which the call-level contract does not see mid-call: it is
stated at the call's boundary). On a persistent or stuck count, which
`TempSafeRc` also admits, each leaves the count as it is and records
nothing (`rawCount` reads none). At a frozen tracked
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
- These predicates on the next steps are unaffected, for an argument
  at a frozen count: `Headroom` (`Headroom.tempProject`:
  the open `skippedInc` makes the argument `Undercounts`, which the bound
  consults only above `LEAN_RC_STICKY`), `DropLedgerOK`
  (`DropLedgerOK.tempProject`: a frozen count has no logical count, so
  no drop exhausts it), and `StaleOnly` of every other object
  (`StaleOnly.tempProject`); `StaleOnly` of the argument itself is
  asked only of an exclusive object, at the count 1
  (`rcKind_frozen_ne_one`).
- `BigTempQuiet.project`: under the interference assumption for
  big-number calls (`BigTempQuiet`, trusted: docs/TRUST.md), every state
  of the window projects onto a state with the temporaries the call
  holds erased, from the threads' references and the call's own
  (`mine`) alike (those stored in its own objects stay, with their
  `skippedInc`, `tempSkips_split`), and the
  ownership discipline's partition of the references, its `skipped`
  clause and what the other threads reach (`Accessible`) are unaffected
  too.

The projection is of the named predicates, not of every condition a
step may test: what the call itself reaches (`CallAccessible`, which
`OwnStep` tests) can lose the argument when the open temporary is its
only root, which is harmless at call granularity, where the call's own
steps are the contract's.

In `RelySteps.lean`'s interference model, whose steps are whole
primitives but for another thread's drop, split at its test
(`PendStep.relCheck`, `PendStep.relCommit`), the assumption's first
clause does not follow either: a drop checked before the count froze
commits after, which moves it from `LEAN_RC_STICKY` to
`LEAN_RC_STICKY + 1`, into the sticky-drop band (`RelMove`), as in the
atomic model below whole primitives (`RelyRC.lean`'s `RCEnvStep`, under
the relaxed `m_rc` premise, `RCEnvStep.commitDec`, within the headroom
bound). What follows there, for an argument the caller protects, is the
band: from a state of the ownership discipline a frozen count stays at
or below `LEAN_RC_STICKY_DROP`, above `LEAN_RC_STUCK_ST`, its releases in
flight at most `threadBound` (`GRun.frozen`), so no drop of it frees it.
There a later temporary increment writes while its drop still skips, so
the call no longer leaves the count as it was; and above the frozen band
an open `skippedInc` makes `Headroom` bound the pending drops
(`Undercounts`), which the erased state does not
(`tests/LeanObjectModelTests/BigTemp.lean`). So the assumption asks that
the argument stay frozen through the temporaries' checks. That is
stronger than needed (a commit into the sticky-drop band with no
temporary increment after it, and no pending drop left, would be
harmless), deliberately: it is a condition on each state, not on the
rest of the call. A marking resets no frozen count by `lean_mark_mt`
(it resets only the counts it marks, `isUnshared`), but
`lean_mark_persistent` writes 0 over any count it marks, a frozen one
included; a window with that write fails the first clause, and in the
whole-primitive model a marking marks no protected object
(`EnvStepP.mark`).

At a live count, where that assumption fails, `BigTempLive.lean` records
what each temporary step did instead, and erases up to the residue a
skipped drop after a written increment leaves.

A temporary the call has stored in an object of its own
(`lean_nat_big_div` of a frozen `a < b` puts its reference to `a` in a
private pair, built and dropped within the call) is a heap edge, not
one of the call's references: the window admits such a state, the
stored temporaries counted by the owning edges to `a` from objects the
call holds exclusively (`GlobalExclusive`; `ownedEdgesFrom`, a slot
less its `stale` entries: a `stale` slot's reference is not the
object's, so not a stored temporary), and the projection keeps them,
each edge with its `skippedInc` (no thread holds the reference, so
there is none to remove). When the call drops the object, the drop's
`skippedDrop` closes the pair, which the projection then erases; at the
call's boundary nothing is stored and every temporary is erased.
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
docs/TRUST.md), for an argument `a` frozen at the call's entry, over the
states `win` of the call's run, each with the temporary steps the call
has made on `a` by then (`p.2`: its temporary references alone, not a
reference it keeps or returns, which its contract records, `SharedBig`;
a `TempWord`, so never more drops than increments):
- `a` stays an object at a frozen tracked count (`rcKind = .mtFrozen`),
  outside the deletion worklist, through the temporaries' checks: no
  other thread's committed drop moves it into the sticky-drop band;
- the temporaries are private: the ones open are among the call's own
  references (`mine`), which no other thread consumes, or stored in
  objects the call holds exclusively (`stored p`, the objects at which
  the call has stored them, given with the window: the state does not
  say which of the call's references to `a`, held or stored, are
  temporaries; the owning edges to `a` from them, `ownedEdgesFrom`, at
  most the open temporaries), and the ledger holds the skips they
  recorded (`tempSkips`), with the others. That
  each of the call's temporary checks found the count frozen and skipped
  (under the relaxed `m_rc` premise a check could read a count from
  before it froze, and write), so that these entries are the call's own
  steps' and not another thread's alike ones, is part of the assumption:
  the predicate on states cannot check it.
The states include those at which the call has stored a temporary in
an object of its own (a private pair, say, built and dropped within the
call); its reference is then that object's edge to `a`.
No separate clause on marking: `lean_mark_mt` resets only counts it
marks, single-threaded or stuck ones (`isUnshared`), never a frozen one,
and `lean_mark_persistent`'s write of 0 over a frozen argument is
excluded by the first clause. `BigTempQuiet.project` also needs the
call's references to `a` among the threads' (`mine a ≤ held a`), which
the ownership discipline gives (`Discipline.held_ge`). -/
def BigTempQuiet (a : Nat) (win : List (RunState × List Bool))
    (stored : RunState × List Bool → List Nat) : Prop :=
  ∀ p ∈ win,
    (∃ o, p.1.g.V.heap a = some o ∧ rcKind o.1.rc = .mtFrozen) ∧ a ∉ p.1.g.D ∧
    TempWord p.2 ∧
    ((stored p).Nodup ∧
      (∀ q ∈ stored p, GlobalExclusive p.1.g.V.heap p.1.g.held p.1.mine p.1.g.L q) ∧
      ownedEdgesFrom p.1.g.V.heap p.1.g.L (stored p) a ≤ (tempExcess p.2).toNat ∧
      (tempExcess p.2).toNat ≤ p.1.mine a + ownedEdgesFrom p.1.g.V.heap p.1.g.L (stored p) a) ∧
    ∃ L₀, p.1.g.L.Perm (L₀ ++ tempSkips a p.2)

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
theorem Headroom.tempProject {a : Nat} {w : List Bool} {o : Obj} {S : Nat → Nat}
    (ho : H a = some o) (hf : rcKind o.1.rc = .mtFrozen) :
    Headroom H (L ++ tempSkips a w) D S ↔ Headroom H L D S := by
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

/-- What owning edges reach depends on the ledger only through its
`stale` entries. -/
theorem OwnedReach.congr_stale {H : LeanHeap} {L L' : List InFlight} {P roots roots' : Nat → Prop}
    (hs : ∀ y x, L.count (.stale y x) = L'.count (.stale y x)) (hr : ∀ r, roots r → roots' r)
    {x : Nat} (h : OwnedReach H L P roots x) : OwnedReach H L' P roots' x := by
  induction h with
  | root h => exact .root (hr _ h)
  | edge _ ho hlt hP ih => exact .edge ih ho (by rw [← hs]; exact hlt) hP

/-- A temporary's excess, nonnegative for a `TempWord`. -/
theorem TempWord.excess_nonneg {w : List Bool} (h : TempWord w) : 0 ≤ tempExcess w := by
  have := (h w.length).1; rwa [List.take_length] at this

theorem count_skippedInc_tempSkips (a : Nat) (w : List Bool) :
    (tempSkips a w).count (.skippedInc a) = w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [tempSkips] at ih ⊢ <;> omega

theorem count_skippedDrop_tempSkips (a : Nat) (w : List Bool) :
    (tempSkips a w).count (.skippedDrop a) = w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [tempSkips] at ih ⊢ <;> omega

/-- `k` of a word's open increments set apart: the skips are those of
`k` increments and of a word with `k` fewer open, its increments
first. -/
theorem tempSkips_split {a k : Nat} {w : List Bool} (hk : (k : Int) ≤ tempExcess w) :
    (tempSkips a w).Perm (List.replicate k (.skippedInc a) ++
        tempSkips a (List.replicate (w.count true - k) true ++ List.replicate (w.count false) false)) ∧
      tempExcess (List.replicate (w.count true - k) true ++ List.replicate (w.count false) false) =
        tempExcess w - k := by
  have hki : k ≤ w.count true := by unfold tempExcess at hk; omega
  have hct : (List.replicate (w.count true - k) true ++ List.replicate (w.count false) false).count true =
      w.count true - k := by simp [List.count_replicate]
  have hcf : (List.replicate (w.count true - k) true ++ List.replicate (w.count false) false).count false =
      w.count false := by simp [List.count_replicate]
  refine ⟨List.perm_iff_count.mpr fun x => ?_, ?_⟩
  · rw [List.count_append, List.count_replicate]
    by_cases e1 : x = .skippedInc a
    · subst e1
      rw [count_skippedInc_tempSkips, count_skippedInc_tempSkips, hct]; simp; omega
    · by_cases e2 : x = .skippedDrop a
      · subst e2
        rw [count_skippedDrop_tempSkips, count_skippedDrop_tempSkips, hcf]; simp
      · rw [count_tempSkips_of_ne e1 e2, count_tempSkips_of_ne e1 e2]
        simp only [beq_iff_eq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm e1))]
  · unfold tempExcess; rw [hct, hcf]; omega

/-- The projection of one state `s` of the RC-step model, the call's
temporaries on `a` being the steps `w` (`m` references open), the ledger
`L₀ ++ tempSkips a w` up to order: `BigTempQuiet.project`'s conclusions,
for any `L₀`. -/
theorem RunState.tempProject {a : Nat} (s : RunState) (w : List Bool) {L₀ : List InFlight}
    {o : Obj} (m : Nat) (hmw : (tempExcess w).toNat = m) (ho : s.g.V.heap a = some o)
    (hf : rcKind o.1.rc = .mtFrozen) (hD : a ∉ s.g.D) (hk : 0 ≤ tempExcess w)
    (hm : (tempExcess w).toNat ≤ s.mine a) (hL : s.g.L.Perm (L₀ ++ tempSkips a w))
    (hmine : s.mine a ≤ s.g.held a) :
    let e := fun c => if c = a then m else 0
    let s' : RunState := ⟨{ s.g with held := fun c => s.g.held c - e c, L := L₀ },
      fun c => s.mine c - e c, s.mineTok, s.hfTok, s.callWin⟩
    (s.g.Inv ↔ s'.g.Inv) ∧
    (∀ S, Headroom s.g.V.heap s.g.L s.g.D S ↔ Headroom s'.g.V.heap s'.g.L s'.g.D S) ∧
    (∀ b, DropLedgerOK s.g.L s.g.V.heap b ↔ DropLedgerOK s'.g.L s'.g.V.heap b) ∧
    (∀ c, c ≠ a → (StaleOnly s.g.L c ↔ StaleOnly s'.g.L c)) ∧
    (∀ x q, x + s.mine q ≤ s.g.held q ↔ x + s'.mine q ≤ s'.g.held q) ∧
    (∀ c o, s.g.V.heap c = some o →
      ((0 < s.g.L.count (.skippedInc c) → o.1.rc ≤ Layout.rcStickyDrop) ↔
        (0 < s'.g.L.count (.skippedInc c) → o.1.rc ≤ Layout.rcStickyDrop))) ∧
    (∀ hf x, Accessible hf s x ↔ Accessible hf s' x) := by
  subst hmw
  have hheld : s.g.held = fun c => (s.g.held c - if c = a then (tempExcess w).toNat else 0) +
      if c = a then (tempExcess w).toNat else 0 := funext fun c => by
    by_cases e : c = a
    · subst e; simp only [ite_true]; omega
    · simp [e]
  have hst : ∀ y x, s.g.L.count (.stale y x) = L₀.count (.stale y x) := fun y x => by
    rw [hL.count_eq, List.count_append, count_tempSkips_of_ne (by simp) (by simp), Nat.add_zero]
  have hsplit : ∀ x q, x + s.mine q ≤ s.g.held q ↔
      x + (s.mine q - if q = a then (tempExcess w).toNat else 0) ≤
        s.g.held q - if q = a then (tempExcess w).toNat else 0 := fun x q => by
    by_cases e : q = a
    · subst e; simp only [ite_true]; omega
    · simp [e]
  refine ⟨?_, ?_, fun b => ?_, fun c hc => ?_, hsplit, fun c oc hc => ?_, fun hf x => ?_⟩
  · show GlobalInv _ _ _ _ ↔ GlobalInv _ _ _ _
    rw [show GlobalInv s.g.V s.g.held s.g.L s.g.D ↔
        GlobalInv s.g.V s.g.held (L₀ ++ tempSkips a w) s.g.D from
      ⟨fun h => ⟨h.1.perm hL, h.2⟩, fun h => ⟨h.1.perm hL.symm, h.2⟩⟩]
    conv => lhs; rw [hheld]
    exact GlobalInv.tempProject hk (by simp [ho]) hD
  · intro S
    have e : Headroom s.g.V.heap s.g.L s.g.D S ↔
        Headroom s.g.V.heap (L₀ ++ tempSkips a w) s.g.D S := by
      unfold Headroom Undercounts; simp only [hL.count_eq, hL.mem_iff]
    rw [e]; exact Headroom.tempProject ho hf
  · have e : DropLedgerOK s.g.L s.g.V.heap b ↔
        DropLedgerOK (L₀ ++ tempSkips a w) s.g.V.heap b := by
      unfold DropLedgerOK; simp only [hL.mem_iff]
    rw [e]; exact DropLedgerOK.tempProject ho hf
  · have e : StaleOnly s.g.L c ↔ StaleOnly (L₀ ++ tempSkips a w) c := by
      unfold StaleOnly; simp only [hL.mem_iff]
    rw [e]; exact StaleOnly.tempProject hc
  · show _ ↔ (0 < L₀.count _ → _)
    by_cases e : c = a
    · subst e; rw [ho] at hc; cases hc
      have h1 := (rcKind_frozen_iff.mp hf).2
      have h2 : Layout.rcSticky ≤ Layout.rcStickyDrop := by decide
      exact ⟨fun _ _ => by omega, fun _ _ => by omega⟩
    · rw [hL.count_eq, List.count_append, count_tempSkips_of_ne (by simp [e]) (by simp), Nat.add_zero]
  · have hroots : ∀ r, (s.mine r + hf r < s.g.held r ∨
        (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) ↔
        ((s.mine r - if r = a then (tempExcess w).toNat else 0) + hf r <
          (s.g.held r - if r = a then (tempExcess w).toNat else 0) ∨
        (∃ o, s.g.V.heap r = some o ∧ o.1.rc = 0) ∧ r ∉ s.g.D) := fun r => by
      refine or_congr ?_ Iff.rfl
      have := hsplit (hf r + 1) r
      constructor <;> intro h <;> omega
    exact ⟨fun h => h.congr_stale hst fun r hr => (hroots r).mp hr,
      fun h => h.congr_stale (fun y x => (hst y x).symm) fun r hr => (hroots r).mpr hr⟩

/-- **Under the interference assumption, every state of a big-number
call's window projects onto one without the call's temporaries on `a`
that it holds**: the state `s'` with the ledger `L'`, the remainder
`L₀` (the window's, up to order, with the temporaries' skips removed
and every other entry kept: the other threads' skips, `stale` edges,
`reset` corrections) followed by one `skippedInc` per stored owning
edge (`k` of them),
and the open temporaries the call holds removed from both the threads'
references and the call's own. Those it has stored in objects of its
own (`P`, the window's `stored p`, `k` owning edges to `a`:
`lean_nat_big_div`'s private pair) stay, as
heap edges, each with its `skippedInc`: their references are no thread's
to remove. The invariant holds in one exactly when in the other, and so do
the headroom bound, every drop's ledger condition, `StaleOnly` of every
object but `a`, the ownership discipline's partition of the references
(`x + mine q ≤ held q`, with `x` the caller's, a consumed amount or the
pending increments: `Discipline.held_ge`, `Discipline.committed`,
`OtherStep`'s), its `skipped` clause, and what the other threads reach
(`Accessible`). With nothing stored (`P = []`, at the call's boundary)
every temporary is erased. -/
theorem BigTempQuiet.project {a : Nat} {win : List (RunState × List Bool)}
    {stored : RunState × List Bool → List Nat}
    (hq : BigTempQuiet a win stored) {p : RunState × List Bool} (hp : p ∈ win)
    (hmine : p.1.mine a ≤ p.1.g.held a) :
    ∃ L₀ P, P = stored p ∧ p.1.g.L.Perm (L₀ ++ tempSkips a p.2) ∧
      (∀ x, x ∉ tempSkips a p.2 → L₀.count x = p.1.g.L.count x) ∧
      P.Nodup ∧ (∀ q ∈ P, GlobalExclusive p.1.g.V.heap p.1.g.held p.1.mine p.1.g.L q) ∧
      ownedEdgesFrom p.1.g.V.heap p.1.g.L P a ≤ (tempExcess p.2).toNat ∧
      (tempExcess p.2).toNat ≤ p.1.mine a + ownedEdgesFrom p.1.g.V.heap p.1.g.L P a ∧
      let k := ownedEdgesFrom p.1.g.V.heap p.1.g.L P a
      let e := fun c => if c = a then (tempExcess p.2).toNat - k else 0
      let L' := L₀ ++ List.replicate k (.skippedInc a)
      let s' : RunState := ⟨{ p.1.g with held := fun c => p.1.g.held c - e c, L := L' },
        fun c => p.1.mine c - e c, p.1.mineTok, p.1.hfTok, p.1.callWin⟩
      (p.1.g.Inv ↔ s'.g.Inv) ∧
      (∀ S, Headroom p.1.g.V.heap p.1.g.L p.1.g.D S ↔ Headroom s'.g.V.heap s'.g.L s'.g.D S) ∧
      (∀ b, DropLedgerOK p.1.g.L p.1.g.V.heap b ↔ DropLedgerOK s'.g.L s'.g.V.heap b) ∧
      (∀ c, c ≠ a → (StaleOnly p.1.g.L c ↔ StaleOnly s'.g.L c)) ∧
      (∀ x q, x + p.1.mine q ≤ p.1.g.held q ↔ x + s'.mine q ≤ s'.g.held q) ∧
      (∀ c o, p.1.g.V.heap c = some o →
        ((0 < p.1.g.L.count (.skippedInc c) → o.1.rc ≤ Layout.rcStickyDrop) ↔
          (0 < s'.g.L.count (.skippedInc c) → o.1.rc ≤ Layout.rcStickyDrop))) ∧
      (∀ hf x, Accessible hf p.1 x ↔ Accessible hf s' x) := by
  obtain ⟨⟨o, ho, hf⟩, hD, hw, ⟨hPnd, hPex, hk1, hk2⟩, ⟨L₀, hL⟩⟩ := hq p hp
  generalize hPe : stored p = P at hPnd hPex hk1 hk2
  have hk := hw.excess_nonneg
  have ht := Int.toNat_of_nonneg hk
  obtain ⟨hperm, hex⟩ := tempSkips_split (a := a) (k := ownedEdgesFrom p.1.g.V.heap p.1.g.L P a) (w := p.2)
    (by omega)
  have hL' : p.1.g.L.Perm ((L₀ ++ List.replicate (ownedEdgesFrom p.1.g.V.heap p.1.g.L P a) (.skippedInc a)) ++
      tempSkips a (List.replicate (p.2.count true - ownedEdgesFrom p.1.g.V.heap p.1.g.L P a) true ++
        List.replicate (p.2.count false) false)) := hL.trans (by
    rw [List.append_assoc]; exact hperm.append_left L₀)
  have hk' : 0 ≤ tempExcess (List.replicate (p.2.count true - ownedEdgesFrom p.1.g.V.heap p.1.g.L P a) true ++
      List.replicate (p.2.count false) false) := by rw [hex]; omega
  have hm' : (tempExcess (List.replicate (p.2.count true - ownedEdgesFrom p.1.g.V.heap p.1.g.L P a) true ++
      List.replicate (p.2.count false) false)).toNat = (tempExcess p.2).toNat - ownedEdgesFrom p.1.g.V.heap p.1.g.L P a := by
    rw [hex]; omega
  refine ⟨L₀, P, rfl, hL, fun x hx => ?_, hPnd, hPex, hk1, hk2,
    RunState.tempProject p.1 _ _ hm' ho hf hD hk' (by rw [hm']; omega) hL' hmine⟩
  rw [hL.count_eq, List.count_append, List.count_eq_zero_of_not_mem hx, Nat.add_zero]

/-! ## The frozen count under the ownership discipline

In the interference model of `RelySteps.lean`, where the call's own
steps (`OwnStep`) and the other threads' (`OtherStep`) are whole
primitives but for another thread's drop, split at its test
(`PendStep.relCheck`, `relCommit`), a frozen count of a protected
object stays in the never-freed band, at or below
`LEAN_RC_STICKY_DROP` and above `LEAN_RC_STUCK_ST` (`NeverFreedBand`):
with its releases in flight it stays at or below `LEAN_RC_STICKY_DROP`
(`GState.FrozenBound`), as every step keeps that bound
(`GState.KeepsBound`: an `MtMove` never raises a count at or below
`LEAN_RC_STICKY_DROP`, a release's commit moves one from the releases in
flight to the count, and no release's check passes there), and a frozen
count starts it, its releases in flight at most `threadBound`, the
sticky-drop band's width (`GState.PendingWF.pendRel_le`). It does not stay
frozen: a release checked before the count froze commits after
(`RelMove`). -/

section Discipline

variable {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}

/-- A count move keeps a frozen count frozen. -/
theorem MtMove.frozen {rc rc' : Int} (hm : MtMove rc rc') (h : rcKind rc = .mtFrozen) :
    rcKind rc' = .mtFrozen := by
  obtain ⟨hl, hh⟩ := rcKind_frozen_iff.mp h
  have h0 : Layout.rcSticky < 0 := by decide
  have hsd : Layout.rcSticky ≤ Layout.rcStickyDrop := by decide
  obtain ⟨-, e, hle⟩ := hm (by omega)
  have := hle (by omega)
  refine rcKind_frozen_iff.mpr ⟨?_, by omega⟩
  rcases e with rfl | e
  · exact hl
  · exact e

/-- **The never-freed band**: a multi-threaded count above
`LEAN_RC_STUCK_ST` at or below `LEAN_RC_STICKY_DROP` (frozen or
sticky-drop), where `lean_dec_ref_cold`'s `lean_is_never_freed` test
passes, so a drop writes nothing. -/
def NeverFreedBand (rc : Int) : Prop := Layout.rcStuckSt < rc ∧ rc ≤ Layout.rcStickyDrop

theorem NeverFreedBand.of_frozen {rc : Int} (h : rcKind rc = .mtFrozen) : NeverFreedBand rc := by
  obtain ⟨hl, hh⟩ := rcKind_frozen_iff.mp h
  have : Layout.rcSticky ≤ Layout.rcStickyDrop := by decide
  exact ⟨hl, by omega⟩

/-- A drop in the never-freed band writes nothing. -/
theorem decRef_band {rc : Int} (h : NeverFreedBand rc) : decRef rc = some rc := by
  obtain ⟨hl, hh⟩ := h
  have : Layout.rcStickyDrop < 0 := by decide
  unfold decRef decRefCold
  split
  · exfalso; omega
  split
  · split
    · split
      · rfl
      · next hn => exact absurd (.inr hh) hn
    · exfalso; omega
  · exfalso; omega

/-- Drops in the never-freed band write nothing. -/
theorem decN_band {rc : Int} (h : NeverFreedBand rc) (k : Nat) : decN rc k = some rc := by
  induction k with
  | zero => rfl
  | succ k ih => simp [decN, ih, decRef_band h]

/-- A drop that leaves a frozen count found it: a positive count stays
positive, a tracked multi-threaded one is raised above the frozen band, and
the rest are kept. -/
theorem decRef_frozen_back {rc rc' : Int} (h : decRef rc = some rc') (hf : rcKind rc' = .mtFrozen) :
    rc' = rc := by
  obtain ⟨hl, hh⟩ := rcKind_frozen_iff.mp hf
  have : Layout.rcSticky < Layout.rcStickyDrop := by decide
  have : Layout.rcStickyDrop < 0 := by decide
  unfold decRef decRefCold at h
  split at h
  · cases h; omega
  split at h
  · split at h
    · split at h
      · cases h; rfl
      split at h
      · cases h; omega
      · cases h
    · cases h
  · cases h; rfl

/-- Drops that leave a frozen count found it. -/
theorem decN_frozen_back {rc r : Int} {k : Nat} (h : decN rc k = some r) (hf : rcKind r = .mtFrozen) :
    rc = r := by
  induction k generalizing r with
  | zero => cases h; rfl
  | succ k ih =>
    simp only [decN] at h
    cases e : decN rc k with
    | none => rw [e] at h; cases h
    | some r₀ =>
      rw [e, Option.bind_some] at h
      have := decRef_frozen_back h hf
      subst this
      exact ih e hf

/-- **A protected count's bound**: allocated, above `LEAN_RC_STUCK_ST`, and
at or below `LEAN_RC_STICKY_DROP` with its releases in flight
(`GState.pendRel`) committed (not trusted: a proof device). -/
def GState.FrozenBound (g : GState) (a : Nat) : Prop :=
  ∃ o, g.V.heap a = some o ∧ Layout.rcStuckSt < o.1.rc ∧ o.1.rc + g.pendRel a ≤ Layout.rcStickyDrop

/-- A frozen count is bounded: its releases in flight are at most
`threadBound`, the sticky-drop band's width. -/
theorem GState.FrozenBound.of_frozen {g : GState} (hw : g.PendingWF) {a : Nat} {o : Obj}
    (ho : g.V.heap a = some o) (hfz : rcKind o.1.rc = .mtFrozen) : g.FrozenBound a := by
  obtain ⟨hl, hh⟩ := rcKind_frozen_iff.mp hfz
  have hth : Layout.rcSticky + (threadBound : Int) = Layout.rcStickyDrop := by decide
  have := hw.pendRel_le a
  exact ⟨o, ho, hl, by omega⟩

/-- A bounded count is in the never-freed band. -/
theorem GState.FrozenBound.band {g : GState} {a : Nat} (h : g.FrozenBound a) :
    ∃ o, g.V.heap a = some o ∧ NeverFreedBand o.1.rc := by
  obtain ⟨o, ho, hl, hle⟩ := h
  exact ⟨o, ho, hl, by omega⟩

/-- A step that keeps every bound (`GState.KeepsBound`), moves a protected
count as `Rely` allows and leaves the operations in flight well formed keeps
a protected count's bound. -/
theorem GState.FrozenBound.step {g g' : GState} {held : Nat → Nat} {a : Nat}
    (hb : g.FrozenBound a) (hq : Q a) (hr : Rely Q held g.V.heap g'.V.heap)
    (hk : g.KeepsBound g') (hw' : g'.PendingWF) (hlive : (g'.V.heap a).isSome) :
    g'.FrozenBound a := by
  obtain ⟨o, ho, hst, hle⟩ := hb
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hlive
  have hneg : o.1.rc < 0 := by
    have : Layout.rcStickyDrop < 0 := by decide
    omega
  have hc := ((hr a hq).2 o o' ho ho').2
  unfold RelyCount at hc
  split at hc
  · obtain ⟨hst', hneg', -⟩ := hc
    refine ⟨o', ho', hst', ?_⟩
    have hth : Layout.rcSticky + (threadBound : Int) = Layout.rcStickyDrop := by decide
    have := hw'.pendRel_le a
    rcases hk a o o' ho ho' (.inr hle) with h | h | h <;> omega
  · next hn => exact absurd ⟨hst, hneg⟩ hn

/-- **Another thread's step keeps a protected count's bound**: its count
moves by `CountMove` (an `MtMove`, or a release's commit, which spends one
of its releases in flight), and a release's check passes only above
`LEAN_RC_STICKY_DROP`. -/
theorem OtherStep.frozenBound {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) (hb : s.g.FrozenBound a) : s'.g.FrozenBound a := by
  obtain ⟨hr, hd', -⟩ := h.discipline hd
  exact hb.step hq hr h.1.keepsBound hd'.pendWF (hd'.present a hq)

/-- **The call's own step keeps a protected count's bound.** -/
theorem OwnStep.frozenBound {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) (hb : s.g.FrozenBound a) : s'.g.FrozenBound a := by
  obtain ⟨hr, hd', -⟩ := h.discipline hd
  exact hb.step hq hr h.envStep.keepsBound hd'.pendWF (hd'.present a hq)

/-- **The call's own step keeps a frozen protected object frozen**: it
commits no release. -/
theorem OwnStep.frozen {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) {o : Obj} (ho : s.g.V.heap a = some o)
    (hfz : rcKind o.1.rc = .mtFrozen) :
    ∃ o', s'.g.V.heap a = some o' ∧ rcKind o'.1.rc = .mtFrozen := by
  have hd' := (h.discipline hd).2.1
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hd'.present a hq)
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · exact ⟨o, by rw [hw.step.heap_eq_of hq]; exact ho, hfz⟩
  rcases hF.cases ho ho' with ⟨-, hmv, -⟩ | ⟨hnq, -⟩ | ⟨-, hw⟩
  · exact ⟨o', ho', hmv.frozen hfz⟩
  · exact absurd hq hnq
  · exact absurd hq hw.notQ

/-- **Along a run of the call among other threads, from a state of the
ownership discipline, a protected count's bound holds at every point**
(`GState.FrozenBound`: above `LEAN_RC_STUCK_ST`, and at or below
`LEAN_RC_STICKY_DROP` with its releases in flight committed), the object
outside the deletion worklist. This composes over run segments, unlike
the band it gives (`GRun.frozen`): a count at `LEAN_RC_STICKY_DROP` with a
release in flight is in the band but not bounded. -/
theorem GRun.frozenBound {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => OwnStep A Ψ Q hf c p s s') (fun c p s s' => OtherStep A Ψ Q hf c p s s')
      c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) (hb : s.g.FrozenBound a) :
    s'.g.FrozenBound a ∧ a ∉ s'.g.D := by
  induction h with
  | done => exact ⟨hb, hd.notDeleting a hq⟩
  | own hs _ ih => exact ih (hs.discipline hd).2.1 (hs.frozenBound hd hq hb)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.frozenBound hd hq hb)

/-- **Along a run of the call among other threads, from a state of the
ownership discipline, a frozen protected object stays in the never-freed
band** (`NeverFreedBand`: at or below `LEAN_RC_STICKY_DROP`, so no drop of
it frees it), outside the deletion worklist (`GRun.frozenBound`). From
this premise alone it need not stay frozen: a release checked before the
count froze commits after (`RelMove`). It stays frozen (`rcKind =
.mtFrozen`, `BigTempQuiet`'s first clause) when its count with its
releases in flight is at most `LEAN_RC_STICKY` at entry
(`GState.FrozenSum`), as for a frozen count with no release in flight:
`GRun.frozen_stays` (FrozenSum.lean). -/
theorem GRun.frozen {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => OwnStep A Ψ Q hf c p s s') (fun c p s s' => OtherStep A Ψ Q hf c p s s')
      c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) {o : Obj} (ho : s.g.V.heap a = some o)
    (hfz : rcKind o.1.rc = .mtFrozen) :
    (∃ o', s'.g.V.heap a = some o' ∧ NeverFreedBand o'.1.rc) ∧ a ∉ s'.g.D :=
  let ⟨hb, hD⟩ := h.frozenBound hd hq (.of_frozen hd.pendWF ho hfz)
  ⟨hb.band, hD⟩

end Discipline

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.frozenBound` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.frozenBound : type_of% @OtherStep.frozenBound := @OtherStep.frozenBound

end LeanObjectModel
