/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLiftI
public import LeanObjectModel.MarkPublish

/-!
# A ref exchange's domain derived (REFSWAPDOM-DERIVE)

Not trusted (docs/TRUST.md, *Not trusted*): the structural parts of
`RefSwapDom` derived from the contract's `RefSwapEffect` and the
discipline at the exchange's run state, the rest kept as residual
premises gated to the cases the derivation cannot discharge.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## Retention across one object's change -/

/-- **A path split at one address**: a reach in `H` is one in `H'`,
which agrees with `H` away from `x`, or it passes through `x`, reached in
both, and leaves `x` last by an owning edge to some `z ≠ x`, from which
it reaches its end without returning to `x`. -/
theorem OwnedReach.split_at {H H' : LeanHeap} {L : List InFlight} {roots : Nat → Prop} {x : Nat}
    (hH : ∀ y, y ≠ x → H' y = H y) {c : Nat} (h : OwnedReach H L (fun _ => True) roots c) :
    OwnedReach H' L (fun _ => True) roots c ∨
      (OwnedReach H L (fun _ => True) roots x ∧ OwnedReach H' L (fun _ => True) roots x ∧
        ∃ z o, z ≠ x ∧ H x = some o ∧ L.count (.stale x z) < o.2.refs.count z ∧
          OwnedReach H L (· ≠ x) (· = z) c) := by
  induction h with
  | root h => exact .inl (.root h)
  | @edge y c o hy ho hlt _ ih =>
    by_cases hcx : c = x
    · subst hcx
      rcases ih with h' | ⟨_, h', _⟩
      · by_cases hyx : y = c
        · subst hyx; exact .inl h'
        · exact .inl (.edge h' (by rw [hH y hyx]; exact ho) hlt trivial)
      · exact .inl h'
    · rcases ih with h' | ⟨hx, hx', z, oz, hzx, hoz, hltz, hp⟩
      · by_cases hyx : y = x
        · subst hyx
          exact .inr ⟨hy, h', c, o, hcx, ho, hlt, .root rfl⟩
        · exact .inl (.edge h' (by rw [hH y hyx]; exact ho) hlt trivial)
      · exact .inr ⟨hx, hx', z, oz, hzx, hoz, hltz, .edge hp ho hlt hcx⟩

/-- A reach that never enters `x`, from roots other than `x`, is one in
any heap agreeing away from `x`. -/
theorem OwnedReach.transfer_off {H H' : LeanHeap} {L : List InFlight} {roots : Nat → Prop} {x : Nat}
    (hH : ∀ y, y ≠ x → H' y = H y) (hr : ∀ r, roots r → r ≠ x) {c : Nat}
    (h : OwnedReach H L (· ≠ x) roots c) : OwnedReach H' L (· ≠ x) roots c ∧ c ≠ x := by
  induction h with
  | root h => exact ⟨.root h, hr _ h⟩
  | edge _ ho hlt hp ih => exact ⟨.edge ih.1 (by rw [hH _ ih.2]; exact ho) hlt hp, hp⟩

/-- **Retention kept across a change of one address**: the ledger kept,
the heap retention reads (`GState.logHeap`, its stable slots) kept away
from `x`, and each of `x`'s owning edges on a path that leaves `x` for the
last time kept. -/
theorem StableReach.keep_of_paths {R : Nat → Nat} {g g' : GState} {x a : Nat} (hL : g'.L = g.L)
    (hoff : ∀ y, y ≠ x → g'.logHeap.stable y = g.logHeap.stable y)
    (hx : ∀ z o, z ≠ x → g.logHeap.stable x = some o → g.L.count (.stale x z) < o.2.refs.count z →
      OwnedReach g.logHeap.stable g.L (· ≠ x) (· = z) a →
      ∃ o', g'.logHeap.stable x = some o' ∧ g.L.count (.stale x z) < o'.2.refs.count z)
    (h : StableReach R g a) : StableReach R g' a := by
  show OwnedReach _ _ _ _ a
  rw [hL]
  rcases OwnedReach.split_at hoff h with h' | ⟨-, hx', z, o, hzx, ho, hlt, hp⟩
  · exact h'
  · obtain ⟨o', ho', hlt'⟩ := hx z o hzx ho hlt hp
    have hz : OwnedReach g'.logHeap.stable g.L (fun _ => True) (fun r => 1 ≤ R r) z :=
      .edge hx' ho' hlt' trivial
    refine OwnedReach.trans_roots (roots := (· = z)) (fun r e => by subst e; exact hz) ?_
    exact (OwnedReach.transfer_off hoff (fun r e => by subst e; exact hzx) hp).1.mono_P
      (fun _ _ => trivial) (fun _ h => h)

/-- **Retention along a path avoiding `x` is kept** across a change of
`x`: a path from a root of `R` other than `x` that never visits `x`
(`OwnedReach.transfer_off`). -/
theorem StableReach.keep_of_avoid {R : Nat → Nat} {g g' : GState} {x a : Nat} (hL : g'.L = g.L)
    (hoff : ∀ y, y ≠ x → g'.logHeap.stable y = g.logHeap.stable y)
    (h : OwnedReach g.logHeap.stable g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a) : StableReach R g' a := by
  show OwnedReach _ _ _ _ a
  rw [hL]
  exact (OwnedReach.transfer_off hoff (fun _ h => h.2) h).1.mono_P (fun _ _ => trivial) (fun _ h => h.1)

/-- **Retention through `x`'s new slot is kept** across a change of
`x`: what `R` retains `x` through is still reached after it (the path to
`x` kept, `OwnedReach.split_at`), and an owning edge of `x`'s new body to
`y ≠ x`, from which `a` is reached without returning to `x`
(`OwnedReach.transfer_off`), keeps `a` retained. -/
theorem StableReach.keep_via_new {R : Nat → Nat} {g g' : GState} {x y a : Nat} {o' : Obj}
    (hL : g'.L = g.L) (hoff : ∀ z, z ≠ x → g'.logHeap.stable z = g.logHeap.stable z)
    (hx' : g'.logHeap.stable x = some o') (hsx : StableReach R g x) (hyx : y ≠ x)
    (hlt : g.L.count (.stale x y) < o'.2.refs.count y)
    (hp : OwnedReach g.logHeap.stable g.L (· ≠ x) (· = y) a) : StableReach R g' a := by
  show OwnedReach _ _ _ _ a
  rw [hL]
  have hpre : OwnedReach g'.logHeap.stable g.L (fun _ => True) (fun r => 1 ≤ R r) x := by
    rcases OwnedReach.split_at hoff hsx with h | ⟨-, h, -⟩
    · exact h
    · exact h
  have hy : OwnedReach g'.logHeap.stable g.L (fun _ => True) (fun r => 1 ≤ R r) y :=
    .edge hpre hx' hlt trivial
  refine OwnedReach.trans_roots (roots := (· = y)) (fun r e => by subst e; exact hy) ?_
  exact (OwnedReach.transfer_off hoff (fun r e => by subst e; exact hyx) hp).1.mono_P
    (fun _ _ => trivial) (fun _ h => h)

/-- Retention by a frame `R` that does not retain `x` is kept across a
change of `x` (a stable path through `x` would retain `x`). -/
theorem StableReach.keep_of_not_reach {R : Nat → Nat} {g g' : GState} {x a : Nat} (hL : g'.L = g.L)
    (hoff : ∀ y, y ≠ x → g'.logHeap.stable y = g.logHeap.stable y) (hnx : ¬ StableReach R g x)
    (h : StableReach R g a) : StableReach R g' a := by
  show OwnedReach _ _ _ _ a
  rw [hL]
  rcases OwnedReach.split_at hoff h with h' | ⟨hx, -⟩
  · exact h'
  · exact absurd hx hnx

/-- The heap retention reads, away from the one address a change writes:
the pending operations kept, the heap kept there. -/
theorem GState.logHeap_stable_of_set {g g' : GState} {x y : Nat} {o : Obj}
    (hV : g'.V.heap = g.V.heap.set x o) (hp : g'.pend = g.pend) (hy : y ≠ x) :
    g'.logHeap.stable y = g.logHeap.stable y := by
  simp only [LeanHeap.stable, GState.logHeap, GState.getWin, hV, hp, LeanHeap.set, hy, ↓reduceIte]

/-- The retention heap at an address with no get window open: the heap's
own body there. -/
theorem GState.logHeap_of_getWin_none {g : GState} {x : Nat} (h : g.getWin x = none) :
    g.logHeap x = g.V.heap x := by
  simp only [GState.logHeap, h]

theorem GState.logHeap_of_getWin_some {g : GState} {x w : Nat} (h : g.getWin x = some w) :
    g.logHeap x = (g.V.heap x).map fun o => (o.1, o.2.refill w) := by
  simp only [GState.logHeap, h]

/-- **A ref's slot exchanged keeps retention when no edge on a last exit
from it drops**: the ref's body replaced by `b`, both bodies their own
stable slots, an open get window's saved word kept (`ObjBody.refill`),
and no target `z ≠ x` from which the retained object is reached without
returning to `x` losing a slot. -/
theorem StableReach.keep_set {R : Nat → Nat} {g g' : GState} {x a : Nat} {o : Obj} {b : ObjBody}
    (hV : g'.V.heap = g.V.heap.set x (o.1, b)) (hp : g'.pend = g.pend) (hL : g'.L = g.L)
    (hx : g.V.heap x = some o) (hso : o.2.stable = o.2) (hsb : b.stable = b)
    (hwin : ∀ w, g.getWin x = some w → b.refill w = o.2.refill w)
    (hmono : ∀ z, z ≠ x → OwnedReach g.logHeap.stable g.L (· ≠ x) (· = z) a →
      o.2.refs.count z ≤ b.refs.count z)
    (h : StableReach R g a) : StableReach R g' a := by
  refine StableReach.keep_of_paths (g := g) hL (fun y hy => GState.logHeap_stable_of_set hV hp hy) ?_ h
  have hw' : g'.getWin x = g.getWin x := by simp only [GState.getWin, hp]
  have hx' : g'.V.heap x = some (o.1, b) := by rw [hV]; simp [LeanHeap.set]
  intro z o₁ hzx ho₁ hlt hp'
  cases hw : g.getWin x with
  | none =>
    rw [LeanHeap.stable, GState.logHeap_of_getWin_none hw, hx] at ho₁
    simp only [Option.map_some, Option.some.injEq] at ho₁
    subst ho₁
    refine ⟨(o.1, b), ?_, ?_⟩
    · rw [LeanHeap.stable, GState.logHeap_of_getWin_none (hw'.trans hw), hx']
      simp [hsb]
    · simp only [hso] at hlt; exact Nat.lt_of_lt_of_le hlt (hmono z hzx hp')
  | some w =>
    refine ⟨o₁, ?_, hlt⟩
    rw [LeanHeap.stable, GState.logHeap_of_getWin_some hw, hx] at ho₁
    rw [LeanHeap.stable, GState.logHeap_of_getWin_some (hw'.trans hw), hx']
    simpa [hwin w hw] using ho₁

/-- A one-word ref body is its own stable slots. -/
theorem ObjBody.stable_ref (size v : Nat) : (ObjBody.sealed .ref size [v]).stable = .sealed .ref size [v] :=
  rfl

/-- A null ref slot holds no reference. -/
theorem ObjBody.refs_ref_zero (size z : Nat) : (ObjBody.sealed .ref size [0]).refs.count z = 0 := by
  simp [ObjBody.refs]

/-- **The atomic exchange keeps retention, but on the residual's paths**
(`hkeep`'s discharged cases): an object `R` retains is kept retained
when `R` holds it, when `R` does not retain `x`, when a path from
another of `R`'s roots never visits `x` (`StableReach.keep_of_avoid`),
when it is reached through `x`'s new slot (`StableReach.keep_via_new`: no
get window is open on a non-null slot), on
a put (its old slot is null and, by its window check, no get window is
open on `x`), and when no target `z ≠ x` from which it is reached
without returning to `x` loses a slot. A get window on `x` empties its slot (`noWindow_of_body`),
which only a put's old word is. -/
theorem RetPolicy.keeps_refExchange {Φ : RetPolicy} {g : GState} {x size v v' : Nat} {o : Obj}
    {k : RefOp} (hw : g.PendingWF) (hx : g.V.heap x = some o) (ho : o.2 = .sealed .ref size [v])
    (hk : k.Words v v') (hput : k = .put → ∀ op ∈ g.pend, op.getWord? x = none)
    (hres : k ≠ .put → ∀ P R, (P, R) ∈ Φ → ∀ a oa,
      P a → g.V.heap a = some oa → oa.1.rc < 0 →
      StableReach R g a → R a = 0 → StableReach R g x →
      ¬ OwnedReach g.logHeap.stable g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
      ¬ (∃ y, y ≠ x ∧ g.L.count (.stale x y) < (ObjBody.sealed .ref size [v']).refs.count y ∧
        OwnedReach g.logHeap.stable g.L (· ≠ x) (· = y) a) →
      (∃ z, z ≠ x ∧ (ObjBody.sealed .ref size [v']).refs.count z < o.2.refs.count z ∧
        OwnedReach g.logHeap.stable g.L (· ≠ x) (· = z) a) →
      StableReach R { g with V := { g.V with heap := g.V.heap.set x (o.1, .sealed .ref size [v']) } } a) :
    RetPolicy.Keeps Φ g { g with V := { g.V with heap := g.V.heap.set x (o.1, .sealed .ref size [v']) } } := by
  intro P R hm a oa hP ha hrc hs
  by_cases hRa : 1 ≤ R a
  · exact .root hRa
  replace hRa : R a = 0 := by omega
  have hoff : ∀ y, y ≠ x →
      ({ g with V := { g.V with heap := g.V.heap.set x (o.1, .sealed .ref size [v']) } } : GState).logHeap.stable y =
        g.logHeap.stable y := fun y hy => GState.logHeap_stable_of_set rfl rfl hy
  by_cases hsx : ¬ StableReach R g x
  · exact StableReach.keep_of_not_reach (g := g) rfl hoff hsx hs
  replace hsx := Classical.not_not.mp hsx
  have hso : o.2.stable = o.2 := by rw [ho]; rfl
  by_cases hpk : k = .put
  · subst hpk
    have hnw : g.getWin x = none := List.findSome?_eq_none_iff.mpr (hput rfl)
    refine StableReach.keep_set (g := g) rfl rfl rfl hx hso rfl (fun w e => by rw [hnw] at e; cases e)
      (fun z _ _ => ?_) hs
    rw [ho, hk.1, ObjBody.refs_ref_zero]; exact Nat.zero_le _
  · have hv : v ≠ 0 := by cases k <;> simp_all [RefOp.Words]
    have hnw : g.getWin x = none := by
      cases e : g.getWin x with
      | none => rfl
      | some w =>
        exfalso
        obtain ⟨b, l, hm⟩ := GState.getWin_mem e
        refine hw.noWindow_of_body hx (fun size' e' => hv ?_) _ _ _ hm
        rw [ho] at e'; cases e'; rfl
    by_cases hz : ∃ z, z ≠ x ∧ (ObjBody.sealed .ref size [v']).refs.count z < o.2.refs.count z ∧
        OwnedReach g.logHeap.stable g.L (· ≠ x) (· = z) a
    · by_cases hav : OwnedReach g.logHeap.stable g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a
      · exact StableReach.keep_of_avoid (g := g) rfl hoff hav
      by_cases hnew : ∃ y, y ≠ x ∧ g.L.count (.stale x y) < (ObjBody.sealed .ref size [v']).refs.count y ∧
          OwnedReach g.logHeap.stable g.L (· ≠ x) (· = y) a
      · obtain ⟨y, hyx, hlt, hp⟩ := hnew
        refine StableReach.keep_via_new (g := g) (o' := (o.1, .sealed .ref size [v'])) rfl hoff ?_ hsx hyx
          hlt hp
        have hnw' : ({ g with V := { g.V with heap := g.V.heap.set x (o.1, .sealed .ref size [v']) } } :
            GState).getWin x = none := hnw
        simp [LeanHeap.stable, GState.logHeap_of_getWin_none hnw', LeanHeap.set, ObjBody.stable_ref]
      · exact hres hpk P R hm a oa hP ha hrc hs hRa hsx hav hnew hz
    · refine StableReach.keep_set (g := g) rfl rfl rfl hx hso rfl (fun w e => by rw [hnw] at e; cases e)
        (fun z hzx hp => Nat.le_of_not_lt fun hlt => hz ⟨z, hzx, hlt, hp⟩) hs

/-- A refilled ref slot adds no reference to an unshared object: a get
window's saved word, when not a scalar, is shared (`winWord_shared`). -/
theorem GState.PendingWF.refill_count_le {g : GState} (hw : g.PendingWF) {z w x : Nat} {ob : ObjBody}
    (hwz : g.getWin z = some w) {o : Obj} (hx : g.V.heap x = some o) (hu : isUnshared o.1.rc = true) :
    (ob.refill w).stable.refs.count x ≤ ob.stable.refs.count x := by
  unfold ObjBody.refill
  split
  · next size =>
    rw [ObjBody.stable_ref, ObjBody.ref_refs_count_refWord size 0 w x]
    split
    · next hr =>
      have hs : ¬ IsScalar w := by
        simp only [ObjBody.refWord, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr
        exact hr.1
      by_cases e : x = w
      · subst e
        obtain ⟨o', ho', hu'⟩ := hw.winWord_shared hwz hs
        rw [hx] at ho'; cases ho'; rw [hu] at hu'; cases hu'
      · simp [single, e]
    · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- **The single-threaded store keeps the update's retention rule, but on
the residual's paths** (`hupd`'s discharged cases): an exclusive ref
(the frame holds no reference to it, and every stable slot to it is
stale) is on no checked level's stable path (`StableReach.of_exclusive`);
otherwise an object a checked level `R` retains is kept retained when
`R` holds it, when `R` does not retain `x`, when a path from another of
`R`'s roots never visits `x` (`StableReach.keep_of_avoid`), when it is
reached through `x`'s new slot (`StableReach.keep_via_new`), and when no
target `z ≠ x` from which it is reached without returning to `x` loses
a slot. An unshared ref has no get window open (`getWin_none`). -/
theorem UpdateKeeps.of_refStore {Φ : RetPolicy} {hf : Nat → Nat} {g g' : GState}
    {x size v v' : Nat} {o : Obj} (hw : g.PendingWF) (hx : g.V.heap x = some o)
    (ho : o.2 = .sealed .ref size [v]) (hrc : 0 < o.1.rc)
    (hV : g'.V.heap = g.V.heap.set x (o.1, .sealed .ref size [v'])) (hp : g'.pend = g.pend)
    (hL : g'.L = g.L)
    (hres : ¬ (hf x = 0 ∧ ∀ z oz, g.V.heap z = some oz →
        oz.2.stable.refs.count x ≤ g.L.count (.stale z x)) →
      ∀ P R, (P, R) ∈ Φ → R x ≤ hf x → ∀ a oa,
        P a → g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R g a → R a = 0 → StableReach R g x →
        ¬ OwnedReach g.logHeap.stable g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ g.L.count (.stale x y) < (ObjBody.sealed .ref size [v']).refs.count y ∧
          OwnedReach g.logHeap.stable g.L (· ≠ x) (· = y) a) →
        (∃ z, z ≠ x ∧ (ObjBody.sealed .ref size [v']).refs.count z < o.2.refs.count z ∧
          OwnedReach g.logHeap.stable g.L (· ≠ x) (· = z) a) →
        StableReach R g' a) :
    UpdateKeeps x hf Φ g g' := by
  intro P R hm hRx a oa hP ha hrca hs
  have hu : isUnshared o.1.rc = true := by simp [isUnshared, hrc]
  by_cases hex : hf x = 0 ∧ ∀ z oz, g.V.heap z = some oz →
      oz.2.stable.refs.count x ≤ g.L.count (.stale z x)
  · refine StableReach.of_exclusive (y := x) (by omega) (fun z oz hz => ?_) (fun z hz => ?_) hL hs
    · cases hwz : g.getWin z with
      | none => rw [GState.logHeap_of_getWin_none hwz] at hz; exact hex.2 z oz hz
      | some w =>
        rw [GState.logHeap_of_getWin_some hwz] at hz
        cases hz' : g.V.heap z with
        | none => rw [hz'] at hz; cases hz
        | some oz₀ =>
          rw [hz'] at hz; simp only [Option.map_some, Option.some.injEq] at hz; subst hz
          exact Nat.le_trans (hw.refill_count_le hwz hx hu) (hex.2 z oz₀ hz')
    · simp only [GState.logHeap, GState.getWin, hV, hp, LeanHeap.set, hz, ↓reduceIte]
  by_cases hRa : 1 ≤ R a
  · exact .root hRa
  replace hRa : R a = 0 := by omega
  have hoff : ∀ y, y ≠ x → g'.logHeap.stable y = g.logHeap.stable y :=
    fun y hy => GState.logHeap_stable_of_set hV hp hy
  by_cases hsx : ¬ StableReach R g x
  · exact StableReach.keep_of_not_reach (g := g) hL hoff hsx hs
  replace hsx := Classical.not_not.mp hsx
  by_cases hz : ∃ z, z ≠ x ∧ (ObjBody.sealed .ref size [v']).refs.count z < o.2.refs.count z ∧
      OwnedReach g.logHeap.stable g.L (· ≠ x) (· = z) a
  · by_cases hav : OwnedReach g.logHeap.stable g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a
    · exact StableReach.keep_of_avoid (g := g) hL hoff hav
    by_cases hnew : ∃ y, y ≠ x ∧ g.L.count (.stale x y) < (ObjBody.sealed .ref size [v']).refs.count y ∧
        OwnedReach g.logHeap.stable g.L (· ≠ x) (· = y) a
    · obtain ⟨y, hyx, hlt, hpa⟩ := hnew
      have hnw' : g'.getWin x = none := by
        unfold GState.getWin; rw [hp]; exact hw.getWin_none hx hu
      refine StableReach.keep_via_new (g := g) (o' := (o.1, .sealed .ref size [v'])) hL hoff ?_ hsx hyx hlt hpa
      simp [LeanHeap.stable, GState.logHeap_of_getWin_none hnw', hV, LeanHeap.set, ObjBody.stable_ref]
    · exact hres hex P R hm hRx a oa hP ha hrca hs hRa hsx hav hnew hz
  have hnw := hw.getWin_none hx hu
  exact StableReach.keep_set (g := g) hV hp hL hx (by rw [ho]; rfl) rfl
    (fun w e => by rw [hnw] at e; cases e)
    (fun z hzx hp' => Nat.le_of_not_lt fun hlt => hz ⟨z, hzx, hlt, hp'⟩) hs

/-! ## The residuals' configurations admit no retention -/

/-- **A reach split at its last exit from `x`**: a reach to `c ≠ x` never
visits `x` (from roots other than `x`), or it leaves `x` last by an owning
edge to some `z ≠ x`, from which it reaches `c` without returning. -/
theorem OwnedReach.avoid_or_exit {H : LeanHeap} {L : List InFlight} {roots : Nat → Prop} {x c : Nat}
    (h : OwnedReach H L (fun _ => True) roots c) (hcx : c ≠ x) :
    OwnedReach H L (· ≠ x) (fun r => roots r ∧ r ≠ x) c ∨
      ∃ z o, z ≠ x ∧ H x = some o ∧ L.count (.stale x z) < o.2.refs.count z ∧
        OwnedReach H L (· ≠ x) (· = z) c := by
  induction h with
  | root h => exact .inl (.root ⟨h, hcx⟩)
  | @edge y c o _ ho hlt _ ih =>
    by_cases hyx : y = x
    · subst hyx; exact .inr ⟨c, o, hcx, ho, hlt, .root rfl⟩
    · rcases ih hyx with h' | ⟨z, oz, hzx, hoz, hltz, hp⟩
      · exact .inl (.edge h' ho hlt hcx)
      · exact .inr ⟨z, oz, hzx, hoz, hltz, .edge hp ho hlt hcx⟩

/-- **No retention after a change of `x` in the residuals' configuration**:
the ledger kept, the heap retention reads kept away from `x`, `x`'s body
after it `o'`, an object `a ≠ x`, no path to it from a root of `R`
other than `x` avoiding `x`, and none through an owning
edge of `o'` to a `y ≠ x` from which it is reached without returning to
`x`: `R` retains `a` after the change by no stable path. -/
theorem StableReach.not_of_set {R : Nat → Nat} {g g' : GState} {x a : Nat} {o' : Obj}
    (hL : g'.L = g.L) (hoff : ∀ y, y ≠ x → g'.logHeap.stable y = g.logHeap.stable y)
    (hx' : g'.logHeap.stable x = some o') (hax : a ≠ x)
    (hav : ¬ OwnedReach g.logHeap.stable g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a)
    (hnew : ¬ ∃ y, y ≠ x ∧ g.L.count (.stale x y) < o'.2.refs.count y ∧
      OwnedReach g.logHeap.stable g.L (· ≠ x) (· = y) a) :
    ¬ StableReach R g' a := fun h => by
  have h0 : OwnedReach g'.logHeap.stable g'.L (fun _ => True) (fun r => 1 ≤ R r) a := h
  rw [hL] at h0
  have hoff' : ∀ y, y ≠ x → g.logHeap.stable y = g'.logHeap.stable y := fun y hy => (hoff y hy).symm
  rcases OwnedReach.avoid_or_exit h0 hax with hA | ⟨z, o, hzx, ho, hlt, hp⟩
  · exact hav (OwnedReach.transfer_off hoff' (fun _ h => h.2) hA).1
  · rw [hx'] at ho; cases ho
    exact hnew ⟨z, hzx, hlt, (OwnedReach.transfer_off hoff' (fun r e => by subst e; exact hzx) hp).1⟩

/-- An object reached from `z ≠ x` without visiting `x` is not `x`. -/
theorem OwnedReach.ne_of_avoid {H : LeanHeap} {L : List InFlight} {x z a : Nat} (hzx : z ≠ x)
    (h : OwnedReach H L (· ≠ x) (· = z) a) : a ≠ x :=
  (OwnedReach.transfer_off (H' := H) (fun _ _ => rfl) (fun r e => by subst e; exact hzx) h).2

/-- **`hkeep`'s configuration admits no retention after the exchange**:
at a ref exchange (`RefSwapEffect`), the operations in flight
well-formed, an object `a` with no path from a root of the frame `R`
other than the ref avoiding the ref (so `R` holds no reference to it),
none re-entering through its new slot, and some `z ≠ x` whose slot count the exchange lowers reaching `a`
without the ref: `R` does not retain `a` in the state `RetPolicy.Keeps`
compares with. So `hkeep`'s conditional form (that retention) holds only
where its configuration does not occur
(`RefSwapEffect.keep_resid_iff`). -/
theorem RefSwapEffect.keep_guards_excl {A : AddrProfile} {G : Nat → Prop} {σ : RunState} {k : RefOp}
    {s t : CallState} {x : Nat} (he : RefSwapEffect A G k s x t) (hA : σ.At s) (hw : σ.g.PendingWF)
    {o : Obj} {b : ObjBody} (hox : σ.g.V.heap x = some o) (htb : t.view.heap x = some (o.1, b))
    {R : Nat → Nat} {a : Nat}
    (hav : ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a)
    (hnew : ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
      OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a))
    (hz : ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
      OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) :
    ¬ StableReach R {σ.g with V := {σ.g.V with heap := σ.g.V.heap.set x (o.1, b)}} a := by
  have hH : σ.g.V.heap = s.view.heap := by rw [hA.view]
  obtain ⟨o₀, size, _, v', _, -, ho₀, -, -, -, -, -, -, rfl⟩ := he
  rw [hH] at hox
  rw [hox] at ho₀; cases ho₀
  have hbe : b = .sealed .ref size [v'] := by
    simp only [LeanHeap.set, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htb
    exact htb.2.symm
  subst hbe
  rw [← hH] at hox
  obtain ⟨z, hzx, hlt, hp⟩ := hz
  have hnw : σ.g.getWin x = none := by
    cases e : σ.g.getWin x with
    | none => rfl
    | some w =>
      exfalso
      obtain ⟨_, _, hm⟩ := GState.getWin_mem e
      refine hw.noWindow_of_body hox (fun size' e' => ?_) _ _ _ hm
      rw [e', ObjBody.refs_ref_zero] at hlt; exact Nat.not_lt_zero _ hlt
  have hnw' : ({σ.g with V := {σ.g.V with heap := σ.g.V.heap.set x (o.1, .sealed .ref size [v'])}} :
      GState).getWin x = none := hnw
  exact StableReach.not_of_set (g := σ.g) (o' := (o.1, .sealed .ref size [v'])) rfl
    (fun y hy => GState.logHeap_stable_of_set rfl rfl hy)
    (by simp [LeanHeap.stable, GState.logHeap_of_getWin_none hnw', LeanHeap.set, ObjBody.stable_ref])
    (hp.ne_of_avoid hzx) hav hnew

/-- **`hupd`'s configuration admits no retention after the store**: at a
single-threaded ref's exchange (`RefSwapEffect`, `0 < rc`), the
operations in flight well-formed, an object `a` with no path from a
root of the frame `R` other than the ref avoiding the ref, none
re-entering through its new slot, and some `z ≠ x` whose slot count the
store lowers reaching `a` without the ref: `R` does not retain `a` in
the state `UpdateKeeps` compares with. So `hupd`'s conditional form
holds only where its configuration does not occur
(`RefSwapEffect.upd_resid_iff`). -/
theorem RefSwapEffect.upd_guards_excl {A : AddrProfile} {G : Nat → Prop} {σ : RunState} {k : RefOp}
    {s t : CallState} {x : Nat} (he : RefSwapEffect A G k s x t) (hA : σ.At s) (hw : σ.g.PendingWF)
    {o : Obj} {b : ObjBody} (hox : σ.g.V.heap x = some o) (htb : t.view.heap x = some (o.1, b))
    (hrc : 0 < o.1.rc) {R : Nat → Nat} {a : Nat}
    (hav : ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a)
    (hnew : ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
      OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a))
    (hz : ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
      OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) :
    ¬ StableReach R (σ.liftIn [] t σ.g.raw σ.g.resv).g a := by
  have hH : σ.g.V.heap = s.view.heap := by rw [hA.view]
  obtain ⟨o₀, size, _, v', _, -, ho₀, -, -, -, -, -, -, ht⟩ := he
  have htv : t.view.heap = s.view.heap.set x (o₀.1, .sealed .ref size [v']) := by rw [ht]
  rw [hH] at hox
  rw [hox] at ho₀; cases ho₀
  have hbe : b = .sealed .ref size [v'] := by
    rw [htv] at htb
    simp only [LeanHeap.set, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htb
    exact htb.2.symm
  subst hbe
  rw [← hH] at hox
  obtain ⟨z, hzx, -, hp⟩ := hz
  have hu : isUnshared o.1.rc = true := by simp [isUnshared, hrc]
  have hV : (σ.liftIn [] t σ.g.raw σ.g.resv).g.V.heap = σ.g.V.heap.set x (o.1, .sealed .ref size [v']) := by
    show t.view.heap = _; rw [htv, hH]
  have hnw' : (σ.liftIn [] t σ.g.raw σ.g.resv).g.getWin x = none := hw.getWin_none hox hu
  exact StableReach.not_of_set (g := σ.g) (o' := (o.1, .sealed .ref size [v'])) (List.append_nil _)
    (fun y hy => GState.logHeap_stable_of_set hV rfl hy)
    (by simp [LeanHeap.stable, GState.logHeap_of_getWin_none hnw', hV, LeanHeap.set, ObjBody.stable_ref])
    (hp.ne_of_avoid hzx) hav hnew

/-! ## The exchange's domain -/

/-- **A reached object's last edge**: a root, or reached by an edge from
another reached object. -/
theorem Reachable.last_edge {H : LeanHeap} {roots : Nat → Prop} {x : Nat}
    (h : Reachable H roots x) :
    roots x ∨ ∃ a oa, a ≠ x ∧ Reachable H roots a ∧ H a = some oa ∧ x ∈ oa.2.refs := by
  induction h with
  | root hr => exact .inl hr
  | @edge a b o ha ho hm ih =>
    by_cases hab : a = b
    · subst hab; exact ih
    · exact .inr ⟨a, o, hab, ha, ho, hm⟩

/-- **An edge from an object the call reaches owns its slot**, in the
discipline: the source is visible, so it is no `stale` source
(`DisciplineP.noStale`) and no pending increment's
(`PendingEdgesWF.edge_le`). -/
theorem DisciplineP.ownsEdge_of_callAccessible {Pw Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState}
    (hd : DisciplineP Q Pw hf σ) {a x : Nat} {oa : Obj} (hca : CallAccessible hf σ a)
    (ha : σ.g.V.heap a = some oa) (hm : x ∈ oa.2.refs) : σ.g.OwnsEdge a x := by
  have hv := hca.visible
  have hinc : σ.g.L.count (.edgeInc a x) = 0 :=
    Nat.eq_zero_of_not_pos fun hp => (hd.pendingEdge.edge_le a x hp).2.2.1 hv
  exact ⟨oa, ha, by rw [hd.noStale hv x, hinc]; exact List.count_pos_iff.mpr hm⟩

/-- **A ref exchange's domain, derived** (`RefSwapDom`), from the
contract's `RefSwapEffect` at the run state `σ` at the exchange's call
state, in the discipline, the call idle, and the call's globals rooted
as `CallState.Reads.callAccessible_of_disciplineP` asks. The structural
parts are derived: the shape, the guard, the closure over the stored
word (shared and unmarked by `RefSwapPath` and
`DisciplineP.reach_shared`), the lender check
(`DisciplineP.refSwap_notLender`), a put's window check where no window
can be open (an unshared ref, `GState.PendingWF.getWin_none`) or where
one would be a `Q`-object's not of `Pw` (`DisciplineP.winNotQ`), and the
authority where the stored count is short of the call's, the frame
holds the ref, or the ref keeps no stored reference to itself (an edge
to it from what the call reads, `Reachable.last_edge`). Four residuals
remain, each on the paths the derivation cannot discharge, and exact
(proved: `residuals_of_refSwapDom`; `refSwapDom_iff`):

* `hself` (the single-threaded path, `0 < rc`): a store keeping a
  reference to the ref itself in its slot, the call holding no more of
  it than the store takes in and the caller's frame none: an owning
  edge to it from another object the call reaches;
* `hput` (the atomic path, `rc ≤ 0`, the ref shared by count,
  `isUnshared` false): a put's window check, where a window's object
  is not a `Q`-object outside `Pw`;
* `hkeep` (the atomic path, `rc ≤ 0`, stuck counts included), at a swap
  or take: that no level's protected object sits in the configuration
  where the frame `R` retains it and the ref but does not hold it, no
  path from another of `R`'s roots avoids the ref, none re-enters through
  the ref's new slot, and some `z ≠ x` whose slot count the exchange
  lowers reaches it without the ref. In that configuration the object is
  retained after the exchange by no stable path
  (`RefSwapEffect.keep_guards_excl`), so this is equivalent to its
  retention there (`RefSwapEffect.keep_resid_iff`);
* `hupd` (the single-threaded path, `0 < rc`), at a store into a ref that
  is not exclusive: that no checked level's (`R x ≤ hf x`) protected
  object sits in the same configuration, the store in place of the
  exchange. There it is retained after the store by no stable path
  (`RefSwapEffect.upd_guards_excl`), so this is equivalent to its
  retention there (`RefSwapEffect.upd_resid_iff`). -/
theorem RefSwapEffect.refSwapDom {A : AddrProfile} {Ψ : RetPolicy} {Pw Q G : Nat → Prop}
    {hf : Nat → Nat} {σ : RunState} {k : RefOp} {s t : CallState} {x : Nat}
    (he : RefSwapEffect A G k s x t) (hA : σ.At s) (hd : DisciplineP Q Pw hf σ)
    (hidle : σ.g.CallIdle)
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D)
    (hself : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) → 0 < o.1.rc →
      0 < b.refs.count x → s.held x ≤ b.refs.count x → hf x = 0 →
        ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x)
    (hput : ∀ o, σ.g.V.heap x = some o → o.1.rc ≤ 0 → isUnshared o.1.rc = false →
      (Q x → Pw x) → k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none)
    (hkeep : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      o.1.rc ≤ 0 → k ≠ .put →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a)
    (hupd : ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      0 < o.1.rc →
      ¬ (hf x = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
        oz.2.stable.refs.count x ≤ σ.g.L.count (.stale z x)) →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → R x ≤ hf x → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) :
    RefSwapDom Ψ Q hf s.held σ k x t := by
  intro o b hox htb
  have hH : σ.g.V.heap = s.view.heap := by rw [hA.view]
  have hR := he.reads
  obtain ⟨o₀, size, v, v', rd', -, ho₀, hb0, hk, hpath, hheld, -, -, rfl⟩ := he
  rw [hH] at hox
  rw [hox] at ho₀; cases ho₀
  have hbe : b = .sealed .ref size [v'] := by
    simp only [LeanHeap.set, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htb
    exact htb.2.symm
  subst hbe
  rw [← hH] at hox
  refine ⟨fun hrc => ?_, fun hrc => ?_⟩
  · -- A shared or stuck ref: `RefSwapOK` and a put's window check.
    have hput' : k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none := by
      intro hkp op hop
      cases hu : isUnshared o.1.rc
      · cases e : op.getWord? x with
        | none => rfl
        | some w =>
          cases op with
          | refGet x' w' b' l' =>
            simp only [PendingOp.getWord?] at e
            split at e
            · next hx' =>
              subst hx'
              have := hput o hox hrc hu (hd.winNotQ x' w' b' l' hop) hkp _ hop
              simp [PendingOp.getWord?] at this
            · cases e
          | _ => simp [PendingOp.getWord?] at e
      · have hnw := hd.pendWF.getWin_none hox hu
        exact List.findSome?_eq_none_iff.mp hnw op hop
    refine ⟨⟨⟨size, [v], hb0⟩, hrc, fun y z hy hz => ?_, ?_, hd.refSwap_notLender hox hb0 _⟩, hput'⟩
    · simp only [] at hy
      rw [ObjBody.ref_refs_count_refWord size v v' y] at hy
      split at hy
      · next hw =>
        have hyv : y = v' := by
          by_cases e : y = v'
          · exact e
          · simp [single, e] at hy
        subst hyv
        have hs : ¬ IsScalar y ∧ y ≠ 0 := by
          simp only [ObjBody.refWord, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            bne_iff_ne, ne_eq] at hw
          exact hw
        obtain ⟨o', ho', hu'⟩ : ∃ o', s.view.heap y = some o' ∧ isUnshared o'.1.rc = false := by
          rcases hpath with ⟨-, h0 | hsc | h⟩ | hpos
          · exact absurd h0 hs.2
          · exact absurd hsc hs.1
          · exact h
          · omega
        have hcy : 0 < (ObjBody.sealed .ref size [y]).refs.count y := by
          rw [ObjBody.ref_refs_count_refWord size v y y]; simp [hw, single]
        have hm : 0 < σ.mine y + hf y := by
          have := hheld y; rw [hA.mine]; omega
        obtain ⟨oz, hoz, hu, hnm, -⟩ := hd.reach_shared hidle hm ⟨o', by rw [hH]; exact ho', hu'⟩ z hz
        exact ⟨oz, hoz, hu, hnm⟩
      · cases hy
    · exact RetPolicy.keeps_refExchange hd.pendWF hox hb0 hk hput'
        (fun hkp P R hm a oa hP ha hrca hs hRa hsx hav hnew hz =>
          (hkeep o _ hox htb hrc hkp P R hm a oa hP ha hrca hs hRa hsx hav hnew hz).elim)
  · -- A single-threaded ref: the authority and the update's keep rule.
    refine ⟨?_, UpdateKeeps.of_refStore hd.pendWF hox hb0 hrc (by simp [RunState.liftIn, hH])
      rfl (List.append_nil _) (fun hex P R hm hRx a oa hP ha hrca hs hRa hsx hav hnew hz =>
        (hupd o _ hox htb hrc hex P R hm hRx a oa hP ha hrca hs hRa hsx hav hnew hz).elim)⟩
    by_cases hlt : (ObjBody.sealed .ref size [v']).refs.count x < s.held x
    · exact .inl hlt
    by_cases hfx : 0 < hf x
    · exact .inr (.inl hfx)
    refine .inr (.inr ?_)
    by_cases hcx : 0 < (ObjBody.sealed .ref size [v']).refs.count x
    · exact hself o _ hox htb hrc hcx (by omega) (by omega)
    have hhx : s.held x = 0 := by omega
    have hroots' : ∀ q, 0 < s.held q ∨ G q →
        0 < σ.mine q + hf q ∨ (∃ o, σ.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ σ.g.D := by
      intro q hq
      rcases hq with hq | hq
      · exact .inl (by rw [hA.mine]; omega)
      · rcases hroots q hq with h | h
        · exact .inl (by omega)
        · exact .inr (by rw [hH]; exact h)
    rcases (show Reachable s.view.heap (fun q => 0 < s.held q ∨ G q) x from hR).last_edge with
      hr | ⟨a, oa, hax, hra, hoa, hma⟩
    · rcases hr with hr | hg
      · omega
      · rcases hroots x hg with h | ⟨⟨o', ho', h0⟩, -⟩
        · omega
        · rw [← hH, hox] at ho'; cases ho'; omega
    · obtain ⟨hca, -⟩ := CallState.Reads.callAccessible_of_disciplineP (G := G) (cs := s) hd hH.symm
        hroots' hra
      exact ⟨a, hax, hca, hd.ownsEdge_of_callAccessible hca (by rw [hH]; exact hoa) hma⟩

/-- **The residuals are exact**: conversely, a ref exchange's domain
(`RefSwapDom`) gives each of `RefSwapEffect.refSwapDom`'s four residuals,
at the run state at the exchange's call state. `hself` is the authority's
third disjunct, the first two failing under its gates; `hput` the atomic
path's window check, at the after-lookup the effect supplies
(`RefSwapEffect.heap`); `hkeep` and `hupd` the retention clauses
(`RetPolicy.Keeps`, `UpdateKeeps`), which retain the object after the
change where their configurations admit no such retention
(`RefSwapEffect.keep_guards_excl`, `RefSwapEffect.upd_guards_excl`). So
any premises giving `RefSwapDom` here imply all four; that each is
needed is the tests' `*_fails`
(`tests/LeanObjectModelTests/RefSwapDomDerive.lean`). The premises are
`RefSwapEffect.refSwapDom`'s, so the two read as an iff
(`RefSwapEffect.refSwapDom_iff`); idleness and the roots are not needed
this way. -/
theorem RefSwapEffect.residuals_of_refSwapDom {A : AddrProfile} {Ψ : RetPolicy} {Pw Q G : Nat → Prop}
    {hf : Nat → Nat} {σ : RunState} {k : RefOp} {s t : CallState} {x : Nat}
    (he : RefSwapEffect A G k s x t) (hA : σ.At s) (hd : DisciplineP Q Pw hf σ)
    (_hidle : σ.g.CallIdle)
    (_hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D)
    (h : RefSwapDom Ψ Q hf s.held σ k x t) :
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) → 0 < o.1.rc →
      0 < b.refs.count x → s.held x ≤ b.refs.count x → hf x = 0 →
        ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x) ∧
    (∀ o, σ.g.V.heap x = some o → o.1.rc ≤ 0 → isUnshared o.1.rc = false →
      (Q x → Pw x) → k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none) ∧
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      o.1.rc ≤ 0 → k ≠ .put →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) ∧
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      0 < o.1.rc →
      ¬ (hf x = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
        oz.2.stable.refs.count x ≤ σ.g.L.count (.stale z x)) →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → R x ≤ hf x → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) := by
  refine ⟨fun o b ho hb hrc _ hle hf0 => ?_, fun o ho hrc _ _ hk => ?_,
    fun o b ho hb hrc _ P R hm a oa hP ha hrca hs _ _ hav hnew hz =>
      he.keep_guards_excl hA hd.pendWF ho hb hav hnew hz
        (((h o b ho hb).1 hrc).1.2.2.2.1 P R hm a oa hP ha hrca hs),
    fun o b ho hb hrc _ P R hm hRx a oa hP ha hrca hs _ _ hav hnew hz =>
      he.upd_guards_excl hA hd.pendWF ho hb hrc hav hnew hz
        (((h o b ho hb).2 hrc).2 P R hm hRx a oa hP ha hrca hs)⟩
  · rcases ((h o b ho hb).2 hrc).1 with hlt | hpos | hz
    · omega
    · omega
    · exact hz
  · obtain ⟨o', b, ho', hb⟩ := he.heap
    have e : o' = o := by rw [← hA.view] at ho'; rw [ho] at ho'; cases ho'; rfl
    subst e
    exact ((h o' b ho hb).1 hrc).2 hk

/-- **A ref exchange's domain is exactly its four residuals**, at
`RefSwapEffect.refSwapDom`'s other premises: that theorem one way,
`RefSwapEffect.residuals_of_refSwapDom` the other. -/
theorem RefSwapEffect.refSwapDom_iff {A : AddrProfile} {Ψ : RetPolicy} {Pw Q G : Nat → Prop}
    {hf : Nat → Nat} {σ : RunState} {k : RefOp} {s t : CallState} {x : Nat}
    (he : RefSwapEffect A G k s x t) (hA : σ.At s) (hd : DisciplineP Q Pw hf σ)
    (hidle : σ.g.CallIdle)
    (hroots : ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D) :
    ((∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) → 0 < o.1.rc →
      0 < b.refs.count x → s.held x ≤ b.refs.count x → hf x = 0 →
        ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x) ∧
    (∀ o, σ.g.V.heap x = some o → o.1.rc ≤ 0 → isUnshared o.1.rc = false →
      (Q x → Pw x) → k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none) ∧
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      o.1.rc ≤ 0 → k ≠ .put →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) ∧
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      0 < o.1.rc →
      ¬ (hf x = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
        oz.2.stable.refs.count x ≤ σ.g.L.count (.stale z x)) →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → R x ≤ hf x → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a)) ↔
      RefSwapDom Ψ Q hf s.held σ k x t :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => he.refSwapDom hA hd hidle hroots h1 h2 h3 h4,
    fun h => he.residuals_of_refSwapDom hA hd hidle hroots h⟩

/-- **`hkeep` is its retention**: at a ref exchange, the operations in
flight well-formed, `RefSwapEffect.refSwapDom`'s `hkeep` (that no
level's protected object sits in its configuration) is equivalent to its
conditional form, that each such object is retained after the exchange
(`RefSwapEffect.keep_guards_excl`: in the configuration it is not). -/
theorem RefSwapEffect.keep_resid_iff {A : AddrProfile} {Ψ : RetPolicy} {Q G : Nat → Prop}
    {hf : Nat → Nat} {σ : RunState} {k : RefOp} {s t : CallState} {x : Nat}
    (he : RefSwapEffect A G k s x t) (hA : σ.At s) (hw : σ.g.PendingWF) :
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      o.1.rc ≤ 0 → k ≠ .put →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) ↔
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      o.1.rc ≤ 0 → k ≠ .put →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        (∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) →
        StableReach R {σ.g with V := {σ.g.V with heap := σ.g.V.heap.set x (o.1, b)}} a) :=
  ⟨fun h o b ho hb hrc hk P R hm a oa hP ha hrca hs hRa hsx hav hnew hz =>
      (h o b ho hb hrc hk P R hm a oa hP ha hrca hs hRa hsx hav hnew hz).elim,
    fun h o b ho hb hrc hk P R hm a oa hP ha hrca hs hRa hsx hav hnew hz =>
      he.keep_guards_excl hA hw ho hb hav hnew hz
        (h o b ho hb hrc hk P R hm a oa hP ha hrca hs hRa hsx hav hnew hz)⟩

/-- **`hupd` is its retention**: at a ref exchange, the operations in
flight well-formed, `RefSwapEffect.refSwapDom`'s `hupd` (that no checked
level's protected object sits in its configuration) is equivalent to its
conditional form, that each such object is retained after the store
(`RefSwapEffect.upd_guards_excl`: in the configuration it is not). -/
theorem RefSwapEffect.upd_resid_iff {A : AddrProfile} {Ψ : RetPolicy} {Q G : Nat → Prop}
    {hf : Nat → Nat} {σ : RunState} {k : RefOp} {s t : CallState} {x : Nat}
    (he : RefSwapEffect A G k s x t) (hA : σ.At s) (hw : σ.g.PendingWF) :
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      0 < o.1.rc →
      ¬ (hf x = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
        oz.2.stable.refs.count x ≤ σ.g.L.count (.stale z x)) →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → R x ≤ hf x → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) ↔
    (∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
      0 < o.1.rc →
      ¬ (hf x = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
        oz.2.stable.refs.count x ≤ σ.g.L.count (.stale z x)) →
      ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → R x ≤ hf x → ∀ a oa,
        P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
        StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
        ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
        ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
        (∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
          OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) →
        StableReach R (σ.liftIn [] t σ.g.raw σ.g.resv).g a) :=
  ⟨fun h o b ho hb hrc hex P R hm hRx a oa hP ha hrca hs hRa hsx hav hnew hz =>
      (h o b ho hb hrc hex P R hm hRx a oa hP ha hrca hs hRa hsx hav hnew hz).elim,
    fun h o b ho hb hrc hex P R hm hRx a oa hP ha hrca hs hRa hsx hav hnew hz =>
      he.upd_guards_excl hA hw ho hb hrc hav hnew hz
        (h o b ho hb hrc hex P R hm hRx a oa hP ha hrca hs hRa hsx hav hnew hz)⟩

end LeanObjectModel
