/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLiftI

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

/-- Retention of what does not reach `x` is kept across a change of `x`. -/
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
when `R` holds it, when `R` does not retain `x`, on a put (its old slot
is null and, by its window check, no get window is open on `x`), and when
no target `z ≠ x` from which it is reached without returning to `x`
loses a slot. A get window on `x` empties its slot (`noWindow_of_body`),
which only a put's old word is. -/
theorem RetPolicy.keeps_refExchange {Φ : RetPolicy} {g : GState} {x size v v' : Nat} {o : Obj}
    {k : RefOp} (hw : g.PendingWF) (hx : g.V.heap x = some o) (ho : o.2 = .sealed .ref size [v])
    (hk : k.Words v v') (hput : k = .put → ∀ op ∈ g.pend, op.getWord? x = none)
    (hres : k ≠ .put → ∀ P R, (P, R) ∈ Φ → ∀ a oa,
      P a → g.V.heap a = some oa → oa.1.rc < 0 →
      StableReach R g a → R a = 0 → StableReach R g x →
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
  · by_cases hz : ∃ z, z ≠ x ∧ (ObjBody.sealed .ref size [v']).refs.count z < o.2.refs.count z ∧
        OwnedReach g.logHeap.stable g.L (· ≠ x) (· = z) a
    · exact hres hpk P R hm a oa hP ha hrc hs hRa hsx hz
    · have hv : v ≠ 0 := by cases k <;> simp_all [RefOp.Words]
      refine StableReach.keep_set (g := g) rfl rfl rfl hx hso rfl (fun w e => ?_)
        (fun z hzx hp => Nat.le_of_not_lt fun hlt => hz ⟨z, hzx, hlt, hp⟩) hs
      exfalso
      obtain ⟨b, l, hm⟩ := GState.getWin_mem e
      refine hw.noWindow_of_body hx (fun size' e' => hv ?_) _ _ _ hm
      rw [ho] at e'; cases e'; rfl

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
`R` holds it, when `R` does not retain `x`, and when no target `z ≠ x`
from which it is reached without returning to `x` loses a slot. An
unshared ref has no get window open (`getWin_none`). -/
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
  · exact hres hex P R hm hRx a oa hP ha hrca hs hRa hsx hz
  have hnw := hw.getWin_none hx hu
  exact StableReach.keep_set (g := g) hV hp hL hx (by rw [ho]; rfl) rfl
    (fun w e => by rw [hnw] at e; cases e)
    (fun z hzx hp' => Nat.le_of_not_lt fun hlt => hz ⟨z, hzx, hlt, hp'⟩) hs

end LeanObjectModel
