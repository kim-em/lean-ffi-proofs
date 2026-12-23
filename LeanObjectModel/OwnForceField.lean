/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkPublish

/-!
# Forcing a thunk borrowed from a field (REFST-BORROW-FORCE, milestone 5)

`lean_thunk_get` of a projected field (`b_lean_obj_arg`) forces a thunk
`t` that neither the call nor its caller's frame holds: its reference is
a field of a parent `z` the call reaches. The merged runs
(`ThunkForce.ownRun` and its family) lend the thunk through the caller's
frame (`1 ≤ hf t`) and protect it (`Q t`); here the run lends it through
the parent instead: an owning path to `z` from what the call or its
caller holds, through protected objects (`Q`), and `z`'s owning edge to
`t`, the thunk itself unprotected (`¬ Q t`).

- `Discipline.fieldPath_of_rely`, `GRun.fieldPath`: the path and the
  edge persist across a run of the call among other threads that keeps
  what the call holds (the path's bodies are protected, `Rely.body`; the
  discipline's `stale` and attributed-increment discounts are zero at a
  visible source, `Discipline.reach_clean`, `PendingEdgesWF.edge_le`);
- `ThunkForce.ownRunField`, `ThunkGetAny.ownRunField`,
  `ThunkGetOwn.ownRunField` (and `_direct`, the parent held and
  protected): the single-threaded forcing, under the merged `ForceDom` /
  `ThunkGetOwnDom` and the thunk still unshared at the selected outcome
  (`hu'`), the claim and store `OwnStepM.thunkClaimField`,
  `OwnStepM.thunkValueField`;
- `ThunkForce.ownRunFieldShared`, `ThunkGetAny.ownRunFieldShared`,
  `ThunkGetOwn.ownRunFieldShared` (and
  `ThunkForce.ownRunFieldSharedDisjoint`, the result's continuation its
  `MarkSet`'s disjointness from `Q`): a return at which the closure's
  code has shared the thunk: the result's marking (`ThunkForceShared.MarkPhase`, derived from the
  result's privacy) and the shared store
  (`OwnStepM.thunkValueSharedField`), as `lean_thunk_get_core` takes it
  after its re-read of `!is_unshared(t)` (object.cpp:569).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The owning path to the parent -/

/-- **The owning path to a field's parent persists** from `σ` to a state
`u` of the discipline that the `Rely` of `Q` relates to it, the call
holding at `u` at least what it held at `σ`: each object of a path
through `Q` from a root of `Q` the call or its caller holds keeps its
body (`Rely.body`) and is reached by the call at `u`, its `stale` slots
none (`Discipline.reach_clean`), so is the path's end `z`; `z`'s owning
edge to `t` is kept too, its attributed pending increments none at a
visible source (`PendingEdgesWF.edge_le`). -/
theorem Discipline.fieldPath_of_rely {Q : Nat → Prop} {hf : Nat → Nat} {σ u : RunState} {z t : Nat}
    (hdu : Discipline Q hf u) (hR : Rely Q hf σ.g.V.heap u.g.V.heap) (hm : ∀ q, σ.mine q ≤ u.mine q)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) :
    Q z ∧ CallAccessible hf u z ∧ u.g.OwnsEdge z t := by
  have body : ∀ y o, Q y → σ.g.V.heap y = some o → ∃ o', u.g.V.heap y = some o' ∧ o'.2 = o.2 := by
    intro y o hq ho
    have hb := Rely.body hR hq
    rw [ho] at hb
    cases e : u.g.V.heap y with
    | none => rw [e] at hb; cases hb
    | some o' => rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb; exact ⟨o', rfl, hb.symm⟩
  have key : ∀ x, OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) x →
      Q x ∧ CallAccessible hf u x := by
    intro x hx
    induction hx with
    | @root a h => exact ⟨h.1, .root (.inl (by have := hm a; omega))⟩
    | @edge y x o _ ho hlt hq ih =>
      obtain ⟨hqy, hy⟩ := ih
      obtain ⟨o', ho', hb⟩ := body y o hqy ho
      obtain ⟨-, -, -, hst⟩ := hdu.reach_clean hy
      exact ⟨hq, .edge hy ho' (by rw [hst x, hb]; omega) trivial⟩
  obtain ⟨hqz, hz⟩ := key z hpath
  obtain ⟨oz, hoz, hlt⟩ := hedge
  obtain ⟨oz', hoz', hb⟩ := body z oz hqz hoz
  obtain ⟨hvz, -, -, hst⟩ := hdu.reach_clean hz
  have hinc : u.g.L.count (.edgeInc z t) = 0 :=
    Nat.eq_zero_of_not_pos fun hp => (hdu.pendingEdge.edge_le z t hp).2.2.1 hvz
  exact ⟨hqz, hz, oz', hoz', by rw [hst t, hinc, hb]; omega⟩

/-- **The owning path to a field's parent persists across a run** of the
call among other threads, from a state of the discipline, the call
holding at the end at least what it held at the start
(`Discipline.fieldPath_of_rely`, the run's `Rely`, `GRun.call`). -/
theorem GRun.fieldPath {Q : Nat → Prop} {hf c p : Nat → Nat} {σ u : RunState} {z t : Nat}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u) (hd : Discipline Q hf σ)
    (hm : ∀ q, σ.mine q ≤ u.mine q)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) :
    Q z ∧ CallAccessible hf u z ∧ u.g.OwnsEdge z t := by
  obtain ⟨hdu, -, -, -, hR⟩ := GRun.call h hd
  exact hdu.fieldPath_of_rely hR hm hpath hedge

/-- In the discipline and laid out, what an object the call reaches
refers to through an edge is in an increment's domain but for `Q`
(`Discipline.incDomain_held`, the object reached rather than held). -/
theorem Discipline.incDomain_reach {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {t : Nat} (ht : CallAccessible hf s t) {o : Obj}
    (ho : s.g.V.heap t = some o) {w : Nat} (hw : w ∈ o.2.refs) :
    w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧ CallAccessible hf s w := by
  obtain ⟨-, -, -, hst⟩ := hd.reach_clean ht
  have hca : CallAccessible hf s w :=
    .edge ht ho (by rw [hst w]; exact List.count_pos_iff.mpr hw) trivial
  obtain ⟨hs, hD⟩ := Visible.live hd.inv.1 hd.held_ge hca.visible
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨hD, AllocView.LaidOff.countWordAt hl how fun h => h.elim hD fun hn => hn hca.visible,
    AllocView.LaidOff.countApart hl how, hca⟩

/-- In the discipline and laid out, an object the call reaches is in an
increment's domain but for `Q` (`Discipline.incDomain_reach`, the
object itself reached rather than a referrer). -/
theorem Discipline.incDomain_of_reach {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {w : Nat} (hca : CallAccessible hf s w) :
    w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧ CallAccessible hf s w := by
  obtain ⟨hs, hD⟩ := Visible.live hd.inv.1 hd.held_ge hca.visible
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨hD, AllocView.LaidOff.countWordAt hl how fun h => h.elim hD fun hn => hn hca.visible,
    AllocView.LaidOff.countApart hl how, hca⟩

/-- **`lean_thunk_get_own(t)` as one run of the caller's, under
`ThunkGetOwnDomW`** (FORCE-WORD-BOUND): the canonical form of
`ThunkGetOwn.ownRun`, the forcing `ThunkGetAny.ownRunW`, each premise
used on the branch it binds (Codex r5/r6). The forcing's premises
(`Q t`, the frame's loan `1 ≤ hf t`, well-formed tokens `htk`) are asked
only of an unforced thunk; the layout (`hl`) of an unforced thunk or a
forced one whose value is a heap object; and the call's reach of the
thunk or of that value (`hreach`, for the value's increment,
`Discipline.incDomain_reach`, `Discipline.incDomain_of_reach`) only of
such a forced thunk. A forced thunk whose value is a scalar is a read
and an increment with no step. -/
theorem ThunkGetOwn.ownRunW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetOwn S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ThunkGetOwnDomW A Ψ Q hf S E σ t)
    (hd : Discipline Q hf σ)
    (hl : ∀ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) →
      (v = 0 ∨ ¬ IsScalar v) → σ.Laid A hf)
    (htk : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → σ.g.TokensOK)
    (hidle : σ.g.CallIdle)
    (hQt : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → Q t)
    (hft : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → 1 ≤ hf t)
    (hreach : ∀ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
      ¬ IsScalar v → CallAccessible hf σ t ∨ CallAccessible hf σ v) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ u.g.Inv ∧ u.g.CallIdle := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  have hget' := hget
  obtain ⟨hdr, size, v, c, ht, hif⟩ := hget'
  -- the read: the forcing for an unforced thunk, no step for a forced one; for a heap result,
  -- the layout after it and the call's reach of the thunk or of the result
  obtain ⟨c₁, p₁, u, hrun, huV, hurd, hum, huhf, hdu, hui, hX⟩ : ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V₁ ∧ u.g.rd = rd₁ ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.g.CallIdle ∧
      (¬ IsScalar r → u.Laid A hf ∧ (CallAccessible hf u t ∨ CallAccessible hf u r)) := by
    by_cases hv : v = 0
    · subst hv
      have hu : ∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) := ⟨hdr, size, c, ht⟩
      obtain ⟨c₁, p₁, u, hrun, huV, hurd, hum, huhf, hdu, hlu, -, hui⟩ :=
        ThunkGetAny.ownRunW σ hget (fun hdr' size' c' ht' => by
          rw [ht] at ht'; cases ht'; exact ((hdom hdr size 0 c ht).1 rfl).1) hd
          (hl hdr size 0 c ht (.inl rfl)) (htk hu) hidle hQt hft
      have h1 := hft hu
      exact ⟨c₁, p₁, u, hrun, huV, hurd, hum, huhf, hdu, hui,
        fun _ => ⟨hlu, .inl (.root (.inl (by omega)))⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
      obtain ⟨hdr', size', c', ht', hr0, rfl, rfl⟩ := hif
      exact ⟨_, _, σ, .done σ, rfl, rfl, rfl, rfl, hd, hidle,
        fun hs => ⟨hl _ _ _ _ ht' (.inr hs), hreach _ _ _ _ ht' hr0 hs⟩⟩
  -- the thunk refers to the result, and the result is no single-threaded object of `Q` but `t`
  have hdomR : ¬ IsScalar r → r ∉ u.g.D ∧ CountWordAt A u.g.V u.g.rd r ∧ u.g.V.CountApart r ∧
      CallAccessible hf u r ∧ ((Q r ∧ r ≠ t) → ∀ o, u.g.V.heap r = some o → o.1.rc ≤ 0) := by
    intro hs
    obtain ⟨hlu, hRu⟩ := hX hs
    have hthunk : ∃ o, u.g.V.heap t = some o ∧ r ∈ o.2.refs ∧
        ((Q r ∧ r ≠ t) → ∀ o, u.g.V.heap r = some o → o.1.rc ≤ 0) := by
      by_cases hv : v = 0
      · subst hv
        have hdomF := (hdom hdr size 0 c ht).1 rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hif
        obtain ⟨hdr', size', c', ht', -, rd₂, hw₂, hz₂, V₂, rd₃, hdr₂, happ, -, hV₁, -, -⟩ := hif
        rw [ht] at ht'; cases ht'
        have hr0 : r ≠ 0 := by
          have hinc' := hinc
          simp only [Inc, hs, ite_false] at hinc'
          obtain ⟨o, ho, -⟩ := hinc'
          rw [← huV] at ho
          exact (hlu.1.ok ho).1.1
        refine ⟨_, by rw [huV, hV₁]; exact AllocView.setThunk_heap_self _ _ _ _ _ _,
          by simp [ObjBody.refs, hs, hr0], fun ⟨hq, hrt⟩ o ho => ?_⟩
        rw [huV, hV₁, AllocView.setThunk_heap_ne _ _ _ _ _ hrt] at ho
        exact hdomF.2 rd₂ hw₂ hz₂ r V₂ rd₃ happ hq hrt o ho
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
        obtain ⟨hdr', size', c', ht', hr0, rfl, rfl⟩ := hif
        refine ⟨_, by rw [huV]; exact ht', by simp [ObjBody.refs, hs, hr0], fun ⟨hq, hrt⟩ o ho => ?_⟩
        rw [huV] at ho
        exact (hdom _ _ _ _ ht').2 hr0 hq hrt o ho
    obtain ⟨o, ho, hmem, hQr⟩ := hthunk
    rcases hRu with hut | hur
    · obtain ⟨h1, h2, h3, h4⟩ := hdu.incDomain_reach hlu hut ho hmem
      exact ⟨h1, h2, h3, h4, hQr⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hdu.incDomain_of_reach hlu hur
      exact ⟨h1, h2, h3, h4, hQr⟩
  obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, hwinv, hwi⟩ :=
    OwnStepM.incRun (Q := fun a => Q a ∧ a ≠ t) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) u
      (by rw [huV, hurd]; exact hinc) hdu.inv hui hdomR
  exact ⟨_, _, w, hrun.append hrun₂, hwV, hwrd, fun q => by rw [hwm, hum], by rw [hwhf, huhf], hwinv,
    hwi⟩

/-- **The protected path itself persists**: the path of
`Discipline.fieldPath_of_rely` is, at `u`, again a path through `Q` from
a root of `Q` the call or its caller holds, so a lift asking it
(`ThunkForce.ownRunField`'s `hpath`) can follow at `u`, for another
field of the same parent, say. -/
theorem Discipline.fieldReach_of_rely {Q : Nat → Prop} {hf : Nat → Nat} {σ u : RunState} {z : Nat}
    (hdu : Discipline Q hf u) (hR : Rely Q hf σ.g.V.heap u.g.V.heap) (hm : ∀ q, σ.mine q ≤ u.mine q)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z) :
    OwnedReach u.g.V.heap u.g.L Q (fun a => Q a ∧ 0 < u.mine a + hf a) z := by
  have body : ∀ y o, Q y → σ.g.V.heap y = some o → ∃ o', u.g.V.heap y = some o' ∧ o'.2 = o.2 := by
    intro y o hq ho
    have hb := Rely.body hR hq
    rw [ho] at hb
    cases e : u.g.V.heap y with
    | none => rw [e] at hb; cases hb
    | some o' => rw [e] at hb; simp only [Option.map_some, Option.some.injEq] at hb; exact ⟨o', rfl, hb.symm⟩
  have key : ∀ x, OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) x →
      Q x ∧ CallAccessible hf u x ∧
        OwnedReach u.g.V.heap u.g.L Q (fun a => Q a ∧ 0 < u.mine a + hf a) x := by
    intro x hx
    induction hx with
    | @root a h =>
      have := hm a
      exact ⟨h.1, .root (.inl (by omega)), .root ⟨h.1, by omega⟩⟩
    | @edge y x o _ ho hlt hq ih =>
      obtain ⟨hqy, hy, hpy⟩ := ih
      obtain ⟨o', ho', hb⟩ := body y o hqy ho
      obtain ⟨-, -, -, hst⟩ := hdu.reach_clean hy
      exact ⟨hq, .edge hy ho' (by rw [hst x, hb]; omega) trivial,
        .edge hpy ho' (by rw [hst x, hb]; omega) hq⟩
  exact (key z hpath).2.2

/-- **The protected path persists across a run** (`GRun.fieldPath`'s
path, `Discipline.fieldReach_of_rely`). -/
theorem GRun.fieldReach {Q : Nat → Prop} {hf c p : Nat → Nat} {σ u : RunState} {z : Nat}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u) (hd : Discipline Q hf σ)
    (hm : ∀ q, σ.mine q ≤ u.mine q)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z) :
    OwnedReach u.g.V.heap u.g.L Q (fun a => Q a ∧ 0 < u.mine a + hf a) z := by
  obtain ⟨hdu, -, -, -, hR⟩ := GRun.call h hd
  exact hdu.fieldReach_of_rely hR hm hpath

/-! ## The single-threaded forcing -/

/-- **`ThunkForce.ownRunField` under `ForceDomW`** (FORCE-WORD-BOUND): the
canonical form, the result's word derived (`ApplyAux.nestRunWord`, the
closure a field of the thunk); `ThunkForce.ownRunField` is its
compatibility form. -/
theorem ThunkForce.ownRunFieldW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDomW A Ψ Q hf S E σ t)
    (hu' : ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  obtain ⟨hpos, hrest⟩ := hdom hdr size c ht
  have hAD := hrest rd₁ hw1 hz1
  obtain ⟨hqz, hzσ, -⟩ :=
    hd.fieldPath_of_rely (Rely.refl _ _) (fun _ => Nat.le_refl _) hpath hedge
  have hzt : z ≠ t := fun e => htQ (e ▸ hqz)
  -- the claim
  have hs1 : OwnStep A Ψ Q hf _ _ σ (σ.thunkClaim t hdr size c rd₁) :=
    OwnStepM.thunkClaimField (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) σ hd hl htQ hzt hzσ hedge ht hc0
      hpos hw1 hz1 hidle
  obtain ⟨-, hd₁, -⟩ := OwnStep.discipline hs1 hd
  have hl₁ := hs1.laid hd hl
  have ht₁ := hs1.tokens hl htk
  -- the application
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ (σ.thunkClaim t hdr size c rd₁).mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
    simp [RunState.thunkClaim, resultRefs, box_isScalar]
  obtain ⟨hrc, c₂, p₂, u, hrun, huV, hurd, hum, huhf, hui, -⟩ :=
    ApplyAux.nestRunWord (Ψ := Ψ) (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      (σ.thunkClaim t hdr size c rd₁) happ.2 hAD hd₁ hl₁ ht₁ hidle hargs
  have hcA : c < addrSpace := by
    obtain ⟨oz, hoz, hlt⟩ := hedge
    exact hd.thunk_closure_lt_reach hl (.edge hzσ hoz (by omega) trivial) ht
  have hsc : IsScalar r → r < addrSpace := fun _ => hrc.elim (fun e => e ▸ hcA) id
  replace hrun := hrun.of_above
  obtain ⟨hdu, -, -, -, -⟩ := GRun.call hrun hd₁
  have hlu := GRun.laid hrun hd₁ hl₁
  have htu := GRun.tokens hrun hd₁ hl₁ ht₁
  have hmu : ∀ q, u.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e] at this
    simp only [RunState.thunkClaim] at this
    omega
  have ht2' : u.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) := by rw [huV]; exact ht2
  have hpos₂ : isUnshared hdr₂.rc = true := hu' _ (AllocView.setThunk_heap_self _ _ _ _ _ _)
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdu hlu (fun q => by rw [hmu q]; omega)
    hsc
  have hR₁ : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ u := .own hs1 hrun
  obtain ⟨-, hzu, hezu⟩ := hR₁.fieldPath hd (fun q => by rw [hmu q]; omega) hpath hedge
  -- the store
  have hs3 : OwnStep A Ψ Q hf _ _ u _ :=
    OwnStepM.thunkValueField (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) u hdu hlu htQ hzt hzu hezu ht2' hr0
      hrw hpos₂ (fun q => by rw [argRefs_singleton, hmu q]; omega) (by rw [hurd]; exact hw2) hv2 hui
  obtain ⟨-, hd₃, -⟩ := OwnStep.discipline hs3 hdu
  have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ _ := hR₁.append (.own hs3 (.done _))
  have hm₃ : (u.thunkStore t hdr₂ size r rd').mine = σ.mine := by
    funext q
    simp only [RunState.thunkStore, hmu q, argRefs_singleton]
    omega
  obtain ⟨-, hz₃, he₃⟩ := hR.fieldPath hd (fun q => by rw [hm₃]; exact Nat.le_refl _) hpath hedge
  exact ⟨_, _, _, hR, by simp [RunState.thunkStore, huV], rfl, hm₃,
    by simp [RunState.thunkStore, huhf, RunState.thunkClaim], hd₃, hs3.laid hdu hlu,
    hs3.tokens hlu htu, hui, hz₃, he₃⟩

/-- **The forcing of a thunk borrowed from a field as one run of the
caller's** (`lean_thunk_get_core`'s single-threaded path, `ThunkForce`,
REFST-BORROW-FORCE): from a laid-out state of the discipline with
well-formed tokens, the call idle, an owning path through `Q` to a parent
`z` from what the call or its caller holds (`hpath`), `z`'s owning edge
to the thunk `t` (`hedge`), the thunk unprotected (`htQ`), under
`ForceDom`, a forcing's return at which the thunk is still unshared
(`hu'`, of the selected outcome: `lean_thunk_get_core` re-reads
`!lean_is_unshared(t)` after the application, object.cpp:569, and only
an unshared thunk is stored with no marking, as `ThunkForce`'s outcome
is) is the end of a run of the call among other threads, both
protecting `Q`: the claim (`OwnStepM.thunkClaimField`), the application
`lean_apply_1(c, lean_box(0))` (`ApplyAux.nestRun`), the store
(`OwnStepM.thunkValueField`), the parent's authority at each write the
path and edge kept (`GRun.fieldPath`). It ends at the contract's view
and bytes, the call holding what it held, in a laid-out state of the
discipline with well-formed tokens, idle, the parent still reached and
its edge to the thunk kept. A return at which the closure's code shared
the thunk is `ThunkForce.ownRunFieldShared`'s. -/
theorem ThunkForce.ownRunField {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDom A Ψ Q hf S E σ t)
    (hu' : ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkForce.ownRunFieldW σ h hdom.toW hu' hd hl htk hidle hpath hedge htQ

/-- **`ThunkForce.ownRunField_direct` under `ForceDomW`**
(FORCE-WORD-BOUND): the canonical form, the result's word derived
(`ApplyAux.nestRunWord`, the closure a field of the thunk);
`ThunkForce.ownRunField_direct` is its compatibility form. -/
theorem ThunkForce.ownRunField_directW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDomW A Ψ Q hf S E σ t)
    (hu' : ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hqz : Q z) (hz : 0 < σ.mine z + hf z) (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkForce.ownRunFieldW σ h hdom hu' hd hl htk hidle (.root ⟨hqz, hz⟩) hedge htQ

/-- **`ThunkForce.ownRunField` with the parent held and protected**:
the path the parent alone (`OwnedReach.root`). -/
theorem ThunkForce.ownRunField_direct {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDom A Ψ Q hf S E σ t)
    (hu' : ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hqz : Q z) (hz : 0 < σ.mine z + hf z) (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkForce.ownRunField_directW σ h hdom.toW hu' hd hl htk hidle hqz hz hedge htQ

/-- **`ThunkGetAny.ownRunField` under `ForceDomW`** (FORCE-WORD-BOUND): the
canonical form, the result's word derived (`ApplyAux.nestRunWord`, the
closure a field of the thunk); `ThunkGetAny.ownRunField` is its
compatibility form, each premise used on the branch it binds (Codex
r5/r6). The forcing's premises (the parent's protected path `hpath`,
that the thunk is unprotected `htQ`), like `hu'`, are asked only of an
unforced thunk; the forced branch, a read with no step, uses the
parent's reach (`hzr`) and edge, which it returns. -/
theorem ThunkGetAny.ownRunFieldW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDomW A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hzr : CallAccessible hf σ z) (hedge : σ.g.OwnsEdge z t)
    (htQ : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t := by
  obtain ⟨hdr, size, v, c, ht, h⟩ := h
  by_cases hv : v = 0
  · subst hv
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    exact ThunkForce.ownRunFieldW σ h (hdom hdr size c ht) (hu' ⟨hdr, size, c, ht⟩) hd hl htk hidle
      (hpath ⟨hdr, size, c, ht⟩) hedge (htQ ⟨hdr, size, c, ht⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨-, -, -, -, -, rfl, rfl⟩ := h
    exact ⟨_, _, σ, .done σ, rfl, rfl, rfl, rfl, hd, hl, htk, hidle, hzr, hedge⟩

/-- **`lean_thunk_get(t)` on a thunk borrowed from a field as one run of
the caller's** (`ThunkGetAny`): a forced thunk's value read, with no
step; an unforced one's forcing (`ThunkForce.ownRunField`, under
`ForceDom`, the thunk unshared at the selected outcome when it was
unforced, `hu'`). -/
theorem ThunkGetAny.ownRunField {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDom A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkGetAny.ownRunFieldW σ h (fun hdr size c ht => (hdom hdr size c ht).toW) hu' hd hl htk hidle
    (fun _ => hpath) (hd.fieldPath_of_rely (Rely.refl _ _) (fun _ => Nat.le_refl _) hpath hedge).2.1 hedge
    (fun _ => htQ)

/-- **`ThunkGetAny.ownRunField_direct` under `ForceDomW`**
(FORCE-WORD-BOUND): the canonical form, the result's word derived
(`ApplyAux.nestRunWord`, the closure a field of the thunk);
`ThunkGetAny.ownRunField_direct` is its compatibility form, each premise
used on the branch it binds (Codex r5/r6): that the parent is protected
(`hqz`) and that the thunk is unprotected (`htQ`) are asked only of an
unforced thunk (`ThunkGetAny.ownRunFieldW`); the parent held (`hz`)
gives its reach. -/
theorem ThunkGetAny.ownRunField_directW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDomW A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hqz : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → Q z) (hz : 0 < σ.mine z + hf z)
    (hedge : σ.g.OwnsEdge z t) (htQ : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkGetAny.ownRunFieldW σ h hdom hu' hd hl htk hidle (fun hu => .root ⟨hqz hu, hz⟩)
    (.root (.inl hz)) hedge htQ

/-- **`ThunkGetAny.ownRunField` with the parent held and protected.** -/
theorem ThunkGetAny.ownRunField_direct {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDom A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hqz : Q z) (hz : 0 < σ.mine z + hf z) (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkGetAny.ownRunField_directW σ h (fun hdr size c ht => (hdom hdr size c ht).toW) hu' hd hl htk
    hidle (fun _ => hqz) hz hedge (fun _ => htQ)

/-- **`ThunkGetOwn.ownRunField` under `ThunkGetOwnDomW`** (FORCE-WORD-BOUND): the
canonical form, the result's word derived (`ApplyAux.nestRunWord`, the
closure a field of the thunk); `ThunkGetOwn.ownRunField` is its
compatibility form, each premise used on the branch it binds (Codex
r5/r6). The parent's protected path (`hpath`) is asked only of an
unforced thunk; a forced thunk's branch, the read and the increment of
its value, uses the parent's reach (`hzr`) and edge, kept across the
increment (`OwnStepM.incRunKeep`). That the thunk is unprotected
(`htQ`) is asked of an unforced thunk, for the forcing, and of a forced
one whose value is the thunk itself at a positive count, which the
increment's clause on `Q` would otherwise reject (`ThunkGetOwnDomW`'s
clause excepts a result that is the thunk). -/
theorem ThunkGetOwn.ownRunFieldW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {z t r : Nat} {V₁ V' : AllocView} {rd₁ rd' : ByteReader}
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V₁, rd₁))) (hinc : Inc r V₁ rd₁ (.ok (V', rd')))
    (hdom : ThunkGetOwnDomW A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V₁.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hzr : CallAccessible hf σ z) (hedge : σ.g.OwnsEdge z t)
    (htQ : ∀ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) →
      (v = 0 ∨ (v = t ∧ 0 < hdr.rc)) → ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t := by
  have hget' := hget
  obtain ⟨hdr, size, v, c, ht, hif⟩ := hget'
  obtain ⟨hdomF, -⟩ := hdom hdr size v c ht
  obtain ⟨c₁, p₁, u, hrun, huV, hurd, hum, huhf, hdu, hlu, htu, hui, hzu, hezu⟩ :=
    ThunkGetAny.ownRunFieldW σ hget (fun hdr' size' c' ht' => by
      rw [ht] at ht'; cases ht'; exact (hdomF rfl).1) hu' hd hl htk hidle hpath hzr hedge
      (fun ⟨hdr', size', c', ht'⟩ => htQ hdr' size' 0 c' ht' (.inl rfl))
  have htu' : CallAccessible hf u t := by
    obtain ⟨oz, hoz, hlt⟩ := hezu
    exact .edge hzu hoz (by omega) trivial
  -- the thunk refers to the result, and the result is no single-threaded object of `Q`
  have hdomR : ¬ IsScalar r → r ∉ u.g.D ∧ CountWordAt A u.g.V u.g.rd r ∧ u.g.V.CountApart r ∧
      CallAccessible hf u r ∧ (Q r → ∀ o, u.g.V.heap r = some o → o.1.rc ≤ 0) := by
    intro hs
    have hthunk : ∃ o, u.g.V.heap t = some o ∧ r ∈ o.2.refs ∧
        (Q r → ∀ o, u.g.V.heap r = some o → o.1.rc ≤ 0) := by
      by_cases hv : v = 0
      · subst hv
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hif
        obtain ⟨hdr', size', c', ht', -, rd₂, hw₂, hz₂, V₂, rd₃, hdr₂, happ, -, hV₁, -, -⟩ := hif
        rw [ht] at ht'; cases ht'
        have hr0 : r ≠ 0 := by
          have hinc' := hinc
          simp only [Inc, hs, ite_false] at hinc'
          obtain ⟨o, ho, -⟩ := hinc'
          rw [← huV] at ho
          exact (hlu.1.ok ho).1.1
        refine ⟨_, by rw [huV, hV₁]; exact AllocView.setThunk_heap_self _ _ _ _ _ _,
          by simp [ObjBody.refs, hs, hr0], fun hq o ho => ?_⟩
        have hrt : r ≠ t := fun e => htQ _ _ _ _ ht (.inl rfl) (e ▸ hq)
        rw [huV, hV₁, AllocView.setThunk_heap_ne _ _ _ _ _ hrt] at ho
        exact (hdomF rfl).2 rd₂ hw₂ hz₂ r V₂ rd₃ happ hq hrt o ho
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
        obtain ⟨hdr', size', c', ht', hr0, rfl, rfl⟩ := hif
        refine ⟨_, by rw [huV]; exact ht', by simp [ObjBody.refs, hs, hr0], fun hq o ho => ?_⟩
        rw [huV] at ho
        by_cases e : r = t
        · rw [e, ht'] at ho; cases ho
          exact Int.not_lt.mp fun hp => htQ _ _ _ _ ht' (.inr ⟨e, hp⟩) (e ▸ hq)
        · exact (hdom _ _ _ _ ht').2 hr0 hq e o ho
    obtain ⟨o, ho, hmem, hQr⟩ := hthunk
    obtain ⟨h1, h2, h3, h4⟩ := hdu.incDomain_reach hlu htu' ho hmem
    exact ⟨h1, h2, h3, h4, hQr⟩
  obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, -, hwi, hkeep, hedges⟩ :=
    OwnStepM.incRunKeep (Q := Q) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) u
      (by rw [huV, hurd]; exact hinc) hdu.inv hui hdomR
  have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ w := hrun.append hrun₂
  have hmw : ∀ q, w.mine q = σ.mine q + resultRefs r q := fun q => by rw [hwm, hum]
  obtain ⟨hdw, -⟩ := GRun.call hR hd
  exact ⟨_, _, w, hR, hwV, hwrd, hmw, by rw [hwhf, huhf], hdw, GRun.laid hR hd hl,
    GRun.tokens hR hd hl htk, hwi, hkeep _ hzu, hedges _ _ hezu⟩

/-- **`lean_thunk_get_own(t)` on a thunk borrowed from a field as one run
of the caller's** (`Thunk.get`; `ThunkGetOwn`'s successful outcome,
`⟨V₁, rd₁, hget, hinc⟩`, taken apart so that the unshared premise `hu'`
is of the selected `lean_thunk_get`'s state `V₁`): `lean_thunk_get`
(`ThunkGetAny.ownRunField`), then the result's `lean_inc`
(`OwnStepM.incRun`, the result reached through the parent's edge and
the thunk's, `Discipline.incDomain_reach`; its clause on `Q`
`ThunkGetOwnDom`'s, whose exception for a result that is the thunk is
idle here, the thunk unprotected). The call ends holding what it held
and the returned reference, in a laid-out state of the discipline with
well-formed tokens, idle, the parent's edge kept. -/
theorem ThunkGetOwn.ownRunField {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {z t r : Nat} {V₁ V' : AllocView} {rd₁ rd' : ByteReader}
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V₁, rd₁))) (hinc : Inc r V₁ rd₁ (.ok (V', rd')))
    (hdom : ThunkGetOwnDom A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V₁.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkGetOwn.ownRunFieldW σ hget hinc hdom.toW hu' hd hl htk hidle (fun _ => hpath)
    (hd.fieldPath_of_rely (Rely.refl _ _) (fun _ => Nat.le_refl _) hpath hedge).2.1 hedge
    (fun _ _ _ _ _ _ => htQ)

/-- **`ThunkGetOwn.ownRunField_direct` under `ThunkGetOwnDomW`**
(FORCE-WORD-BOUND): the canonical form, the result's word derived
(`ApplyAux.nestRunWord`, the closure a field of the thunk);
`ThunkGetOwn.ownRunField_direct` is its compatibility form, each premise
used on the branch it binds (Codex r5/r6): that the parent is protected
(`hqz`) is asked only of an unforced thunk, `htQ` as in
`ThunkGetOwn.ownRunFieldW`; the parent held (`hz`) gives its reach. -/
theorem ThunkGetOwn.ownRunField_directW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t r : Nat} {V₁ V' : AllocView} {rd₁ rd' : ByteReader}
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V₁, rd₁))) (hinc : Inc r V₁ rd₁ (.ok (V', rd')))
    (hdom : ThunkGetOwnDomW A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V₁.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hqz : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → Q z) (hz : 0 < σ.mine z + hf z)
    (hedge : σ.g.OwnsEdge z t)
    (htQ : ∀ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) →
      (v = 0 ∨ (v = t ∧ 0 < hdr.rc)) → ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkGetOwn.ownRunFieldW σ hget hinc hdom hu' hd hl htk hidle
    (fun hu => .root ⟨hqz hu, hz⟩) (.root (.inl hz)) hedge htQ

/-- **`ThunkGetOwn.ownRunField` with the parent held and protected.** -/
theorem ThunkGetOwn.ownRunField_direct {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t r : Nat} {V₁ V' : AllocView} {rd₁ rd' : ByteReader}
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V₁, rd₁))) (hinc : Inc r V₁ rd₁ (.ok (V', rd')))
    (hdom : ThunkGetOwnDom A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V₁.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hqz : Q z) (hz : 0 < σ.mine z + hf z) (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t :=
  ThunkGetOwn.ownRunField_directW σ hget hinc hdom.toW hu' hd hl htk hidle (fun _ => hqz) hz
    hedge (fun _ _ _ _ _ _ => htQ)

/-! ## A thunk the closure's code shares: the result's marking, the shared store -/

/-- **The store of `m_value` on a shared thunk borrowed from a field**
(`lean_thunk_get_core`'s store after its re-read found the thunk shared,
object.cpp:573): `OwnStepM.thunkValueShared`, the thunk reached by the
call (through the parent's edge, `hreach`) rather than lent by the
caller's frame, outside the protected objects `Q'` of the call's own
steps. -/
theorem OwnStepM.thunkValueSharedField {Q Q' Qm : Nat → Prop} {hf : Nat → Nat} (u : RunState) {t : Nat}
    {hdr : ObjHdr} {size r : Nat} {rd' : ByteReader} (hd : Discipline Q hf u) (hl : u.Laid A hf)
    (hnQ : ¬ Q' t) (hreach : CallAccessible hf u t)
    (ht : u.g.V.heap t = some (hdr, .sealed .thunk size [0, 0])) (hr0 : r ≠ 0)
    (hrw : r < addrSpace) (hsh : isUnshared hdr.rc = false) (hm : ∀ q, argRefs [r] q ≤ u.mine q)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)
    (hw : WritesOnly u.g.rd rd' (t + 8) 8) (hv : WordAt rd' (t + 8) r) (hidle : u.g.CallIdle) :
    OwnStepM A Ψ Q' Qm hf (argRefs [r]) (fun _ => 0) u (u.thunkStore t hdr size r rd') := by
  obtain ⟨hvis, -, hD, hst⟩ := hd.reach_clean hreach
  have hX : ¬ (t ∈ u.g.D ∨ ¬ Visible hf u t) := fun h => h.elim hD fun h => h hvis
  have hlaid := AllocView.LaidOff.setThunkValue hl hX ht hw hv hrw
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  refine .thunk (o := (hdr, .sealed .thunk size [0, 0])) (b := .sealed .thunk size [r, 0]) ht
    (.thunkValue hr0) ⟨size, _, rfl⟩ hsh hnQ hD hst hreach rfl
    (fun y => (thunk_refs_count_value hr0 y).symm) (fun y => (thunk_refs_count_empty y).symm)
    hm (fun q => Nat.le_trans (hm q) (Nat.le_trans (Nat.le_add_right _ _) (hd.held_ge q)))
    (by funext q; simp [RunState.thunkStore]) (by funext q; simp [RunState.thunkStore])
    (fun z x hz hr => ?_) rfl rfl rfl rfl rfl rfl
    (fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega))
    (fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX)
    (.inr fun h => by simp at h; exact hr0 h) rfl rfl hidle rfl
  have hzr : z = r := by
    simp only [argRefs] at hz; split at hz
    · omega
    · simp only [List.count_singleton] at hz; split at hz <;> simp_all
  subst hzr
  obtain ⟨ox, hox, hs⟩ := hpub hz x hr
  refine ⟨ox, hox, hs, fun hmk => ?_⟩
  refine (hd.markedHidden x hmk).1 (hidle.not_callReserved x) ?_
  exact hr.trans_roots fun q e => .root (.inl (by subst e; have := hm q; omega))

/-- **The result's marking, derived from its privacy, keeping every
shared object** (`ThunkForceShared.MarkPhase.of_result`): the marking
phase it builds leaves each object shared at `u₀` as it was (a shared
or scalar result's phase takes no step; an unshared one's marks its
`MarkSet`, unshared objects alone), and the caller's tokens. -/
theorem ThunkForceShared.MarkPhase.of_result_keep {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState}
    {r : Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : ¬ IsScalar r → 0 < u₀.mine r) (hP : ResultPrivate Q hf r u₀) :
    ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧ v.mine = u₀.mine ∧
      v.hfTok = u₀.hfTok ∧
      (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
        ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) ∧
      ∀ x o, u₀.g.V.heap x = some o → isUnshared o.1.rc = false → v.g.V.heap x = some o := by
  by_cases hs : IsScalar r
  · exact ⟨u₀, .inl ⟨⟨_, _, .done _⟩, .inl hs⟩, rfl, rfl, fun h => absurd h (by simp [argRefs, hs]),
      fun _ _ h _ => h⟩
  have hm' := hm hs
  obtain ⟨o, ho⟩ : ∃ o, u₀.g.V.heap r = some o := Option.isSome_iff_exists.mp
    (CallAccessible.live_of hd (OwnedReach.root (.inl (by omega)) : CallAccessible hf u₀ r)).1
  cases hu : isUnshared o.1.rc
  · refine ⟨u₀, .inl ⟨⟨_, _, .done _⟩, .inr ⟨o, ho, hu⟩⟩, rfl, rfl, fun _ x hx => ?_, fun _ _ h _ => h⟩
    obtain ⟨ox, h1, h2, -⟩ := hd.reach_shared hidle (by omega) ⟨o, ho, hu⟩ x hx
    exact ⟨ox, h1, h2⟩
  have hw : IsScalar r → u₀.g.V.heap r = none := fun h => absurd h hs
  obtain ⟨S, hS, -⟩ := hd.inv.1
  obtain ⟨tE, hrE, heE⟩ := markRun_terminates_of (P := isUnshared) (f := markMtRc)
    (fun _ h => isUnshared_markMtRc h) hS (.inr (by simp [LeanHeap.Live, ho])) hw
    fun c hc o' ho' b hb => (((MarkReach.callAccessible hd (by omega) hc).child hd ho' hb).live_of hd).1
  obtain ⟨M, hM⟩ : ∃ M, MarkSet isUnshared u₀.g.V.heap r M :=
    ⟨_, (MarkRun.complete (fun _ h => isUnshared_markMtRc h) hw hrE heE).1⟩
  have hpriv := hP
  rcases hpriv with h | ⟨o', ho', hu'⟩ | hpriv
  · exact absurd h hs
  · rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'
  have hpre' : MarkMtPre r u₀.g.V := hd.markPre hl (by omega)
  obtain ⟨V, rd, K, hph, -, hW, -⟩ :=
    ThunkForceShared.MarkPhase.of_private (Ψ := Ψ) hd hl hidle ho hu hm' hM hpre' (hpriv _ hM)
  refine ⟨_, hph, rfl, rfl, fun _ x hx => ?_, fun x ox hx hsx => ?_⟩
  · obtain ⟨⟨c, p, hrun⟩, hvi, -⟩ := hph.run hd hidle
    have hdv := (hrun.call hd).1
    have hrv : V.heap r = some ({ o.1 with rc := markMtRc o.1.rc }, o.2) := by
      rw [hW.1]; exact LeanHeap.markRc_of_mem (hM.root o ho hu) ho
    obtain ⟨ox, h1, h2, -⟩ := hdv.reach_shared hvi (by simp only; omega)
      ⟨_, hrv, isUnshared_markMtRc hu⟩ x hx
    exact ⟨ox, h1, h2⟩
  · have hxM : x ∉ M := fun hxm => by
      obtain ⟨o₁, ho₁, hu₁⟩ := hM.live hxm
      rw [hx] at ho₁; cases ho₁; rw [hsx] at hu₁; cases hu₁
    show V.heap x = some ox
    rw [hW.1]; simp only; rw [LeanHeap.markRc_of_not_mem hxM]; exact hx

/-- **`ThunkForce.ownRunFieldSharedWith` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForce.ownRunFieldSharedWith` is its compatibility
form. -/
theorem ThunkForce.ownRunFieldSharedWithW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    {Pc : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E Pc 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hX : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.g.CallIdle →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → u₀.g.V = V₂ → u₀.g.rd = rd₂ → Pc r u₀ →
        ResultPrivate Q hf r u₀) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) := by
  obtain ⟨hqz, hzσ, -⟩ :=
    hd.fieldPath_of_rely (Rely.refl _ _) (fun _ => Nat.le_refl _) hpath hedge
  have hzt : z ≠ t := fun e => htQ (e ▸ hqz)
  -- the claim
  have hs1 : OwnStep A Ψ Q hf _ _ σ (σ.thunkClaim t hdr size c rd₁) :=
    OwnStepM.thunkClaimField (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) σ hd hl htQ hzt hzσ hedge ht hc
      hpos hw1 hz1 hidle
  obtain ⟨-, hd₁, -⟩ := OwnStep.discipline hs1 hd
  have hl₁ := hs1.laid hd hl
  have ht₁ := hs1.tokens hl htk
  -- the application
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ (σ.thunkClaim t hdr size c rd₁).mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
    simp [RunState.thunkClaim, resultRefs, box_isScalar]
  obtain ⟨hrc, c₂, p₂, u₀, hrun, huV, hurd, hum, huhf, hui, hPu⟩ :=
    ApplyAux.nestRunWord (Ψ := Ψ) (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      (σ.thunkClaim t hdr size c rd₁) happ.2 hAD hd₁ hl₁ ht₁ hidle hargs
  have hcA : c < addrSpace := by
    obtain ⟨oz, hoz, hlt⟩ := hedge
    exact hd.thunk_closure_lt_reach hl (.edge hzσ hoz (by omega) trivial) ht
  have hsc : IsScalar r → r < addrSpace := fun _ => hrc.elim (fun e => e ▸ hcA) id
  replace hrun := hrun.of_above
  obtain ⟨hd₀, -⟩ := GRun.call hrun hd₁
  have hl₀ := GRun.laid hrun hd₁ hl₁
  have htk₀ := GRun.tokens hrun hd₁ hl₁ ht₁
  have hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e] at this
    simp only [RunState.thunkClaim] at this
    omega
  have ht2' : u₀.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) := by rw [huV]; exact ht2
  -- the result's marking, the thunk kept
  obtain ⟨v, hph, hvm, hvhf, hpub, hkeep⟩ :=
    ThunkForceShared.MarkPhase.of_result_keep (Ψ := Ψ) hd₀ hl₀ hui
      (fun hs => by rw [hmu r]; simp [resultRefs, hs]) (hX u₀ hd₀ hui hmu huV hurd hPu)
  obtain ⟨⟨c₃, p₃, hmk⟩, hvi, -⟩ := hph.run hd₀ hui
  obtain ⟨hdv, -⟩ := GRun.call hmk hd₀
  have hlv := GRun.laid hmk hd₀ hl₀
  have htkv := GRun.tokens hmk hd₀ hl₀ htk₀
  have htv := hkeep t _ ht2' hsh₂
  have hmv : ∀ q, v.mine q = σ.mine q + resultRefs r q := fun q => by rw [hvm, hmu q]
  have hRv : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ v := (GRun.own hs1 hrun).append hmk
  obtain ⟨-, hzv, hezv⟩ := hRv.fieldPath hd (fun q => by rw [hmv q]; omega) hpath hedge
  have htr : CallAccessible hf v t := by
    obtain ⟨oz, hoz, hlt⟩ := hezv
    exact .edge hzv hoz (by omega) trivial
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdv hlv (fun q => by rw [hmv q]; omega) hsc
  -- the shared store
  have hw2 : WritesOnly v.g.rd (writeBytes v.g.rd (t + 8) (leBytes 8 r)) (t + 8) 8 := by
    simpa using writeBytes_writesOnly v.g.rd (t + 8) (leBytes 8 r)
  have hs3 : OwnStep A Ψ Q hf _ _ v _ :=
    OwnStepM.thunkValueSharedField (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) v hdv hlv htQ htr htv hr0
      hrw hsh₂ (fun q => by rw [argRefs_singleton, hmv q]; omega) hpub hw2
      (writeBytes_bytesAt v.g.rd (t + 8) (leBytes 8 r)) hvi
  obtain ⟨-, hdu, -⟩ := OwnStep.discipline hs3 hdv
  have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ _ := hRv.append (.own hs3 (.done _))
  have hmu' : (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).mine = σ.mine := by
    funext q
    simp only [RunState.thunkStore, hmv q, argRefs_singleton]
    omega
  obtain ⟨-, hzu, hezu⟩ := hR.fieldPath hd (fun q => by rw [hmu']; exact Nat.le_refl _) hpath hedge
  have hres : ¬ IsScalar r → ∃ o, (v.thunkStore t hdr₂ size r
      (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.V.heap r = some o ∧ isUnshared o.1.rc = false := by
    intro hs
    by_cases e : r = t
    · subst e
      exact ⟨_, AllocView.setThunk_heap_self _ _ _ _ _ _, hsh₂⟩
    · obtain ⟨ox, hox, hsx⟩ := hpub (by simp [argRefs, hs]) r (.root rfl)
      have hh : (v.g.V.setThunk t hdr₂ size r 0).heap r = some ox := by
        rw [AllocView.setThunk_heap_ne _ _ _ _ _ e]; exact hox
      exact ⟨ox, hh, hsx⟩
  exact ⟨_, _, u₀, v, _, hR, huV, hurd, hph, ⟨_, _, _, _, _, _, hs1, hrun, hs3⟩, htv, rfl, hmu',
    by simp [RunState.thunkStore, hvhf, huhf, RunState.thunkClaim], hdu, hs3.laid hdv hlv,
    hs3.tokens hlv htkv, hvi, hzu, hezu, hres⟩

/-- **The made-shared field forcing, at any continuation of the
application from which the result's privacy follows at its end**
(`hX`): the proof of `ThunkForce.ownRunFieldShared` and
`ThunkForce.ownRunFieldSharedDisjoint`. -/
theorem ThunkForce.ownRunFieldSharedWith {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    {Pc : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E Pc 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hX : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.g.CallIdle →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → u₀.g.V = V₂ → u₀.g.rd = rd₂ → Pc r u₀ →
        ResultPrivate Q hf r u₀)
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkForce.ownRunFieldSharedWithW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2
    hsh₂ hAD hX

/-- **`ThunkForce.ownRunFieldShared` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForce.ownRunFieldShared` is its compatibility
form. -/
theorem ThunkForce.ownRunFieldSharedW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  ThunkForce.ownRunFieldSharedWithW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2
    hsh₂ hAD
    (fun _ _ _ _ huV hurd h => h rfl huV hurd)

/-- **The forcing of a thunk borrowed from a field that the closure's
code shares, as one run of the caller's** (REFST-BORROW-FORCE, the
made-shared return): `lean_thunk_get_core` (object.cpp:550-584) claims
the closure on the single-threaded path, applies it, then re-reads
`!is_unshared(t)` (object.cpp:569). At a return at which the thunk is
still unshared, `ThunkForce`'s outcome (the store, no marking) is the
runtime's, and `ThunkForce.ownRunField` lifts it (its premise `hu'`, of
that outcome); a return at which the code has shared the thunk
(`hsh₂`: say it marked the thunk through a capture, the thunk
unprotected, `¬ Q t`) is lifted here instead, in the runtime's order: the claim (`OwnStepM.thunkClaimField`), the
application (`ApplyAux.nestRun`, its continuation the result's privacy
at the selected outcome, `ResultPrivate`), the result's `mark_mt`
(`ThunkForceShared.MarkPhase`, derived,
`ThunkForceShared.MarkPhase.of_result_keep`, keeping the shared thunk),
the shared store (`OwnStepM.thunkValueSharedField`), the parent's path
and edge kept (`GRun.fieldPath`). The phases are linked in the
conclusion: the claim's step from `σ`, the application's run from it to
`u₀` (where the code returns), the marking from `u₀` to `v`, and the
store's step from `v` to `u`. The run ends with the call holding
what it held, the thunk forced to `r` with the header the application
left, in a laid-out state of the discipline with well-formed tokens,
idle. Which theorem applies is decided by the selected outcome's
header, and each lifts its kind of return when that branch's own
premises hold there (`ThunkForce.ownRunField`'s `ForceDom` and `hu'`;
here the application's domain with the result's privacy at this
outcome, which a shared return does not meet when its result's
`MarkSet` meets `Q`; an already-shared object of `Q` the result reaches
is not in it, `MarkReach.child` skipping it): a code whose contract admits both kinds has each lifted by
its own theorem when they do (`tests/LeanObjectModelTests/OwnForceField.lean`,
`TwoReturns`). -/
theorem ThunkForce.ownRunFieldShared {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkForce.ownRunFieldSharedW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2 hsh₂
    hAD

/-- **`ThunkForce.ownRunFieldSharedDisjoint` with its result's word
derived** (FORCE-WORD-BOUND): the canonical form, without the premise
that a scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and
the layout give it); `ThunkForce.ownRunFieldSharedDisjoint` is its
compatibility form. -/
theorem ThunkForce.ownRunFieldSharedDisjointW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  ThunkForce.ownRunFieldSharedWithW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2
    hsh₂ hAD
    (fun _ hd₀ hi₀ hm₀ huV hurd h => ResultPrivate.of_threadLocal hd₀ hi₀
      (fun hs => Nat.lt_of_lt_of_le (by rw [hm₀ r]; simp [resultRefs, hs]) (Nat.le_add_right _ _))
      (h rfl huV hurd))

/-- **`ThunkForce.ownRunFieldShared` with the result's continuation its
`MarkSet`'s disjointness from `Q`**: the rest of `ResultPrivate` is
derived at the application's end, a state of the discipline, idle, in
which the call holds the result (`ResultPrivate.of_threadLocal`), as
`ThunkForceShared.ownRunDisjoint` does on the frame-lent path. -/
theorem ThunkForce.ownRunFieldSharedDisjoint {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkForce.ownRunFieldSharedDisjointW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ
    ht2 hsh₂ hAD

/-- **`ThunkGetAny.ownRunFieldShared` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkGetAny.ownRunFieldShared` is its compatibility
form. -/
theorem ThunkGetAny.ownRunFieldSharedW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  ThunkForce.ownRunFieldSharedW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2 hsh₂
    hAD

/-- **`lean_thunk_get(t)` on an unforced thunk borrowed from a field that
the closure's code shares**: `lean_thunk_get` of an unforced thunk is
`lean_thunk_get_core` (lean.h:1744-1748), so this is
`ThunkForce.ownRunFieldShared`, stated for `ThunkGetAny`'s callers. (A
forced thunk's read takes no step and is `ThunkGetAny.ownRunField`'s.) -/
theorem ThunkGetAny.ownRunFieldShared {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      CallAccessible hf u z ∧ u.g.OwnsEdge z t ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkGetAny.ownRunFieldSharedW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2 hsh₂
    hAD

/-- **`ThunkGetOwn.ownRunFieldShared` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkGetOwn.ownRunFieldShared` is its compatibility
form. -/
theorem ThunkGetOwn.ownRunFieldSharedW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) ∧
      ∀ V' rd', Inc r u.g.V u.g.rd (.ok (V', rd')) →
        ∃ (c' p' : Nat → Nat) (w : RunState),
          GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c' p' σ w ∧
          (∃ c'' p'' : Nat → Nat, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c'' p'' u w) ∧
          w.g.V = V' ∧ w.g.rd = rd' ∧ (∀ q, w.mine q = σ.mine q + resultRefs r q) ∧
          w.hfTok = σ.hfTok ∧ Discipline Q hf w ∧ w.Laid A hf ∧ w.g.TokensOK ∧ w.g.CallIdle ∧
          CallAccessible hf w z ∧ w.g.OwnsEdge z t := by
  obtain ⟨c₁, p₁, u₀, v, u, hrun, huV, hurd, hph, hlk, htv, rfl, hum, huhf, hdu, hlu, htu, hui, hzu, hezu,
      hres⟩ :=
    ThunkForce.ownRunFieldSharedW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD
  refine ⟨c₁, p₁, u₀, v, _, hrun, huV, hurd, hph, hlk, rfl, hres, fun V' rd' hinc => ?_⟩
  have htu' : CallAccessible hf (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))) t := by
    obtain ⟨oz, hoz, hlt⟩ := hezu
    exact .edge hzu hoz (by omega) trivial
  have hdomR : ¬ IsScalar r →
      r ∉ (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.D ∧
      CountWordAt A (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.V
        (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.rd r ∧
      (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.V.CountApart r ∧
      CallAccessible hf (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))) r ∧
      (Q r → ∀ o, (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.V.heap r =
        some o → o.1.rc ≤ 0) := fun hs => by
    obtain ⟨o, ho, hsh⟩ := hres hs
    have hr0 : r ≠ 0 := (hlu.1.ok ho).1.1
    have htt : (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.V.heap t =
        some (hdr₂, .sealed .thunk size [r, 0]) := AllocView.setThunk_heap_self _ _ _ _ _ _
    obtain ⟨h1, h2, h3, h4⟩ := hdu.incDomain_reach (w := r) hlu htu' htt (by simp [ObjBody.refs, hs, hr0])
    refine ⟨h1, h2, h3, h4, fun _ o' ho' => ?_⟩
    rw [ho] at ho'; cases ho'
    simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hsh
    omega
  obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, -, hwi⟩ :=
    OwnStepM.incRun (Q := Q) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) _ hinc hdu.inv hui hdomR
  have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ w := hrun.append hrun₂
  have hmw : ∀ q, w.mine q = σ.mine q + resultRefs r q := fun q => by rw [hwm, hum]
  obtain ⟨hdw, -⟩ := GRun.call hR hd
  obtain ⟨-, hzw, hezw⟩ := hR.fieldPath hd (fun q => by rw [hmw q]; omega) hpath hedge
  exact ⟨_, _, w, hR, ⟨_, _, hrun₂⟩, hwV, hwrd, hmw, by rw [hwhf, huhf], hdw, GRun.laid hR hd hl,
    GRun.tokens hR hd hl htk, hwi, hzw, hezw⟩

/-- **`lean_thunk_get_own(t)` on an unforced thunk borrowed from a field
that the closure's code shares**: `ThunkForce.ownRunFieldShared`, then
the result's `lean_inc` (`OwnStepM.incRun`, the result reached through
the parent's edge and the thunk's, `Discipline.incDomain_reach`; a heap
result shared by its marking, so of no single-threaded object of `Q`:
nothing beyond the forcing's premises asked). The call ends holding what
it held and the returned reference, in a laid-out state of the
discipline with well-formed tokens, idle, the parent's edge kept. -/
theorem ThunkGetOwn.ownRunFieldShared {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) ∧
      ∀ V' rd', Inc r u.g.V u.g.rd (.ok (V', rd')) →
        ∃ (c' p' : Nat → Nat) (w : RunState),
          GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c' p' σ w ∧
          (∃ c'' p'' : Nat → Nat, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c'' p'' u w) ∧
          w.g.V = V' ∧ w.g.rd = rd' ∧ (∀ q, w.mine q = σ.mine q + resultRefs r q) ∧
          w.hfTok = σ.hfTok ∧ Discipline Q hf w ∧ w.Laid A hf ∧ w.g.TokensOK ∧ w.g.CallIdle ∧
          CallAccessible hf w z ∧ w.g.OwnsEdge z t :=
  have _ := hsc
  ThunkGetOwn.ownRunFieldSharedW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2 hsh₂
    hAD

/-- **`ThunkGetOwn.ownRunFieldSharedInc` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkGetOwn.ownRunFieldSharedInc` is its compatibility
form. -/
theorem ThunkGetOwn.ownRunFieldSharedIncW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (c₀ p₀ c p : Nat → Nat) (u w : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₀ p₀ σ u ∧
      u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      (∃ c' p' : Nat → Nat, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c' p' u w) ∧
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ w ∧
      Inc r u.g.V u.g.rd (.ok (w.g.V, w.g.rd)) ∧
      (∀ q, w.mine q = σ.mine q + resultRefs r q) ∧
      w.hfTok = σ.hfTok ∧ Discipline Q hf w ∧ w.Laid A hf ∧ w.g.TokensOK ∧ w.g.CallIdle ∧
      CallAccessible hf w z ∧ w.g.OwnsEdge z t := by
  obtain ⟨c₀, p₀, -, v, u, hrun, -, -, -, -, hu, hres, hinc⟩ :=
    ThunkGetOwn.ownRunFieldSharedW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD
  have hI : ∃ V' rd', Inc r u.g.V u.g.rd (.ok (V', rd')) := by
    by_cases hs : IsScalar r
    · exact ⟨u.g.V, u.g.rd, by simp [Inc, hs]⟩
    · obtain ⟨o, ho, -⟩ := hres hs
      refine ⟨{ u.g.V with heap := u.g.V.heap.setRc r (incRefN o.1.rc 1) },
        writeBytes u.g.rd r (rcBytes (incRefN o.1.rc 1)), ?_⟩
      simp only [Inc, hs, ite_false]
      exact ⟨o, ho, rfl, fun x hx => writeBytes_writesOnly _ r _ x (by simpa [rcBytes] using hx),
        writeBytes_bytesAt _ _ _⟩
  obtain ⟨V', rd', hI⟩ := hI
  obtain ⟨c, p, w, hR, huw, hwV, hwrd, hrest⟩ := hinc V' rd' hI
  exact ⟨c₀, p₀, c, p, u, w, hrun, by rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _, huw, hR,
    by rw [hwV, hwrd]; exact hI, hrest⟩

/-- **`ThunkGetOwn.ownRunFieldShared`, its `lean_inc` taken**: the
forcing's run to the store's state `u`, the thunk forced to the result
there, and at `u` the result's increment succeeds (a scalar's a no-op;
a heap result's, live and shared there, `Inc`'s count update, which for
a persistent or frozen count writes the count unchanged, `incRefN`, the
reference acquired all the same, `OwnStepM.incRun`), the run extending
from `u` through it to one ending holding the returned reference. -/
theorem ThunkGetOwn.ownRunFieldSharedInc {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {z t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hpath : OwnedReach σ.g.V.heap σ.g.L Q (fun a => Q a ∧ 0 < σ.mine a + hf a) z)
    (hedge : σ.g.OwnsEdge z t) (htQ : ¬ Q t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (c₀ p₀ c p : Nat → Nat) (u w : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₀ p₀ σ u ∧
      u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      (∃ c' p' : Nat → Nat, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c' p' u w) ∧
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ w ∧
      Inc r u.g.V u.g.rd (.ok (w.g.V, w.g.rd)) ∧
      (∀ q, w.mine q = σ.mine q + resultRefs r q) ∧
      w.hfTok = σ.hfTok ∧ Discipline Q hf w ∧ w.Laid A hf ∧ w.g.TokensOK ∧ w.g.CallIdle ∧
      CallAccessible hf w z ∧ w.g.OwnsEdge z t :=
  have _ := hsc
  ThunkGetOwn.ownRunFieldSharedIncW σ hd hl htk hidle hpath hedge htQ ht hc hpos hw1 hz1 happ ht2
    hsh₂ hAD

end LeanObjectModel
