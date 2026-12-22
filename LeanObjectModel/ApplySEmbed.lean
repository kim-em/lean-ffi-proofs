/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplySFix

/-!
# A3d-3a's interleaved application as A3d-3b's with no inner step (milestone 5, A3d-3b)

With the inner policy that admits no other threads' step inside a phase
(`ApplyNoInner`): A3d-3a's domain is A3d-3b's (`ApplyDomI.toS`), its
realized transcript is A3d-3b's with each batch phase's log of
operations (`ApplyEnvSteps.toS`), and every A3d-3a transcript has such a
stepped one (`ApplyAuxI.toS`), so `ApplyAuxI.nestRun` follows from
`ApplyAuxI.nestRunS₁_of` (`ApplyAuxI.nestRunS_batch`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

theorem ILifts.mono {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop}
    {Fin Fin' : RunState → CallState → Prop} (hF : ∀ σ s, Fin σ s → Fin' σ s) :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      ILifts A Ψ Q₀ Q hf G Fin σ s evs → ILifts A Ψ Q₀ Q hf G Fin' σ s evs
  | [], σ, s, h => hF σ s h
  | .own _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, fun K₂ hK hd hl ht => ILifts.mono hF evs _ _ (h.2.2 K₂ hK hd hl ht)⟩
  | .env _ _ :: evs, _, _, h =>
    fun c p σ' hs hV hrd hd hl ht => ILifts.mono hF evs _ _ (h c p σ' hs hV hrd hd hl ht)
  | .mark _ _ _ _ :: evs, _, _, h =>
    ⟨h.1, fun τ hm hV hrd hd hl ht => ILifts.mono hF evs _ _ (h.2 τ hm hV hrd hd hl ht)⟩
  | .refSwap _ _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      fun hd hl ht => ILifts.mono hF evs _ _ (h.2.2.2.2.2.2 hd hl ht)⟩

theorem ILiftsAt.mono {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader} {P P' : Nat → RunState → Prop}
    (h : ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P) (hP : ∀ g τ, P g τ → P' g τ) :
    ILiftsAt A Ψ Q₀ Q hf E κ spec xs V rd P' := fun hd hl ht hi hV hrd hm hmt hpre => by
  obtain ⟨hL, hall⟩ := h hd hl ht hi hV hrd hm hmt hpre
  exact ⟨hL, fun io g V₂ rd₂ hx => ILifts.mono (fun τ _ h => ⟨h.1, hP g τ h.2⟩) _ _ _
    (hall io g V₂ rd₂ hx)⟩

/-- The scalar arm's drops' end, from a state holding the arguments, is
`ApplyEnd`'s. -/
theorem ApplyDecsEnd.applyEnd {Q : Nat → Prop} {hf : Nat → Nat} {s u : RunState} {f : Nat}
    {args : List Nat} (hr : ApplyReady A Q hf s) (hfs : IsScalar f)
    (hw : ∀ q, argRefs (f :: args) q ≤ s.mine q) (hru : ApplyReady A Q hf u)
    (h : ApplyDecsEnd args s u) :
    ApplyEnd A Q hf s f args f u.g.V u.g.rd (DecEachSkips args s.g.V s.g.rd u.g.V u.g.rd) u := by
  obtain ⟨-, hK, hm, hh, hD, hdl, hraw, hrv, hmk, hpd, hmt, hft⟩ := h
  refine ⟨hru.1, hru.2.1, hru.2.2.1, hru.2.2.2, rfl, rfl, fun q => ?_, hft, fun q => ?_, hK, hD, hdl,
    hraw, hrv, hmk, hpd, hmt⟩
  · have := hw q
    rw [hm, argRefs_cons_scalar hfs] at *
    simp only [resultRefs, hfs, not_true_eq_false, and_false, ↓reduceIte, Nat.add_zero]; omega
  · have := hw q; have := hr.1.held_ge q
    rw [hh, argRefs_cons_scalar hfs] at *
    simp only [resultRefs, hfs, not_true_eq_false, and_false, ↓reduceIte, Nat.add_zero]; omega

theorem ApplyPhaseLog.NoInner.of_admitted {log : ApplyPhaseLog} (h₀ : ∀ e ∈ log.head?, e.1 = [])
    (h : ∀ i (hi : i < log.length), 0 < i → log[i].1 = []) : ApplyPhaseLog.NoInner log := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  cases i with
  | zero => exact h₀ _ (by cases log with | nil => cases hi | cons _ _ => rfl)
  | succ i => exact h _ hi (Nat.succ_pos _)

/-- **A3d-3a's domain is A3d-3b's with no inner step**: each phase's
domain walked operation by operation from A3d-3a's, the continuations
the same at the batch phases' end states. -/
theorem ApplyDomI.toS {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {B : ApplyBoundaryPolicy} {P : Nat → RunState → Prop} :
    ∀ (fuel : Nat) (σ : RunState) (f : Nat) (args : List Nat),
      ApplyDomI A Ψ Q₀ Q hf S E B P fuel σ f args →
      ApplyDomS A Ψ Q₀ Q hf S E B ApplyNoInner P fuel σ f args
  | 0, _, _, _, _ => trivial
  | fuel + 1, σ, f, args, h => fun es s hB htr hw => by
    have h' := h es s hB htr
    by_cases hfs : IsScalar f
    · simp only [hfs, ↓reduceIte] at h' ⊢
      obtain ⟨hdd, hK⟩ := h'
      intro ps hps
      simp only [ApplyPhaseProg, Option.some.injEq] at hps
      subst hps
      exact (ApplyDomWalk.of_ready fun hrs => ApplyDomWalk.decs args s hdd fun u hru hend =>
        hK _ _ hend.1 u (hend.applyEnd hrs hfs hw hru)).dom 0
    · simp only [hfs, ↓reduceIte] at h' ⊢
      have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
        rw [← argRefs_cons_obj hfs]; exact hw q
      have hf1 : 1 ≤ s.mine f := by have := hargs f; simp only [single_self] at this; omega
      intro hdr fn ar fixed ho
      have h'' := h' hdr fn ar fixed ho
      revert h''
      cases applyCase fixed.length ar args.length with
      | under =>
        rintro ⟨hPk, hRD, hK⟩
        refine ⟨fun r log t hrs hph hadm => ?_, fun r ps hps => ?_⟩
        · obtain ⟨ps, hp, hsteps, -, hhead⟩ := hph.steps
          rw [ApplyPhaseProg.under_eq ho, Option.some.injEq] at hp
          subst hp
          exact hPk r t.1 t.2 (FixArgs.ofSteps hrs hf1 ho hsteps (.of_admitted hhead hadm))
        · rw [ApplyPhaseProg.under_eq ho, Option.some.injEq] at hps
          subst hps
          exact (ApplyDomWalk.of_ready fun hrs => ApplyDomWalk.under hfs ho hargs hRD
            fun log t hs hn u hend => hK r t.1 t.2 (FixArgs.ofSteps hrs hf1 ho hs hn) u hend).dom 0
      | exact =>
        rintro ⟨hRD, hK⟩
        intro ps hps
        have hp' : ApplyPhaseProg (.exact f) (s.g.V, s.g.rd) =
            some (ApplyReleaseProg f (hdr, .closure fn ar fixed)) := by
          simp only [ApplyPhaseProg]; rw [show s.g.V.heap f = _ from ho]
        rw [hp', Option.some.injEq] at hps
        subst hps
        exact (ApplyDomWalk.release ho hf1 hRD fun u _ hRE spec hS =>
          hK spec hS _ _ hRE.2.1 u hRE).dom 0
      | over rf =>
        rintro ⟨hQf, hex, hws, hdrop, hQf', hnext⟩
        refine ⟨hQf', fun m hrf hhdr ps hps => ?_⟩
        subst hrf hhdr
        rw [ApplyPhaseProg.over_eq, Option.some.injEq] at hps
        subst hps
        refine (ApplyDomWalk.over ho hf1 hQf hex hws hdrop fun u _ hOE hb spec hS es' e hB' htr' => ?_).dom 0
        obtain ⟨⟨fn', ar', ho', hoc⟩, -⟩ := id hOE
        rw [ho] at ho'; cases ho'
        refine (hnext spec hS m.n u.g.V u.g.rd hoc u hOE es' e hB' htr').mono fun g τ hP es'' w hB'' htr'' => ?_
        obtain ⟨hRD, hcont⟩ := hP es'' w hB'' htr''
        exact ⟨hRD, fun V₃ rd₃ hret σ₃ hx =>
          ApplyDomI.toS fuel σ₃ _ _ (hcont V₃ rd₃ (by rw [← hb]; exact hret) σ₃ hx)⟩

end LeanObjectModel
