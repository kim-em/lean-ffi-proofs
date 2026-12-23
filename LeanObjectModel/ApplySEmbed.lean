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

theorem ILiftsP.mono {Q₀ Q Pw : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop}
    {Fin Fin' : RunState → CallState → Prop} (hF : ∀ σ s, Fin σ s → Fin' σ s) :
    ∀ (evs : List CallEvent) (σ : RunState) (s : CallState),
      ILiftsP A Ψ Q₀ Q Pw hf G Fin σ s evs → ILiftsP A Ψ Q₀ Q Pw hf G Fin' σ s evs
  | [], σ, s, h => hF σ s h
  | .own _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, fun K₂ hK hd hl ht => ILiftsP.mono hF evs _ _ (h.2.2 K₂ hK hd hl ht)⟩
  | .env _ _ :: evs, _, _, h =>
    fun c p σ' hs hV hrd hd hl ht => ILiftsP.mono hF evs _ _ (h c p σ' hs hV hrd hd hl ht)
  | .mark _ _ _ _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, fun τ hm hV hrd hd hl ht => ILiftsP.mono hF evs _ _ (h.2.2 τ hm hV hrd hd hl ht)⟩
  | .refSwap _ _ _ :: evs, _, _, h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      fun hd hl ht => ILiftsP.mono hF evs _ _ (h.2.2.2.2.2.2.2 hd hl ht)⟩

theorem ILiftsAtP.mono {Q₀ Q Pw : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {spec : CodeSpec} {xs : List Nat} {V : AllocView} {rd : ByteReader} {P P' : Nat → RunState → Prop}
    (h : ILiftsAtP A Ψ Q₀ Q Pw hf E κ spec xs V rd P) (hP : ∀ g τ, P g τ → P' g τ) :
    ILiftsAtP A Ψ Q₀ Q Pw hf E κ spec xs V rd P' := fun hd hl ht hi hV hrd hm hmt hpre => by
  obtain ⟨hL, hall⟩ := h hd hl ht hi hV hrd hm hmt hpre
  exact ⟨hL, fun io g V₂ rd₂ hx => ILiftsP.mono (fun τ _ h => ⟨h.1, hP g τ h.2⟩) _ _ _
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
        refine ⟨fun r log t hrs hph hadm _ => ?_, fun r _ ps hps => ?_⟩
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

/-! ## A3d-3a's transcripts as A3d-3b's -/

/-- A phase of a transcript converted from A3d-3a's: a log with no inner
step, which is the phase's operations (`ApplyPhaseS`) wherever the
application's run can reach its start, holding the closure it reads. -/
def ApplyPhaseR (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (E : RuntimeEnv A) :
    ApplyPhaseRel ApplyPhaseLog := fun op s log out =>
  ApplyPhaseLog.NoInner log ∧ ∀ u : RunState, (u.g.V, u.g.rd) = s → ApplyReady A Q hf u →
    op.Holds u → ApplyPhaseS A E op s log out

/-- A phase's block with its log mapped. -/
def ApplyBlock.map {Lg Lg' : Type} (h : Lg → Lg') (b : ApplyBlock Lg) : ApplyBlock Lg' :=
  ⟨b.before, h b.log, b.stop⟩

/-- A transcript with its phases' logs mapped. -/
def ApplyObsI.map {Lg Lg' : Type} (h : Lg → Lg') : ApplyObsI Lg → ApplyObsI Lg'
  | .scalar b after => .scalar (b.map h) after
  | .under b r after => .under (b.map h) r after
  | .underAbort before log => .underAbort before (h log)
  | .exact b d enter io r v after => .exact (b.map h) d enter io r v after
  | .exactAbort b d enter io => .exactAbort (b.map h) d enter io
  | .over b d m enter io g v c rest => .over (b.map h) d m enter io g v (c.map h) (rest.map h)
  | .overAbort b d m enter io => .overAbort (b.map h) d m enter io

/-- A log for a phase, its operations wherever a reached state holding
the closure starts it, when each such start has one. -/
theorem ApplyPhaseR.choose {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {op : ApplyPhaseOp}
    {s : ApplySnap} {out : Outcome ApplySnap}
    (h : ∀ u : RunState, (u.g.V, u.g.rd) = s → ApplyReady A Q hf u → op.Holds u →
      ∃ log, ApplyPhaseLog.NoInner log ∧ ApplyPhaseS A E op s log out) :
    ∃ log, ApplyPhaseR A Q hf E op s log out := by
  by_cases hex : ∃ log, ApplyPhaseLog.NoInner log ∧ ApplyPhaseS A E op s log out
  · obtain ⟨log, hn, hs⟩ := hex; exact ⟨log, hn, fun _ _ _ _ => hs⟩
  · exact ⟨[], .nil, fun u hu hr hh => absurd (h u hu hr hh) hex⟩

theorem ApplyReady.incLaid {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {f : Nat} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} (hr : ApplyReady A Q hf u) (hf1 : 1 ≤ u.mine f)
    (ho : u.g.V.heap f = some (hdr, .closure fn ar fixed)) :
    IncLaid A u.g.V u.g.rd (ObjBody.closure fn ar fixed).refs :=
  fun _ hw => ⟨(hr.1.incDomain hr.2.1 hf1 ho hw).2.1, (hr.1.incDomain hr.2.1 hf1 ho hw).2.2.1⟩

theorem ApplyPhaseLog.NoInner.head {log : ApplyPhaseLog} (h : ApplyPhaseLog.NoInner log) :
    ∀ e ∈ log.head?, e.1 = [] := fun e he => h e (List.mem_of_mem_head? he)

/-- **Every A3d-3a transcript has an A3d-3b one**, with the same
boundaries, codes and outcome, each batch phase's log its operations
with no inner step wherever the run can reach the phase holding the
closure (`FixArgs.toPhaseS`, `ReleaseClosure.toSteps`,
`OverCall.toSteps`, `OverReturn.toPhaseS`, `DecEach.toSteps`). -/
theorem ApplyAuxI.toS {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {fuel f : Nat} {args : List Nat} {s₀ : ApplySnap} {obs : ApplyObsI Unit}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ApplyAuxI S (ApplyPhaseB E) fuel f args s₀ obs out) :
    ∃ obs' : ApplyObsI ApplyPhaseLog, obs = obs'.map (fun _ => ()) ∧
      ApplyAuxI S (ApplyPhaseR A Q hf E) fuel f args s₀ obs' out := by
  induction h with
  | @scalar fuel f args s₀ b after hfs hph =>
    obtain ⟨log, hR⟩ := ApplyPhaseR.choose (Q := Q) (hf := hf) (E := E) (op := .scalar args) (s := b.before.endAt s₀) (out := .ok b.stop) (fun u hu _ _ => by
      obtain ⟨t, et, hdec⟩ := hph; cases et
      rw [← hu] at hdec ⊢
      obtain ⟨log, hn, hs⟩ := DecEach.toSteps (E := E) hdec
      exact ⟨log, hn, _, _, rfl, rfl, hn.head, hs, fun _ _ _ h => by cases h⟩)
    exact ⟨.scalar ⟨b.before, log, b.stop⟩ after, rfl, .scalar hfs hR⟩
  | @under fuel f r args s₀ b after hdr d hfs ho hcase hph =>
    obtain ⟨log, hR⟩ := ApplyPhaseR.choose (Q := Q) (hf := hf) (E := E) (op := .under f args r) (s := b.before.endAt s₀) (out := .ok b.stop) (fun u hu hr hh => by
      obtain ⟨t, et, hfa⟩ := hph; cases et
      rw [← hu] at hfa ⊢
      exact FixArgs.toPhaseS hr hh hfa)
    exact ⟨.under ⟨b.before, log, b.stop⟩ r after, rfl, .under hfs ho hcase hR⟩
  | @underAbort fuel f args s₀ before log hdr d hfs ho hcase hph =>
    exact ⟨.underAbort before [], rfl, .underAbort hfs ho hcase
      ⟨.nil, fun _ _ _ _ => ⟨hph.1, rfl⟩⟩⟩
  | @exact fuel f r args s₀ v b enter after io hdr d hfs ho hcase hph hcode =>
    obtain ⟨log, hR⟩ := ApplyPhaseR.choose (Q := Q) (hf := hf) (E := E) (op := .exact f) (s := b.before.endAt s₀) (out := .ok b.stop) (fun u hu hr hh => by
      obtain ⟨t, et, hrel⟩ := hph; cases et
      rw [← hu] at hrel ho ⊢
      simp only at hrel ho
      obtain ⟨hdr', fn', ar', fixed', ho', log, hn, hs⟩ := ReleaseClosure.toSteps (E := E) hrel
        fun o ho'' _ => by rw [ho] at ho''; cases ho''; exact hr.incLaid hh ho
      rw [ho] at ho'; cases ho'
      exact ⟨log, hn, _, _, by simp only [ApplyPhaseProg]; rw [show u.g.V.heap f = _ from ho], rfl,
        hn.head, hs, fun _ _ _ h => by cases h⟩)
    exact ⟨.exact ⟨b.before, log, b.stop⟩ d enter io r v after, rfl, .exact hfs ho hcase hR hcode⟩
  | @exactAbort fuel f args s₀ b enter io hdr d hfs ho hcase hph hcode =>
    obtain ⟨log, hR⟩ := ApplyPhaseR.choose (Q := Q) (hf := hf) (E := E) (op := .exact f) (s := b.before.endAt s₀) (out := .ok b.stop) (fun u hu hr hh => by
      obtain ⟨t, et, hrel⟩ := hph; cases et
      rw [← hu] at hrel ho ⊢
      simp only at hrel ho
      obtain ⟨hdr', fn', ar', fixed', ho', log, hn, hs⟩ := ReleaseClosure.toSteps (E := E) hrel
        fun o ho'' _ => by rw [ho] at ho''; cases ho''; exact hr.incLaid hh ho
      rw [ho] at ho'; cases ho'
      exact ⟨log, hn, _, _, by simp only [ApplyPhaseProg]; rw [show u.g.V.heap f = _ from ho], rfl,
        hn.head, hs, fun _ _ _ h => by cases h⟩)
    exact ⟨.exactAbort ⟨b.before, log, b.stop⟩ d enter io, rfl, .exactAbort hfs ho hcase hR hcode⟩
  | @over fuel f g args s₀ v b c enter io d m rest out hfs ho hcase hph hcode hcl _ ih =>
    obtain ⟨rest', hrest, hR'⟩ := ih
    obtain ⟨log, hR⟩ := ApplyPhaseR.choose (Q := Q) (hf := hf) (E := E) (op := .over f d m) (s := b.before.endAt s₀) (out := .ok b.stop) (fun u hu hr hh => by
      obtain ⟨t, et, hoc, hbt⟩ := hph; cases et
      rw [← hu] at hoc ho ⊢
      simp only at hoc ho
      obtain ⟨log, hn, hs⟩ := OverCall.toSteps (E := E) hoc ho fun _ => hr.incLaid hh ho
      exact ⟨log, hn, _, _, ApplyPhaseProg.over_eq _ _ _ _, rfl, hn.head, hs,
        fun _ _ _ e => by cases e; exact hbt⟩)
    obtain ⟨logc, hRc⟩ := ApplyPhaseR.choose (Q := Q) (hf := hf) (E := E) (op := .cleanup f m) (s := c.before.endAt v) (out := .ok c.stop) (fun _ _ _ _ => by
      obtain ⟨t, et, hret⟩ := hcl; cases et
      exact OverReturn.toPhaseS (E := E) hret)
    exact ⟨.over ⟨b.before, log, b.stop⟩ d m enter io g v ⟨c.before, logc, c.stop⟩ rest',
      by rw [hrest]; rfl, .over hfs ho hcase hR hcode hRc hR'⟩
  | @overAbort fuel f args s₀ b enter io d m hfs ho hcase hph hcode =>
    obtain ⟨log, hR⟩ := ApplyPhaseR.choose (Q := Q) (hf := hf) (E := E) (op := .over f d m) (s := b.before.endAt s₀) (out := .ok b.stop) (fun u hu hr hh => by
      obtain ⟨t, et, hoc, hbt⟩ := hph; cases et
      rw [← hu] at hoc ho ⊢
      simp only at hoc ho
      obtain ⟨log, hn, hs⟩ := OverCall.toSteps (E := E) hoc ho fun _ => hr.incLaid hh ho
      exact ⟨log, hn, _, _, ApplyPhaseProg.over_eq _ _ _ _, rfl, hn.head, hs,
        fun _ _ _ e => by cases e; exact hbt⟩)
    exact ⟨.overAbort ⟨b.before, log, b.stop⟩ d m enter io, rfl, .overAbort hfs ho hcase hR hcode⟩

/-! ## A3d-3a's realized transcripts as A3d-3b's -/

/-- A boundary's realization ends at the view and bytes its list ends at. -/
theorem ApplyGapTraceP.snap {Q Pw : Nat → Prop} {hf : Nat → Nat} :
    ∀ {s u : RunState} {es : ApplyGap}, ApplyGapTraceP A Ψ Q Pw hf s es u →
      (u.g.V, u.g.rd) = es.endAt (s.g.V, s.g.rd)
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ hV hrd h => by rw [h.snap, hV, hrd]; rfl

theorem ApplyGapTakeP.mono {Q Pw : Nat → Prop} {hf : Nat → Nat} {B : ApplyBoundaryPolicy}
    {j : ApplyBoundary} {es : ApplyGap} {s : RunState} {K K' : RunState → Prop}
    (h : ApplyGapTakeP A Ψ Q Pw hf B j es s K) (hK : ∀ u, ApplyGapTraceP A Ψ Q Pw hf s es u → K u → K' u) :
    ApplyGapTakeP A Ψ Q Pw hf B j es s K' := by
  obtain ⟨hB, u, htr, hk⟩ := h
  exact ⟨hB, u, htr, hK u htr hk⟩

theorem ApplyCodePathP.mono {Q₀ Q Pw : Nat → Prop} {hf : Nat → Nat} {b : RunState} {xs : List Nat}
    {io : ICallObs} {K K' : RunState → Prop} (h : ApplyCodePathP A Ψ Q₀ Q Pw hf b xs io K)
    (hK : ∀ u, K u → K' u) : ApplyCodePathP A Ψ Q₀ Q Pw hf b xs io K' := by
  obtain ⟨t, htr, hk⟩ := h
  exact ⟨t, htr, hK _ hk⟩

theorem OverExit.snap {rf : Bool} {f : Nat} {hdr : ObjHdr} {n : Nat} {s σ₃ : RunState}
    {V₃ : AllocView} {rd₃ : ByteReader} (h : OverExit rf f hdr n s V₃ rd₃ σ₃) :
    (σ₃.g.V, σ₃.g.rd) = (V₃, rd₃) := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; rfl

/-- **A3d-3a's realized transcript is A3d-3b's with no inner step**: for
a transcript converted by `ApplyAuxI.toS`, each phase's operations'
post-states compose to the batch phase's end state
(`ApplyPostWalk.decs`, `.under`, `.release`, `.over`), where A3d-3a's
realization continues. -/
theorem ApplyEnvSteps.toS {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {B : ApplyBoundaryPolicy} {fuel f : Nat} {args : List Nat} {s₀ : ApplySnap}
    {obs : ApplyObsI ApplyPhaseLog} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ApplyAuxI S (ApplyPhaseR A Q hf E) fuel f args s₀ obs out) :
    ∀ σ : RunState, (σ.g.V, σ.g.rd) = s₀ →
      ApplyEnvSteps A Ψ Q₀ Q hf B σ f args (obs.map fun _ => ()) →
      ApplyEnvStepsS A Ψ Q₀ Q hf B ApplyNoInner σ f args obs := by
  induction h with
  | @scalar fuel f args s₀ b after hfs hph =>
    intro σ hσ henv
    simp only [ApplyObsI.map, ApplyBlock.map, ApplyEnvStepsP] at henv
    refine henv.mono fun s htr hK hr hw ps hps => ?_
    have hsn : (s.g.V, s.g.rd) = b.before.endAt s₀ := by rw [htr.snap, hσ]
    obtain ⟨hn, hS⟩ := hph
    have hph := hS s hsn hr trivial
    rw [← hsn] at hph
    obtain ⟨ps', hp, hsteps, -, -⟩ := hph.steps
    rw [hp, Option.some.injEq] at hps; subst hps
    simp only [ApplyPhaseProg, Option.some.injEq] at hp; subst hp
    refine (ApplyPostWalk.decs args s hsteps hn (fun u hru ht hend => ?_) hr).env 0
    have hE := hend.applyEnd hr hfs hw hru
    rw [show u.g.V = b.stop.1 from congrArg Prod.fst ht,
      show u.g.rd = b.stop.2 from congrArg Prod.snd ht] at hE
    exact hK hr u hE
  | @under fuel f r args s₀ b after hdr d hfs ho hcase hph =>
    intro σ hσ henv
    simp only [ApplyObsI.map, ApplyBlock.map, ApplyEnvStepsP] at henv
    refine henv.mono fun s htr hK => ⟨fun i hi _ => hph.1 _ (List.getElem_mem hi), fun hr hw ps hps => ?_⟩
    have hsn : (s.g.V, s.g.rd) = b.before.endAt s₀ := by rw [htr.snap, hσ]
    have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
      rw [← argRefs_cons_obj hfs]; exact hw q
    have hf1 : 1 ≤ s.mine f := by have := hargs f; simp only [single_self] at this; omega
    obtain ⟨hn, hS⟩ := hph
    have hph := hS s hsn hr hf1
    rw [← hsn] at hph ho
    obtain ⟨ps', hp, hsteps, -, -⟩ := hph.steps
    rw [hp, Option.some.injEq] at hps; subst hps
    rw [ApplyPhaseProg.under_eq ho, Option.some.injEq] at hp; subst hp
    exact (ApplyPostWalk.under hr hfs ho hargs hsteps hn fun u hend => hK hr u hend).env 0
  | @underAbort =>
    intro σ _ henv
    simp only [ApplyObsI.map, ApplyEnvStepsP] at henv
  | @exact fuel f r args s₀ v b enter after io hdr d hfs ho hcase hph hcode =>
    intro σ hσ henv
    simp only [ApplyObsI.map, ApplyBlock.map, ApplyEnvStepsP] at henv
    refine henv.mono fun s htr hK hr hw ps hps => ?_
    have hsn : (s.g.V, s.g.rd) = b.before.endAt s₀ := by rw [htr.snap, hσ]
    have hf1 : 1 ≤ s.mine f := by
      have := hw f; rw [argRefs_cons_obj hfs] at this; simp only [single_self] at this; omega
    obtain ⟨hn, hS⟩ := hph
    have hph := hS s hsn hr hf1
    rw [← hsn] at hph ho
    obtain ⟨ps', hp, hsteps, -, -⟩ := hph.steps
    rw [hp, Option.some.injEq] at hps; subst hps
    have hp' : ApplyPhaseProg (.exact f) (s.g.V, s.g.rd) =
        some (ApplyReleaseProg f (hdr, .closure d.fn d.ar d.fixed)) := by
      simp only [ApplyPhaseProg]; rw [show s.g.V.heap f = _ from ho]
    rw [hp', Option.some.injEq] at hp; subst hp
    refine (ApplyPostWalk.release hr ho hf1 hsteps hn fun u hru ht hRE => ?_).env 0
    rw [show u.g.V = b.stop.1 from congrArg Prod.fst ht,
      show u.g.rd = b.stop.2 from congrArg Prod.snd ht] at hRE
    exact hK hr u hRE hru
  | @exactAbort =>
    intro σ _ henv
    simp only [ApplyObsI.map, ApplyEnvStepsP] at henv
  | @over fuel f g args s₀ v b c enter io d m rest out hfs ho hcase hph hcode hcl _ ih =>
    intro σ hσ henv
    simp only [ApplyObsI.map, ApplyBlock.map, ApplyEnvStepsP] at henv
    refine henv.mono fun s htr hK hr hw ps hps => ?_
    have hsn : (s.g.V, s.g.rd) = b.before.endAt s₀ := by rw [htr.snap, hσ]
    have hf1 : 1 ≤ s.mine f := by
      have := hw f; rw [argRefs_cons_obj hfs] at this; simp only [single_self] at this; omega
    obtain ⟨hn, hS⟩ := hph
    have hph := hS s hsn hr hf1
    rw [← hsn] at hph ho
    obtain ⟨ps', hp, hsteps, -, -⟩ := hph.steps
    rw [hp, Option.some.injEq] at hps; subst hps
    rw [ApplyPhaseProg.over_eq, Option.some.injEq] at hp; subst hp
    refine (ApplyPostWalk.over hr ho hf1 hsteps hn fun u hru ht hOE => ?_).env 0
    rw [show u.g.V = b.stop.1 from congrArg Prod.fst ht,
      show u.g.rd = b.stop.2 from congrArg Prod.snd ht] at hOE
    refine (hK hr u hOE hru).mono fun e _ he hre => (he hre).mono fun w hw' hrw =>
      (hw' hrw).mono fun x _ hx hrx u₃ hox => ih u₃ ?_ (hx hrx u₃ hox)
    exact hox.snap
  | @overAbort =>
    intro σ _ henv
    simp only [ApplyObsI.map, ApplyBlock.map, ApplyEnvStepsP] at henv

/-! ## `ApplyAuxI.nestRun` through the stepped phases -/

/-- **`ApplyAuxI.nestRun` through A3d-3b's stepped phases**: its premises
and its conclusion, proved by `ApplyAuxI.nestRunS₁_of` with no inner
step, from the transcript `ApplyAuxI.toS` gives, its domain
(`ApplyDomI.toS`) and its realization (`ApplyEnvSteps.toS`): A3d-3b's
trusted text admits every application A3d-3a's does. -/
theorem ApplyAuxI.nestRunS_batch {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {B : ApplyBoundaryPolicy} {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {fuel : Nat} {f : Nat} {args : List Nat} {s₀ : ApplySnap} {obs : ApplyObsI Unit}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ApplyAuxI S (ApplyPhaseB E) fuel f args s₀ obs out) :
    ∀ (σ : RunState) {r : Nat} {V' : AllocView} {rd' : ByteReader},
      (σ.g.V, σ.g.rd) = s₀ → out = .ok (r, V', rd') →
      ApplyDomI A Ψ Q₀ Q hf S E B P fuel σ f args →
      ApplyEnvSteps A Ψ Q₀ Q hf B σ f args obs →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u := by
  intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
  obtain ⟨obs', rfl, h'⟩ := ApplyAuxI.toS (Q := Q) (hf := hf) h
  exact ApplyAuxI.nestRunS₁_of (Bi := ApplyNoInner) hQ₀ hM (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ hr hh hP => hP.2 _ rfl hr hh) h' σ hσ hout
    (ApplyDomI.toS _ _ _ _ hdom) (ApplyEnvSteps.toS h' σ hσ henv) hd hl ht hidle hw

end LeanObjectModel
