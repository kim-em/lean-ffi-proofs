/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplySRun

/-!
# An application with other threads' steps inside its phases as one caller run (milestone 5, A3d-3b)

`ApplyAuxI.nestRunS`: `ApplyAuxI.nestRun`'s conclusion for the stepped
phases `ApplyPhaseS`, under `ApplyDomS` and `ApplyEnvStepsS`, with any
inner steps the policy admits: between the scalar arm's drops, inside
the release of a saturated call's closure, inside `fix_args` and inside
`OverCall` (`OverReturn` admits none by `ApplyPhaseS`).
`ApplyAuxI.nestRunS₁`, A3d-3b-1's statement under a policy admitting no
step inside `fix_args` or `OverCall`, is its instance.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- The call holds the closure a phase reads, at `u`. -/
def ApplyPhaseOp.Holds : ApplyPhaseOp → RunState → Prop
  | .under f _ _, u | .exact f, u | .over f _ _, u => 1 ≤ u.mine f
  | _, _ => True

/-- `ApplyAuxI.nestRunS` for a transcript of any phase relation `Ph`
that is `ApplyPhaseS` at every state the application's run reaches
(`hPh`), the call holding the closure the phase reads: the phases are
read only there. -/
theorem ApplyAuxI.nestRunS_of {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {B : ApplyBoundaryPolicy} {Bi : ApplyStepPolicy} {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {Ph : ApplyPhaseRel ApplyPhaseLog}
    (hPh : ∀ op (u : RunState) log out, ApplyReady A Q hf u → op.Holds u →
      Ph op (u.g.V, u.g.rd) log out → ApplyPhaseS A E op (u.g.V, u.g.rd) log out)
    {fuel : Nat} {f : Nat} {args : List Nat} {s₀ : ApplySnap} {obs : ApplyObsI ApplyPhaseLog}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ApplyAuxI S Ph fuel f args s₀ obs out) :
    ∀ (σ : RunState) {r : Nat} {V' : AllocView} {rd' : ByteReader},
      (σ.g.V, σ.g.rd) = s₀ → out = .ok (r, V', rd') →
      ApplyDomS A Ψ Q₀ Q hf S E B Bi P fuel σ f args →
      ApplyEnvStepsS A Ψ Q₀ Q hf B Bi σ f args obs →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u := by
  induction h with
  | @scalar fuel f args s₀ b after hfs hph =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, -, hh₁, he₁⟩ := hg₁.facts hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁ fun q => by rw [hm₁]; exact hw q
    simp only [hfs, ↓reduceIte] at hdom'
    rw [← hσ, ← he₁] at hph
    have hready : ApplyReady A Q hf s := ⟨hd₁, hl₁, ht₁, hi₁⟩
    have hws : ∀ q, argRefs (f :: args) q ≤ s.mine q := fun q => by rw [hm₁]; exact hw q
    replace hph := hPh _ s _ _ hready (by
      first
        | trivial
        | (show 1 ≤ s.mine f; have := hws f; rw [argRefs_cons_obj hfs] at this
           simp only [single_self] at this; omega)) hph
    obtain ⟨c, c', w, hrun, hwv, ⟨hd₂, hl₂, ht₂, hi₂'⟩, hmw, hKw, hK'w, hhw⟩ :=
      ApplyPhaseS.scalarRun (Ψ := Ψ) (B := fun q => σ.mine q - argRefs (f :: args) q) hQ₀ hM
        hready hph (hK hready hws) hdom'
        (fun q => by rw [hm₁, ← argRefs_cons_scalar hfs]; exact hw q)
        (fun q => by rw [hm₁, argRefs_cons_scalar hfs]; exact Nat.le_refl _)
    obtain ⟨hB₂, w', hg₂, -⟩ := hKw
    obtain ⟨⟨c₂, p₂, hr₂⟩, -, -, -, hi₂, hm₂, -, hh₂, he₂⟩ := hg₂.facts hd₂ hl₂ ht₂ hi₂'
    have hP := hK'w after w' hB₂ hg₂
    cases hout
    refine ⟨_, _, w', ((hr₁.envAbove).append hrun).append hr₂.envAbove,
      ?_, ?_, fun q => ?_, by rw [hh₂, hhw, hh₁], hi₂, hP⟩
    · have := congrArg Prod.fst he₂; simp only at this; rw [this, hwv]
    · have := congrArg Prod.snd he₂; simp only at this; rw [this, hwv]
    · rw [hm₂, argRefs_cons_scalar hfs, hmw q, hm₁]
      simp only [resultRefs, hfs, not_true_eq_false, and_false, ↓reduceIte, Nat.add_zero]
  | @under fuel f r₀ args s₀ b after hdr d hfs ho hcase hph =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hadm, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, -, hh₁, he₁⟩ := hg₁.facts hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁ fun q => by rw [hm₁]; exact hw q
    simp only [hfs, ↓reduceIte] at hdom'
    rw [← hσ, ← he₁] at ho hph
    have hD := hdom' hdr d.fn d.ar d.fixed ho
    rw [hcase] at hD
    obtain ⟨hPk, hD⟩ := hD
    have hready : ApplyReady A Q hf s := ⟨hd₁, hl₁, ht₁, hi₁⟩
    have hws : ∀ q, argRefs (f :: args) q ≤ s.mine q := fun q => by rw [hm₁]; exact hw q
    replace hph := hPh _ s _ _ hready (by
      first
        | trivial
        | (show 1 ≤ s.mine f; have := hws f; rw [argRefs_cons_obj hfs] at this
           simp only [single_self] at this; omega)) hph
    have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
      rw [← argRefs_cons_obj hfs, hm₁]; exact hw q
    have hPr : Packable r₀ := hPk r₀ b.log b.stop hready hph hadm fun ps hps =>
      (hK hready hws ps hps).mono fun _ _ => trivial
    obtain ⟨c, c', w, hrun, hwv, ⟨hd₂, hl₂, ht₂, hi₂'⟩, hmw, hKw, hK'w, hhw, hrs⟩ :=
      ApplyPhaseS.underRun (Ψ := Ψ) (B := fun q => σ.mine q - argRefs (f :: args) q) hQ₀ hM
        hready ho hph (hK hready hws) (hD r₀ hPr) hargs
        (fun q => by rw [hm₁, argRefs_cons_obj hfs]; omega) hPr
    obtain ⟨hB₂, w', hg₂, -⟩ := hKw
    obtain ⟨⟨c₂, p₂, hr₂⟩, -, -, -, hi₂, hm₂, -, hh₂, he₂⟩ := hg₂.facts hd₂ hl₂ ht₂ hi₂'
    have hP := hK'w after w' hB₂ hg₂
    cases hout
    refine ⟨_, _, w', ((hr₁.envAbove).append hrun).append hr₂.envAbove,
      ?_, ?_, fun q => ?_, by rw [hh₂, hhw, hh₁], hi₂, hP⟩
    · have := congrArg Prod.fst he₂; simp only at this; rw [this, hwv]
    · have := congrArg Prod.snd he₂; simp only at this; rw [this, hwv]
    · have := hargs q
      rw [hm₂, argRefs_cons_obj hfs, hmw q, ← hm₁]
      simp only [resultRefs, hrs, not_false_eq_true, and_true]
      by_cases e : q = r₀
      · subst e; simp only [single_self, ↓reduceIte]; omega
      · simp only [e, ↓reduceIte, single_ne e]; omega
  | @exact fuel f r₀ args s₀ v b enter after io hdr d hfs ho hcase hph hcode =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, -, hh₁, he₁⟩ := hg₁.facts hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁ fun q => by rw [hm₁]; exact hw q
    simp only [hfs, ↓reduceIte] at hdom'
    rw [← hσ, ← he₁] at ho hph
    have hD := hdom' hdr d.fn d.ar d.fixed ho
    rw [hcase] at hD
    have hready : ApplyReady A Q hf s := ⟨hd₁, hl₁, ht₁, hi₁⟩
    have hws : ∀ q, argRefs (f :: args) q ≤ s.mine q := fun q => by rw [hm₁]; exact hw q
    replace hph := hPh _ s _ _ hready (by
      first
        | trivial
        | (show 1 ≤ s.mine f; have := hws f; rw [argRefs_cons_obj hfs] at this
           simp only [single_self] at this; omega)) hph
    have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
      rw [← argRefs_cons_obj hfs, hm₁]; exact hw q
    have hp' : ApplyPhaseProg (.exact f) (s.g.V, s.g.rd) =
        some (ApplyReleaseProg f (hdr, .closure d.fn d.ar d.fixed)) := by
      simp only [ApplyPhaseProg]; rw [show s.g.V.heap f = _ from ho]
    obtain ⟨ps, hp, hsteps, -, -⟩ := hph.steps
    rw [hp', Option.some.injEq] at hp
    subst hp
    have hf1 : 1 ≤ s.mine f := by have := hargs f; simp only [single_self] at this; omega
    obtain ⟨c₀, c₀', s₁, hrr, hwv, ⟨hd₂, hl₂, ht₂, hidle₁⟩, hmine₁, hKw, hK'w, hhf₁⟩ :=
      ApplyPhaseS.releaseRun (Ψ := Ψ) (op := .exact f)
        (B := fun q => σ.mine q - argRefs (f :: args) q) hQ₀ hM hready ho hsteps
        (hK hready hws _ hp') (hD _ hp') hf1 (fun q => by rw [hm₁, argRefs_cons_obj hfs]; omega)
    obtain ⟨hB₂, e, hg₂, hKc⟩ := hKw
    obtain ⟨⟨c₂, p₂, hr₂⟩, hd₃, hl₃, ht₃, hi₃, hm₃, -, hh₃, he₃⟩ := hg₂.facts hd₂ hl₂ ht₂ hidle₁
    replace hKc := hKc ⟨hd₃, hl₃, ht₃, hi₃⟩
    obtain ⟨spec, hS, hpre, hexI⟩ := hcode
    have hev : (e.g.V, e.g.rd) = enter.endAt b.stop := by rw [he₃, hwv]
    rw [← hev] at hpre hexI
    let a := argRefs (d.fixed ++ args)
    have ha : ∀ q, a q ≤ e.mine q := fun q => by
      simp only [a]; rw [hm₃, hmine₁, argRefs_append]; have := hargs q; omega
    have hc := hK'w spec hS enter e hB₂ hg₂
    obtain ⟨t, htr, hKf⟩ := hKc
    obtain ⟨-, hall⟩ := (hc.codeRunsAt hQ₀ (calleeHf_pos hM)) (hd₃.callee ha hi₃)
      ((RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl₃)) ht₃ hi₃
      rfl rfl rfl (fun _ h => h) hpre io r₀ v.1 v.2 hexI
    obtain ⟨htV, htrd, htm, -, hti, hPt⟩ := hall t htr
    obtain ⟨c₃, p₃, hcal⟩ := htr.grun
    have hnest := (GRun.nestAbove hd₃ ha hi₃ hQ₀ hM hcal).above_mono
      (B' := fun q => σ.mine q - argRefs (f :: args) q) fun q => by
        simp only [a]; rw [hm₃, hmine₁, argRefs_append, argRefs_cons_obj hfs, ← hm₁]
        have := hargs q; omega
    have hidle₄ : (e.resume a t).g.CallIdle := hti
    obtain ⟨hB₄, w, hg₄, -⟩ := hKf ⟨(hnest.of_above.callMut hd₃ hQ₀ hM).1,
      hnest.of_above.laidMut hd₃ hQ₀ hM hl₃, hnest.of_above.tokensMut hd₃ hQ₀ hM hl₃ ht₃, hidle₄⟩
    obtain ⟨⟨c₄, p₄, hr₄⟩, -, -, -, hi₄, hm₄, -, hh₄, he₄⟩ :=
      hg₄.facts ((hnest.of_above.callMut hd₃ hQ₀ hM).1) (hnest.of_above.laidMut hd₃ hQ₀ hM hl₃)
        (hnest.of_above.tokensMut hd₃ hQ₀ hM hl₃ ht₃) hidle₄
    have hP := hPt after w hB₄ hg₄
    have hv : ((e.resume a t).g.V, (e.resume a t).g.rd) = v := by
      show (t.g.V, t.g.rd) = v; rw [htV, htrd]
    rw [hv] at he₄
    cases hout
    refine ⟨_, _, w, ((((hr₁.envAbove).append hrr).append hr₂.envAbove).append hnest).append
        hr₄.envAbove, ?_, ?_, fun q => ?_, ?_, hi₄, hP⟩
    · have := congrArg Prod.fst he₄; simp only at this; rw [this]
    · have := congrArg Prod.snd he₄; simp only at this; rw [this]
    · rw [hm₄]; simp only [RunState.resume, htm]
      rw [hm₃, hmine₁, argRefs_append, argRefs_cons_obj hfs, ← hm₁]
      have := hargs q; omega
    · rw [hh₄]; simp only [RunState.resume]; rw [hh₃, hhf₁, hh₁]
  | underAbort => intro σ r V' rd' _ hout; cases hout
  | exactAbort => intro σ r V' rd' _ hout; cases hout
  | overAbort => intro σ r V' rd' _ hout; cases hout
  | @over fuel f g args s₀ v b c enter io d m rest out hfs ho hcase hph hcode hcl _ ih =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, -, hh₁, he₁⟩ := hg₁.facts hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁ fun q => by rw [hm₁]; exact hw q
    simp only [hfs, ↓reduceIte] at hdom'
    rw [← hσ, ← he₁] at ho hph
    have hD := hdom' m.hdr d.fn d.ar d.fixed ho
    rw [hcase] at hD
    obtain ⟨hQf', hnext⟩ := hD
    have hnext' := hnext m rfl rfl
    have hready : ApplyReady A Q hf s := ⟨hd₁, hl₁, ht₁, hi₁⟩
    have hws : ∀ q, argRefs (f :: args) q ≤ s.mine q := fun q => by rw [hm₁]; exact hw q
    replace hph := hPh _ s _ _ hready (by
      first
        | trivial
        | (show 1 ≤ s.mine f; have := hws f; rw [argRefs_cons_obj hfs] at this
           simp only [single_self] at this; omega)) hph
    have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
      rw [← argRefs_cons_obj hfs, hm₁]; exact hw q
    have hf1 : 1 ≤ s.mine f := by have := hargs f; simp only [single_self] at this; omega
    let Bσ : Nat → Nat := fun q => σ.mine q - argRefs (f :: args) q
    -- `OverCall`'s own steps, to the code's exact entry `s₁`
    obtain ⟨c₀', c₀'', s₁, hrun, hwv, hbytes, ⟨hd₂, hl₂, ht₂, hidle₁⟩, hmine₁, hmtk₁, hsh₁, hKw, hK'w,
        hhf₁⟩ :=
      ApplyPhaseS.overRun (Ψ := Ψ) (B := Bσ) hQ₀ hM hready ho hph (hK hready hws) hnext' hf1
        (fun q => by simp only [Bσ]; rw [hm₁, argRefs_cons_obj hfs]; omega)
    have hrr := hrun.of_above
    have hV₁ : s₁.g.V = b.stop.1 := by rw [← hwv]
    have hrd₁ : s₁.g.rd = b.stop.2 := by rw [← hwv]
    -- the other threads' steps before the code's entry
    obtain ⟨hB₂, e, hg₂, hKc⟩ := hKw
    obtain ⟨⟨c₂, p₂, hr₂⟩, hd₃, hl₃, ht₃, hi₃, hm₃, hmt₃, hh₃, he₃⟩ := hg₂.facts hd₂ hl₂ ht₂ hidle₁
    replace hKc := hKc ⟨hd₃, hl₃, ht₃, hi₃⟩
    obtain ⟨spec, hS, hpre, hexI⟩ := hcode
    have hev : (e.g.V, e.g.rd) = enter.endAt b.stop := by rw [he₃, hwv]
    rw [← hev] at hpre hexI
    let a := argRefs (d.fixed ++ args.take (d.ar - d.fixed.length))
    let c₀ : Nat → Nat := fun q => if m.rf = true ∨ m.hdr.rc = 1 then single f q else 0
    have hc₀le : ∀ q, c₀ q ≤ single f q := fun q => by simp only [c₀]; split <;> omega
    have htk := fun q => argRefs_take_drop args (d.ar - d.fixed.length) q
    have hmine₁' : ∀ q, s₁.mine q = s.mine q + argRefs d.fixed q - c₀ q := hmine₁
    have ha : ∀ q, a q ≤ e.mine q := fun q => by
      simp only [a]; rw [hm₃, hmine₁', argRefs_append]
      have := hargs q; have := htk q; have := hc₀le q; omega
    -- the code's lifted run, nested
    have hc := hK'w (by rw [hrd₁, hbytes, ← hwv]) spec hS enter e hB₂ hg₂
    obtain ⟨t, htr, hKw⟩ := hKc
    have hdc := hd₃.callee ha hi₃
    obtain ⟨-, hall⟩ := (hc.codeRunsAt hQ₀ (calleeHf_pos hM)) hdc
      ((RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl₃)) ht₃ hi₃
      rfl rfl rfl (fun _ h => h) hpre io g v.1 v.2 hexI
    obtain ⟨htV, htrd, htm, -, hti, hPt⟩ := hall t htr
    obtain ⟨c₃, p₃, hcal⟩ := htr.grun
    have hnestA := GRun.nestAbove hd₃ ha hi₃ hQ₀ hM hcal
    have hnest := hnestA.of_above
    have hd₅ := (hnest.callMut hd₃ hQ₀ hM).1
    have hl₅ := hnest.laidMut hd₃ hQ₀ hM hl₃
    have ht₅ := hnest.tokensMut hd₃ hQ₀ hM hl₃ ht₃
    obtain ⟨hB₄, x, hg₄, hKx⟩ := hKw ⟨hd₅, hl₅, ht₅, hti⟩
    -- the other threads' steps after the code
    obtain ⟨⟨c₄, p₄, hr₄⟩, hd₄, hl₄, ht₄, hi₄, hm₄, hmt₄, hh₄, he₄⟩ := hg₄.facts hd₅ hl₅ ht₅ hti
    replace hKx := hKx ⟨hd₄, hl₄, ht₄, hi₄⟩
    obtain ⟨hRD, hcont⟩ := hPt c.before x hB₄ hg₄
    have hxv : (x.g.V, x.g.rd) = c.before.endAt v := by
      rw [he₄]; simp only [RunState.resume]; rw [htV, htrd]
    have hret := (hPh (.cleanup f m) x _ _ ⟨hd₄, hl₄, ht₄, hi₄⟩ trivial (hxv ▸ hcl)).cleanup_overReturn
    -- `OverReturn`'s domain at `x`, where it runs
    have hmfx : m.rf = false → m.hdr.rc ≠ 1 → 1 ≤ x.mine f := fun h0 h1 => by
      have e0 : c₀ f = 0 := by simp only [c₀]; simp [h0, h1]
      have h1f := hargs f; have h2f := argRefs_take_le args (d.ar - d.fixed.length) f
      rw [hm₄]; simp only [RunState.resume, htm]; rw [hm₃, hmine₁', e0]
      rw [argRefs_append]; simp only [single_self] at h1f ⊢; omega
    have hafter : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) _ _ s₁ x :=
      (hr₂.envMixed.append hnest).append hr₄.envMixed
    have hfull : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) _ _ s x := hrr.append hafter
    have hR := (hfull.callMut hd₁ hQ₀ hM).2.2.2.2.1
    have hR₁ := (hafter.callMut hd₂ hQ₀ hM).2.2.2.2.1
    have hdomx : m.rf = false → m.hdr.rc ≠ 1 →
        (∀ c', DropExhausts x.g.V.heap f c' → ∀ oc, x.g.V.heap c' = some oc →
          AllocBacked x.g.V c' oc ∧ (c' ≠ f → Packable c') ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs) ∧
        ∀ y oy, Q₀ y → x.g.V.heap y = some oy → 0 < oy.1.rc → ¬ DropTouches x.g.V.heap f y := by
      intro h0 h1
      obtain ⟨hfr, hch⟩ := hRD h0 h1
      obtain ⟨⟨h₁, ho₁⟩, hcap⟩ := hsh₁ h0 h1
      have hm1 : 1 ≤ s₁.mine f := by
        have e0 : c₀ f = 0 := by simp only [c₀]; simp [h0, h1]
        rw [hmine₁', e0]; have := hargs f; simp only [single_self] at this; omega
      obtain ⟨h₂, ho₂⟩ := hr₂.envClosureKept hd₂ hm1 ho₁
      have hframe : 1 ≤ e.calleeHf hf a f := by
        have e0 : c₀ f = 0 := by simp only [c₀]; simp [h0, h1]
        have := hargs f; have := argRefs_take_le args (d.ar - d.fixed.length) f
        simp only [RunState.calleeHf, a]; rw [hm₃, hmine₁', e0, argRefs_append]
        simp only [single_self] at *; omega
      have hMc : ∀ y, Q y → ¬ Q₀ y → 0 < e.calleeHf hf a y := fun y hq hq₀ => by
        have := hM y hq hq₀; simp only [RunState.calleeHf]; omega
      obtain ⟨of, hof, eof⟩ := GRun.frameBody hcal hdc hQ₀ hMc hframe ho₂ fun _ h => h
      have hof' : (e.resume a t).g.V.heap f = some (of.1, .closure d.fn d.ar d.fixed) := by
        simp only [RunState.resume]; rw [hof]; exact congrArg some (Prod.ext rfl eof)
      have hm5 : 1 ≤ (e.resume a t).mine f := by rw [← hm₄]; exact hmfx h0 h1
      obtain ⟨h₄, ho₄⟩ := hr₄.envClosureKept hd₅ hm5 hof'
      refine ⟨fun c' hc' oc hoc' => ?_, fun y oy hq hy hpos => ?_⟩
      · obtain ⟨hb, hpk⟩ := hfr c' hc' oc hoc'
        refine ⟨hb, fun hcf => (hpk hcf).1, fun size fs => ?_⟩
        by_cases ec : c' = f
        · subst ec; rw [ho₄] at hoc'; cases hoc'; intro h; cases h
        · exact (hpk ec).2 size fs
      · rintro (ey | ⟨b', ob, hb, hob, hmm⟩)
        · subst ey
          obtain ⟨o, hoy, hpos₀⟩ := hR.pos_back hq hy hpos
          rw [ho] at hoy; cases hoy; have := hQf' h0 h1 hq; simp only at hpos₀; omega
        · by_cases eb : b' = f
          · subst eb; rw [ho₄] at hob; cases hob
            obtain ⟨o, hoy, hpos₀⟩ := hR₁.pos_back hq hy hpos
            have := hcap y hmm hq o hoy; omega
          · have := hch b' ob eb hb hob y hmm oy hq hy; omega
    obtain ⟨c₅, L₃, raw₃, resv₃, mt₃, hc₅, hraw₃, hL₃, hL₃', hrun₃⟩ :=
      OverReturn.ownRun (Ψ := Ψ) (Q := Q₀) (hf := hf) (env := fun _ _ _ _ => False) x hret hl₄ ht₄ hi₄
        (fun h0 h1 => by
          rw [hmt₄]; simp only [RunState.resume]; right; rw [hmt₃]; exact hmtk₁ h0 h1)
        (fun h0 h1 => ⟨hmfx h0 h1, hd₄.dropPreGlobal hl₄ (hmfx h0 h1) (hdomx h0 h1).1,
          fun y oy hq hy hpos => by
            have hdec : DecRef f x.g.V x.g.rd (.ok (c.stop.1, c.stop.2)) := by
              simpa [OverReturn, h0, h1] using hret
            exact DecRef.heap_eq_of_not_touches hdec ((hdomx h0 h1).2 y oy hq hy hpos)⟩)
    have hc₅' : ∀ q, c₅ q = if m.rf = false ∧ m.hdr.rc ≠ 1 then single f q else 0 := fun q => by
      rw [hc₅]; split <;> rfl
    have hOX : OverExit m.rf f m.hdr m.n x c.stop.1 c.stop.2
        ⟨⟨c.stop.1, c.stop.2, fun q => x.g.held q - c₅ q, L₃, x.g.D, x.g.dels, raw₃, resv₃, x.g.marks,
          x.g.pend⟩, fun q => x.mine q - c₅ q, mt₃, x.hfTok, x.callWin⟩ :=
      ⟨L₃, raw₃, resv₃, mt₃, hraw₃, hL₃, hL₃', by simp only [hc₅']⟩
    have hrun₃' := (hrun₃.anyM (Qm := Q)).ofOwn (env := OtherStep A Ψ Q hf)
    obtain ⟨hd₆, -⟩ := hrun₃'.callMut hd₄ hQ₀ hM
    have hl₆ := hrun₃'.laidMut hd₄ hQ₀ hM hl₄
    have ht₆ := hrun₃'.tokensMut hd₄ hQ₀ hM hl₄ ht₄
    have hsub : ∀ q, c₀ q + (if m.rf = false ∧ m.hdr.rc ≠ 1 then single f q else 0) = single f q :=
      fun q => by cases hrf : m.rf <;> by_cases h1 : m.hdr.rc = 1 <;> simp [c₀, hrf, h1]
    -- what the call holds after `OverReturn`
    have hmx : ∀ q, x.mine q = resultRefs g q + (s.mine q + argRefs d.fixed q - c₀ q - a q) :=
      fun q => by rw [hm₄]; simp only [RunState.resume, htm]; rw [hm₃, hmine₁']
    have hm₆ : ∀ q, (x.mine q - c₅ q) + single f q + argRefs (args.take (d.ar - d.fixed.length)) q =
        σ.mine q + resultRefs g q := fun q => by
      have := hargs q; have := htk q; have := hsub q; have := hc₀le q
      rw [hmx q, hc₅', ← hm₁]; simp only [a]; rw [argRefs_append]; omega
    obtain ⟨c₆, p₆, u, hrun₆, huV, hurd, hum, huhf, hui, hPu⟩ := ih _ rfl hout
      (hcont c.stop.1 c.stop.2 hret _ hOX) (hKx _ hOX) hd₆ hl₆ ht₆ (by
        have := hi₄; intro r hr; exact this r hr)
      fun q => by
        simp only; rw [argRefs_cons_result]; have := hm₆ q; have := htk q; have := hargs q
        rw [← hm₁] at *; omega
    have hA : GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
        ∀ q, Bσ q ≤ u₁.mine q) (OtherStep A Ψ Q hf) _ _ σ u :=
      (((((hr₁.envAbove.append hrun).append hr₂.envAbove).append
        (hnestA.above_mono (B' := Bσ) fun q => by
          simp only [Bσ, a]; rw [hm₃, hmine₁', argRefs_append, argRefs_cons_obj hfs, ← hm₁]
          have := hargs q; have := htk q; have := hc₀le q; have := argRefs_take_le args (d.ar - d.fixed.length) q
          omega)).append hr₄.envAbove).append
        (hrun₃'.aboveM (B := Bσ) fun q => by
          simp only [Bσ]; rw [hmx q, hc₅', argRefs_cons_obj hfs, ← hm₁]; simp only [a]
          rw [argRefs_append]
          have := hargs q; have := htk q; have := hsub q; have := hc₀le q
          rw [← hm₁] at *; omega)).append
        (hrun₆.above_mono fun q => by
          simp only [Bσ]; rw [argRefs_cons_obj hfs, argRefs_cons_result]
          have := hm₆ q; have := htk q; omega)
    refine ⟨_, _, u, hA, huV, hurd, fun q => ?_, ?_, hui, hPu⟩
    · have hu := hum q; have := hm₆ q; have := htk q
      rw [argRefs_cons_result] at hu
      rw [argRefs_cons_obj hfs]; simp only at hu this ⊢; omega
    · rw [huhf]; simp only; rw [hh₄]; simp only [RunState.resume]; rw [hh₃, hhf₁, hh₁]

/-- **`lean_apply_n(f, args)` with other threads' steps inside its
phases, as one caller run**, wherever the inner policy `Bi` admits them,
inside `fix_args` and `OverCall` included: `ApplyAuxI.nestRun` for
`ApplyPhaseS`'s transcripts, from the same state and to the same
conclusion, its domain `ApplyDomS` and its transcript realized by
`ApplyEnvStepsS`. -/
theorem ApplyAuxI.nestRunS {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {B : ApplyBoundaryPolicy} {Bi : ApplyStepPolicy} {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {fuel : Nat} {f : Nat} {args : List Nat} {s₀ : ApplySnap} {obs : ApplyObsI ApplyPhaseLog}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ApplyAuxI S (ApplyPhaseS A E) fuel f args s₀ obs out) :
    ∀ (σ : RunState) {r : Nat} {V' : AllocView} {rd' : ByteReader},
      (σ.g.V, σ.g.rd) = s₀ → out = .ok (r, V', rd') →
      ApplyDomS A Ψ Q₀ Q hf S E B Bi P fuel σ f args →
      ApplyEnvStepsS A Ψ Q₀ Q hf B Bi σ f args obs →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u :=
  ApplyAuxI.nestRunS_of hQ₀ hM (fun _ _ _ _ _ _ h => h) h

/-- `ApplyAuxI.nestRunS_of` under an inner policy admitting no step
inside `fix_args` or `OverCall` (`_hnogU`, `_hnogO`), A3d-3b-1's
statement. -/
theorem ApplyAuxI.nestRunS₁_of {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {B : ApplyBoundaryPolicy} {Bi : ApplyStepPolicy} {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (_hnogU : ∀ f args r k g, Bi (.under f args r) k g → g = [])
    (_hnogO : ∀ f d m k g, Bi (.over f d m) k g → g = [])
    {Ph : ApplyPhaseRel ApplyPhaseLog}
    (hPh : ∀ op (u : RunState) log out, ApplyReady A Q hf u → op.Holds u →
      Ph op (u.g.V, u.g.rd) log out → ApplyPhaseS A E op (u.g.V, u.g.rd) log out)
    {fuel : Nat} {f : Nat} {args : List Nat} {s₀ : ApplySnap} {obs : ApplyObsI ApplyPhaseLog}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ApplyAuxI S Ph fuel f args s₀ obs out) :
    ∀ (σ : RunState) {r : Nat} {V' : AllocView} {rd' : ByteReader},
      (σ.g.V, σ.g.rd) = s₀ → out = .ok (r, V', rd') →
      ApplyDomS A Ψ Q₀ Q hf S E B Bi P fuel σ f args →
      ApplyEnvStepsS A Ψ Q₀ Q hf B Bi σ f args obs →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u :=
  ApplyAuxI.nestRunS_of hQ₀ hM hPh h

/-- **`lean_apply_n(f, args)` with other threads' steps inside its
phases, as one caller run**, when none falls inside `fix_args` or
`OverCall` (`_hnogU`, `_hnogO`): `ApplyAuxI.nestRunS` at such a policy,
A3d-3b-1's statement. -/
theorem ApplyAuxI.nestRunS₁ {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {B : ApplyBoundaryPolicy} {Bi : ApplyStepPolicy} {P : Nat → RunState → Prop}
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (_hnogU : ∀ f args r k g, Bi (.under f args r) k g → g = [])
    (_hnogO : ∀ f d m k g, Bi (.over f d m) k g → g = [])
    {fuel : Nat} {f : Nat} {args : List Nat} {s₀ : ApplySnap} {obs : ApplyObsI ApplyPhaseLog}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ApplyAuxI S (ApplyPhaseS A E) fuel f args s₀ obs out) :
    ∀ (σ : RunState) {r : Nat} {V' : AllocView} {rd' : ByteReader},
      (σ.g.V, σ.g.rd) = s₀ → out = .ok (r, V', rd') →
      ApplyDomS A Ψ Q₀ Q hf S E B Bi P fuel σ f args →
      ApplyEnvStepsS A Ψ Q₀ Q hf B Bi σ f args obs →
      Discipline Q hf σ → σ.Laid A hf → σ.g.TokensOK → σ.g.CallIdle →
      (∀ q, argRefs (f :: args) q ≤ σ.mine q) →
      ∃ (c p : Nat → Nat) (u : RunState),
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) c p σ u ∧
        u.g.V = V' ∧ u.g.rd = rd' ∧
        (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) ∧ u.hfTok = σ.hfTok ∧
        u.g.CallIdle ∧ P r u :=
  ApplyAuxI.nestRunS hQ₀ hM h

end LeanObjectModel
