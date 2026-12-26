/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyI

/-!
# The interleaved application as one caller run (milestone 5, A3d-3a)

`ApplyAuxI.nestRun`: a successful application among other threads
(`ApplyAuxI` with the batch phases, `ApplyPhaseB`), realized
(`ApplyEnvSteps`), under its domain (`ApplyDomI`), is a run of the
caller's among other threads' steps, with `ApplyAux.nestRun`'s
conclusion: each boundary's other threads' steps a run of theirs in the
caller's frame (`ApplyGapTrace.facts`), each phase the caller's own
steps from the state they leave, and each code's lifted run nested
(`GRun.nestAbove`), the next phase from the state it resumes at.
Of `OverReturn`'s domain at the state it runs in, after the other
threads' steps following the code, the resumed drop's `ResumeDropOK` is
`ApplyDomI`'s premise there (for a shared closure through
`apply_oversat`); the rest is derived, as `OverCall.composeRun` does at
the code's end: the closure `f` the caller kept is still the closure
it was (`OtherStep.closureKept`: no other thread's step changes the
body of a closure the call holds), and a count at most 0 of a
single-threaded protected object stays so (`Rely.pos_back`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The other threads' steps at a boundary -/

/-- **A boundary's realization keeps the call's frame**: it is a run of
the other threads' steps alone, to a state of the discipline, laid out,
with well-formed tokens, the call idle, its references and tokens and
its frame's tokens unchanged, at the view and bytes the gap ends at. -/
theorem ApplyGapTrace.facts {Q : Nat → Prop} {hf : Nat → Nat} {s u : RunState} {es : ApplyGap}
    (h : ApplyGapTrace A Ψ Q hf s es u) (hd : Discipline Q hf s) (hl : s.Laid A hf)
    (ht : s.g.TokensOK) (hi : s.g.CallIdle) :
    (∃ c p, GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p s u) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧ u.mine = s.mine ∧
      u.mineTok = s.mineTok ∧ u.hfTok = s.hfTok ∧ (u.g.V, u.g.rd) = es.endAt (s.g.V, s.g.rd) := by
  induction h with
  | nil s => exact ⟨⟨_, _, .done s⟩, hd, hl, ht, hi, rfl, rfl, rfl, rfl⟩
  | @cons s t u v es c p hs hV hrd _ ih =>
    have hs : OtherStep A Ψ Q hf c p s t := hs
    have hi' : t.g.CallIdle := GState.callIdle_of_filter (by
      rw [hs.callMarks]
      exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hi r hr])
    obtain ⟨⟨c', p', hr⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ih (hs.discipline hd).2.1 (hs.laid hd hl) (hs.1.tokens hl ht) hi'
    refine ⟨⟨_, _, .env hs hr⟩, h1, h2, h3, h4, h5.trans hs.mine_eq, h6.trans hs.mineTok_eq,
      h7.trans hs.hfTok_eq, ?_⟩
    rw [h8]; simp only [ApplyGap.endAt]; rw [hV, hrd]

/-- **A boundary's realization keeps the call's tokens**: each token of
the call's or its caller's keeps its records, as a token and as a
pending block, and its block's bytes (`OtherStep.tokens`). So an
exclusive closure `apply_oversat` retired, a reserved block the call
holds as a token, is still pending with the bytes it was retired with
after every admitted boundary, where `OverReturn` frees it
(`FreeRetired`). -/
theorem ApplyGapTrace.tokKept {Q : Nat → Prop} {hf : Nat → Nat} {s u : RunState} {es : ApplyGap}
    (h : ApplyGapTrace A Ψ Q hf s es u) {b : Nat × Nat} (hb : s.mineTok b ∨ s.hfTok b) :
    (u.g.raw ++ u.g.resv).count b = (s.g.raw ++ s.g.resv).count b ∧
      u.g.V.pending.count b = s.g.V.pending.count b ∧
      ∀ x, b.1 ≤ x → x < b.1 + b.2 → u.g.rd x = s.g.rd x := by
  induction h with
  | nil s => exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | @cons s t u v es c p hs _ _ _ ih =>
    have hs : OtherStep A Ψ Q hf c p s t := hs
    obtain ⟨h1, h2, h3⟩ := hs.tokens b hb
    obtain ⟨i1, i2, i3⟩ := ih (by rw [hs.mineTok_eq, hs.hfTok_eq]; exact hb)
    exact ⟨i1.trans h1, i2.trans h2, fun x hx hx' => (i3 x hx hx').trans (h3 x hx hx')⟩

/-- A run of the other threads' steps alone is one whose own steps keep
any floor (it has none). -/
theorem GRun.envAbove {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {B c p : Nat → Nat} {s u : RunState} (h : GRun (fun _ _ _ _ => False) env c p s u) :
    GRun (fun c p s s' => own c p s s' ∧ ∀ q, B q ≤ s'.mine q) env c p s u :=
  h.mono (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)

/-! ## A closure the call holds keeps its body -/

/-- **Another thread's step keeps the body of a closure the call
holds**: the call's reference keeps it allocated (the discipline's
`held_live`); a single-threaded one no other thread changes
(`OtherStep.held_kept`), and no step of theirs writes a closure's body
(a primitive, a marking, a deletion and a cleanup change counts alone;
an assumed step changes only an object of count 1, a single-threaded
one; a slot write, a slot operation and an update need a thunk, a ref,
a constructor or an array; an allocation frees only a count of 1; an
operation in flight's step stores into an array or a ref). -/
theorem OtherStep.closureKept {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {x : Nat} (hx : 1 ≤ s.mine x)
    {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : s.g.V.heap x = some (hdr, .closure fn ar fixed)) :
    ∃ hdr', s'.g.V.heap x = some (hdr', .closure fn ar fixed) := by
  obtain ⟨-, hd', hinv'⟩ := h.discipline hd
  obtain ⟨-, o', ho'⟩ := hinv'.1.held_live (a := x) (by
    have := hd'.held_ge x; rw [h.mine_eq] at this; omega)
  suffices e : o'.2 = .closure fn ar fixed from ⟨o'.1, by rw [ho', ← e]⟩
  by_cases hu : isUnshared hdr.rc = true
  · have e := (h.held_kept ho hu (by omega)).1
    rw [e] at ho'; cases ho'; rfl
  have hsame : s'.g.V.heap x = s.g.V.heap x → o'.2 = .closure fn ar fixed := fun e => by
    rw [e, ho] at ho'; cases ho'; rfl
  have hstep := h.step
  cases hstep with
  | prim hp =>
    obtain ⟨fresh, hmv⟩ := hp.1.rcMove
    rw [(hmv.2.2 x _ o' ho ho').1]
  | stale hp =>
    obtain ⟨fresh, hmv⟩ := hp.rcMove
    rw [(hmv.2.2 x _ o' ho ho').1]
  | mark hm => exact EnvMark.body hm ho ho'
  | assumed _ hx0 =>
    refine hsame (Classical.byContradiction fun hne => ?_)
    rcases hx0 x hne with h0 | ⟨⟨o₁, ho₁, hrc⟩, -⟩
    · rw [ho] at h0; cases h0
    · rw [ho] at ho₁; cases ho₁
      simp [isUnshared] at hu; simp only at hrc; omega
  | @write _ _ _ _ y o b hy hsw _ _ _ hV =>
    by_cases e : x = y
    · subst e; rw [ho] at hy; cases hy; cases hsw
    · refine hsame ?_
      rw [hV]; simp only [LeanHeap.set, e, ite_false]
  | del hD => exact DelStep.body hD ho ho'
  | alloc ha =>
    rcases ha.heap x with e | ⟨h0, -⟩ | ⟨o₀, -, h0, -⟩
    · exact hsame e
    · rw [ho] at h0; cases h0
    · rw [ho'] at h0; cases h0
  | @slot _ _ _ _ y o o₁ hy _ _ _ _ hg hV =>
    by_cases e : x = y
    · subst e; rw [ho] at hy; cases hy; simp [Obj.SlotGuard] at hg
    · refine hsame ?_
      rw [hV]; simp only [LeanHeap.set, e, ite_false]
  | walk hw => exact MarkSplit.body_eq hw ho ho'
  | @update _ _ _ _ y o o₁ hup =>
    by_cases e : x = y
    · subst e; have hy := hup.obj; rw [ho] at hy; cases hy
      have hg := hup.guard; simp [Obj.UpdateGuard] at hg
    · exact hsame (hup.heap_ne e)
  | cleanup hc => exact MarkCleanup.body hc ho ho'
  | pending hp =>
    rcases hp.rcMove_or with hmv | ⟨w, hd0, cap, xs, -, hdst, -, hne⟩ |
      ⟨y, hd0, size, v, v', hy, -, -, hne, -⟩ | ⟨t, y, oy, -, hy, -, -, hy', hne, -⟩
    · rw [(hmv.2.2 x _ o' ho ho').1]
    · have e : x ≠ w.dst := fun e => by rw [e, hdst] at ho; cases ho
      exact hsame (hne x e)
    · have e : x ≠ y := fun e => by rw [e, hy] at ho; cases ho
      exact hsame (hne x e)
    · by_cases e : x = y
      · subst e; rw [ho] at hy; cases hy; rw [hy'] at ho'; cases ho'; rfl
      · exact hsame (hne x e)

/-- **Other threads' steps alone keep the body of a closure the call
holds** (`OtherStep.closureKept`). -/
theorem GRun.envClosureKept {Q : Nat → Prop} {hf c p : Nat → Nat} {s u : RunState}
    (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p s u) (hd : Discipline Q hf s)
    {x : Nat} (hx : 1 ≤ s.mine x) {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : s.g.V.heap x = some (hdr, .closure fn ar fixed)) :
    ∃ hdr', u.g.V.heap x = some (hdr', .closure fn ar fixed) := by
  induction h generalizing hdr with
  | done => exact ⟨hdr, ho⟩
  | own hs => exact hs.elim
  | env hs _ ih =>
    obtain ⟨h₁, ho₁⟩ := hs.closureKept hd hx ho
    exact ih (hs.discipline hd).2.1 (by rw [hs.mine_eq]; exact hx) ho₁

/-- Other threads' steps alone are a run of the call's (with no own
step), at any check. -/
theorem GRun.envMixed {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s u : RunState}
    (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p s u) :
    GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s u :=
  h.mono (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)

/-! ## The nesting theorem -/

/-- **`lean_apply_n(f, args)` among other threads as one caller run.** A
successful application among other threads (`ApplyAuxI`, its phases
uninterrupted batches, `ApplyPhaseB`, any number of rounds), from a
laid-out state of the discipline with well-formed tokens in which the
call holds `f` and the arguments, its transcript realized
(`ApplyEnvSteps`: each boundary's other threads' steps a run of theirs,
each code's observation a lifted run), under its domain (`ApplyDomI`),
is a run of the caller's (its codes' runs nested) to a state at the
application's view and bytes, holding what it held less `f` and the
arguments and plus the result, the call's own marking idle, at which
`ApplyDomI`'s continuation `P` holds: `ApplyAux.nestRun`'s conclusion. -/
theorem ApplyAuxI.nestRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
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
  induction h with
  | @scalar fuel f args s₀ b after hfs hph =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, -, hh₁, he₁⟩ := (ApplyGapTrace.facts hg₁) hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁
    simp only [hfs, ↓reduceIte] at hdom'
    obtain ⟨hdd, hPd⟩ := hdom'
    obtain ⟨t, et, hdec⟩ := hph
    cases et
    rw [← hσ, ← he₁] at hdec
    obtain ⟨c, u, hr, hV, hrd, hm, hmt, hh, hui, hhe, hK', hD, hdl, hra, hrv, hmk, hpd⟩ :=
      DecEach.ownRun (Ψ := Ψ) (Q := Q₀) (env := OtherStep A Ψ Q hf)
        s hdec hdd (hd₁.mono hQ₀) hl₁ hi₁ fun q => by
          rw [← argRefs_cons_scalar hfs, hm₁]; exact hw q
    have hrQ := hr.anyM (Qm := Q)
    have hc := (hrQ.callMut hd₁ hQ₀ hM).2.2.2.1
    have hmeq : ∀ q, u.mine q + argRefs (f :: args) q = s.mine q + resultRefs f q := fun q => by
      rw [argRefs_cons_scalar hfs]; simp only [resultRefs, hfs, not_true_eq_false, and_false,
        ↓reduceIte]; have := hm q; omega
    have hEnd : ApplyEnd A Q hf s f args f b.stop.1 b.stop.2
        (DecEachSkips args s.g.V s.g.rd b.stop.1 b.stop.2) u :=
      ⟨(hrQ.callMut hd₁ hQ₀ hM).1, hrQ.laidMut hd₁ hQ₀ hM hl₁, hrQ.tokensMut hd₁ hQ₀ hM hl₁ ht₁,
        hui, hV, hrd, hmeq, hh, fun q => by
          rw [argRefs_cons_scalar hfs]; simp only [resultRefs, hfs, not_true_eq_false, and_false,
            ↓reduceIte]; have := hhe q; omega,
        hK', hD, hdl, hra, hrv, hmk, hpd, hmt⟩
    obtain ⟨hB₂, w, hg₂, -⟩ := hK ⟨hd₁, hl₁, ht₁, hi₁⟩ u hEnd
    obtain ⟨⟨c₂, p₂, hr₂⟩, -, -, -, hi₂, hm₂, -, hh₂, he₂⟩ :=
      (ApplyGapTrace.facts hg₂) hEnd.1 hEnd.2.1 hEnd.2.2.1 hui
    have hP := hPd b.stop.1 b.stop.2 hdec u hEnd after w hB₂ hg₂
    cases hout
    refine ⟨_, _, w, ((hr₁.envAbove).append (hr.anyM.aboveM fun q => ?_)).append hr₂.envAbove,
      ?_, ?_, fun q => ?_, by rw [hh₂, hh, hh₁], hi₂, hP⟩
    · have := hc q; have := hm q; rw [argRefs_cons_scalar hfs, ← hm₁]; omega
    · have := congrArg Prod.fst he₂; simp only at this; rw [this, hV, hrd]
    · have := congrArg Prod.snd he₂; simp only at this; rw [this, hV, hrd]
    · rw [hm₂, ← hm₁]; exact hmeq q
  | @under fuel f r₀ args s₀ b after hdr d hfs ho hcase hph =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, -, hh₁, he₁⟩ := (ApplyGapTrace.facts hg₁) hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁
    simp only [hfs, ↓reduceIte] at hdom'
    rw [← hσ, ← he₁] at ho
    have hD := hdom' hdr d.fn d.ar d.fixed ho
    rw [hcase] at hD
    obtain ⟨hE, hrel, hPu⟩ := hD
    obtain ⟨t, et, h⟩ := hph
    cases et
    rw [← hσ, ← he₁] at h
    have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
      rw [← argRefs_cons_obj hfs, hm₁]; exact hw q
    have hfa := h
    simp only [FixArgs] at hfa
    obtain ⟨_, _, _, _, _, hfb, _⟩ := hfa
    have hrs : ¬ IsScalar r₀ := fun hs => by
      have := hfb.2.2.1.2.1; unfold IsScalar at hs; omega
    obtain ⟨_, _, _, _, _, K, mt, hKS, hmt, hrun⟩ := FixArgs.ownRun (Ψ := Ψ) (Q := Q₀)
      (env := OtherStep A Ψ Q hf) s h
        (hE r₀ b.stop.1 b.stop.2 h) (hd₁.mono hQ₀) hl₁ ht₁ hi₁ hargs fun hdr' fn' ar' fixed' ho' => by
          rw [ho] at ho'; cases ho'; exact hrel
    have hrun' : GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
        ∀ q, σ.mine q - argRefs (f :: args) q ≤ u₁.mine q) (OtherStep A Ψ Q hf) _ _ s _ :=
      hrun.anyM_above.above_mono (fun q => by rw [argRefs_cons_obj hfs, ← hm₁]; omega)
    have hrQ := hrun'.of_above
    have hmeq : ∀ q, (fun q => s.mine q + single r₀ q - single f q - argRefs args q) q +
        argRefs (f :: args) q = s.mine q + resultRefs r₀ q := by
      intro q
      have := hargs q
      rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
      by_cases e : q = r₀
      · subst e; simp only [single_self, ↓reduceIte]; omega
      · simp only [e, ↓reduceIte, single_ne e]; omega
    have hEnd : ApplyEnd A Q hf s f args r₀ b.stop.1 b.stop.2
        (ReleaseSkips s.g.V.heap (b.stop.1.heap.erase r₀) f) _ :=
      ⟨(hrQ.callMut hd₁ hQ₀ hM).1, hrQ.laidMut hd₁ hQ₀ hM hl₁, hrQ.tokensMut hd₁ hQ₀ hM hl₁ ht₁,
        hi₁, rfl, rfl, hmeq, rfl, fun q => by
          have := hargs q; have := hd₁.held_ge q
          rw [argRefs_cons_obj hfs]; simp only [resultRefs, hrs, not_false_eq_true, and_true]
          by_cases e : q = r₀
          · subst e; simp only [single_self, ↓reduceIte]; omega
          · simp only [e, ↓reduceIte, single_ne e]; omega,
        ⟨K, hKS, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
        funext fun b => propext ⟨fun h => ((hmt b).1 h).1,
          fun h => (hmt b).2 ⟨h, hd₁.tokens.2 b (.inl h)⟩⟩⟩
    obtain ⟨hB₂, w, hg₂, -⟩ := hK ⟨hd₁, hl₁, ht₁, hi₁⟩ _ hEnd
    obtain ⟨⟨c₂, p₂, hr₂⟩, -, -, -, hi₂, hm₂, -, hh₂, he₂⟩ :=
      (ApplyGapTrace.facts hg₂) hEnd.1 hEnd.2.1 hEnd.2.2.1 hi₁
    have hP := hPu r₀ b.stop.1 b.stop.2 h _ hEnd after w hB₂ hg₂
    cases hout
    refine ⟨_, _, w, ((hr₁.envAbove).append hrun').append hr₂.envAbove,
      ?_, ?_, fun q => ?_, by rw [hh₂, hh₁], hi₂, hP⟩
    · have := congrArg Prod.fst he₂; simp only at this; rw [this]
    · have := congrArg Prod.snd he₂; simp only at this; rw [this]
    · rw [hm₂, ← hm₁]; exact hmeq q
  | @exact fuel f r₀ args s₀ v b enter after io hdr d hfs ho hcase hph hcode =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, hmt₁, hh₁, he₁⟩ := (ApplyGapTrace.facts hg₁) hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁
    simp only [hfs, ↓reduceIte] at hdom'
    rw [← hσ, ← he₁] at ho
    have hD := hdom' hdr d.fn d.ar d.fixed ho
    rw [hcase] at hD
    obtain ⟨⟨hex, hsh⟩, hcodeD⟩ := hD
    obtain ⟨t₁, et, hrel⟩ := hph
    cases et
    rw [← hσ, ← he₁] at hrel
    have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
      rw [← argRefs_cons_obj hfs, hm₁]; exact hw q
    obtain ⟨s₁, hRE, hV₁, hrd₁, hmine₁, hmt₁', hhf₁, hidle₁, hd₂, hl₂, hrr, -, -, -⟩ :=
      ReleaseClosure.nestRun (Ψ := Ψ) (A := A) (args := args) s hrel ho hd₁ hQ₀ hM hl₁ hi₁ hargs hex hsh
    have ht₂ := hrr.tokensMut hd₁ hQ₀ hM hl₁ ht₁
    obtain ⟨hB₂, e, hg₂, hKc⟩ := hK ⟨hd₁, hl₁, ht₁, hi₁⟩ s₁ hRE ⟨hd₂, hl₂, ht₂, hidle₁⟩
    obtain ⟨⟨c₂, p₂, hr₂⟩, hd₃, hl₃, ht₃, hi₃, hm₃, hmt₃, hh₃, he₃⟩ := (ApplyGapTrace.facts hg₂) hd₂ hl₂ ht₂ hidle₁
    replace hKc := hKc ⟨hd₃, hl₃, ht₃, hi₃⟩
    obtain ⟨spec, hS, hpre, hexI⟩ := hcode
    have hev : (e.g.V, e.g.rd) = enter.endAt b.stop := by rw [he₃, hV₁, hrd₁]
    rw [← hev] at hpre hexI
    let a := argRefs (d.fixed ++ args)
    have hmine₁' : ∀ q, s₁.mine q = s.mine q + argRefs d.fixed q - single f q := fun q => by
      rw [hmine₁]
    have ha : ∀ q, a q ≤ e.mine q := fun q => by
      simp only [a]; rw [hm₃, hmine₁', argRefs_append]; have := hargs q; omega
    have hc := hcodeD spec hS b.stop.1 b.stop.2 hrel s₁ hRE enter e hB₂ hg₂
    obtain ⟨t, htr, hKf⟩ := hKc
    obtain ⟨-, hall⟩ := (ILiftsAt.codeRunsAt hQ₀ (calleeHf_pos hM) hc) (hd₃.callee ha hi₃)
      ((RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl₃)) ht₃ hi₃
      rfl rfl rfl (fun _ h => h) hpre io r₀ v.1 v.2 hexI
    obtain ⟨htV, htrd, htm, -, hti, hPt⟩ := hall t htr
    obtain ⟨c₃, p₃, hcal⟩ := ILiftTrace.grun htr
    have hnest := (GRun.nestAbove hd₃ ha hi₃ hQ₀ hM hcal).above_mono
      (B' := fun q => σ.mine q - argRefs (f :: args) q) fun q => by
        simp only [a]; rw [hm₃, hmine₁', argRefs_append, argRefs_cons_obj hfs, ← hm₁]
        have := hargs q; omega
    have hidle₄ : (e.resume a t).g.CallIdle := hti
    obtain ⟨hB₄, w, hg₄, -⟩ := hKf ⟨(hnest.of_above.callMut hd₃ hQ₀ hM).1,
      hnest.of_above.laidMut hd₃ hQ₀ hM hl₃, hnest.of_above.tokensMut hd₃ hQ₀ hM hl₃ ht₃, hidle₄⟩
    obtain ⟨⟨c₄, p₄, hr₄⟩, -, -, -, hi₄, hm₄, -, hh₄, he₄⟩ :=
      (ApplyGapTrace.facts hg₄) ((hnest.of_above.callMut hd₃ hQ₀ hM).1) (hnest.of_above.laidMut hd₃ hQ₀ hM hl₃)
        (hnest.of_above.tokensMut hd₃ hQ₀ hM hl₃ ht₃) hidle₄
    have hP := hPt after w hB₄ hg₄
    have hv : ((e.resume a t).g.V, (e.resume a t).g.rd) = v := by
      show (t.g.V, t.g.rd) = v; rw [htV, htrd]
    rw [hv] at he₄
    cases hout
    refine ⟨_, _, w, (((hr₁.envAbove).append ((hrr.aboveM (B := fun q => σ.mine q -
        argRefs (f :: args) q) fun q => ?_))).append hr₂.envAbove).append hnest |>.append
        hr₄.envAbove, ?_, ?_, fun q => ?_, ?_, hi₄, hP⟩
    · rw [argRefs_cons_obj hfs, ← hm₁]; have := hargs q; omega
    · have := congrArg Prod.fst he₄; simp only at this; rw [this]
    · have := congrArg Prod.snd he₄; simp only at this; rw [this]
    · rw [hm₄]; simp only [RunState.resume, htm]
      rw [hm₃, hmine₁', argRefs_append, argRefs_cons_obj hfs, ← hm₁]
      have := hargs q; omega
    · rw [hh₄]; simp only [RunState.resume]; rw [hh₃, hhf₁, hh₁]
  | underAbort => intro σ r V' rd' _ hout; cases hout
  | exactAbort => intro σ r V' rd' _ hout; cases hout
  | overAbort => intro σ r V' rd' _ hout; cases hout
  | @over fuel f g args s₀ v b c enter io d m rest out hfs ho hcase hph hcode hcl _ ih =>
    intro σ r V' rd' hσ hout hdom henv hd hl ht hidle hw
    obtain ⟨hB₁, s, hg₁, hK⟩ := henv
    obtain ⟨⟨c₁, p₁, hr₁⟩, hd₁, hl₁, ht₁, hi₁, hm₁, hmt₁, hh₁, he₁⟩ := (ApplyGapTrace.facts hg₁) hd hl ht hidle
    have hdom' := hdom b.before s hB₁ hg₁
    simp only [hfs, ↓reduceIte] at hdom'
    rw [← hσ, ← he₁] at ho
    have hD := hdom' m.hdr d.fn d.ar d.fixed ho
    rw [hcase] at hD
    obtain ⟨hQf, hex, hws, hdrop, hQf', hnext⟩ := hD
    obtain ⟨t₁, et, hoc, hbytes⟩ := hph
    cases et
    rw [← hσ, ← he₁] at hoc
    have hargs : ∀ q, argRefs args q + single f q ≤ s.mine q := fun q => by
      rw [← argRefs_cons_obj hfs, hm₁]; exact hw q
    -- `OverCall`'s own steps, to the code's exact entry `s₁`
    obtain ⟨s₁, hOE, hV₁, hrd₁, hmine₁, -, -, hmk₁, hhf₁, hmtk₁, hd₂, hl₂, ht₂, hrr, -, -, -⟩ :=
      OverCall.nestRun (A := A) (Ψ := Ψ) (k := d.ar - d.fixed.length) (args := args) s hoc ho hd₁
        hQ₀ hM hl₁ ht₁ hi₁ hargs hQf hex hws hdrop
    have hidle₁ : s₁.g.CallIdle := fun r hr => hi₁ r (by rw [← hmk₁]; exact hr)
    -- the other threads' steps before the code's entry
    obtain ⟨hB₂, e, hg₂, hKc⟩ := hK ⟨hd₁, hl₁, ht₁, hi₁⟩ s₁ hOE ⟨hd₂, hl₂, ht₂, hidle₁⟩
    obtain ⟨⟨c₂, p₂, hr₂⟩, hd₃, hl₃, ht₃, hi₃, hm₃, hmt₃, hh₃, he₃⟩ := (ApplyGapTrace.facts hg₂) hd₂ hl₂ ht₂ hidle₁
    replace hKc := hKc ⟨hd₃, hl₃, ht₃, hi₃⟩
    obtain ⟨spec, hS, hpre, hexI⟩ := hcode
    have hev : (e.g.V, e.g.rd) = enter.endAt b.stop := by rw [he₃, hV₁, hrd₁]
    rw [← hev] at hpre hexI
    let a := argRefs (d.fixed ++ args.take (d.ar - d.fixed.length))
    let c₀ : Nat → Nat := fun q => if m.rf = true ∨ m.hdr.rc = 1 then single f q else 0
    have hc₀le : ∀ q, c₀ q ≤ single f q := fun q => by simp only [c₀]; split <;> omega
    have htk := fun q => argRefs_take_drop args (d.ar - d.fixed.length) q
    have hmine₁' : ∀ q, s₁.mine q = s.mine q + argRefs d.fixed q - c₀ q := fun q => by
      rw [hmine₁]
    have ha : ∀ q, a q ≤ e.mine q := fun q => by
      simp only [a]; rw [hm₃, hmine₁', argRefs_append]
      have := hargs q; have := htk q; have := hc₀le q; omega
    -- the code's lifted run, nested
    have hc := hnext spec hS m.n b.stop.1 b.stop.2 hoc s₁ hOE enter e hB₂ hg₂
    obtain ⟨t, htr, hKw⟩ := hKc
    have hdc := hd₃.callee ha hi₃
    obtain ⟨-, hall⟩ := (ILiftsAt.codeRunsAt hQ₀ (calleeHf_pos hM) hc) hdc
      ((RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl₃)) ht₃ hi₃
      rfl rfl rfl (fun _ h => h) hpre io g v.1 v.2 hexI
    obtain ⟨htV, htrd, htm, -, hti, hPt⟩ := hall t htr
    obtain ⟨c₃, p₃, hcal⟩ := ILiftTrace.grun htr
    have hnestA := GRun.nestAbove hd₃ ha hi₃ hQ₀ hM hcal
    have hnest := hnestA.of_above
    have hd₅ := (hnest.callMut hd₃ hQ₀ hM).1
    have hl₅ := hnest.laidMut hd₃ hQ₀ hM hl₃
    have ht₅ := hnest.tokensMut hd₃ hQ₀ hM hl₃ ht₃
    obtain ⟨hB₄, x, hg₄, hKx⟩ := hKw ⟨hd₅, hl₅, ht₅, hti⟩
    -- the other threads' steps after the code
    obtain ⟨⟨c₄, p₄, hr₄⟩, hd₄, hl₄, ht₄, hi₄, hm₄, hmt₄, hh₄, he₄⟩ := (ApplyGapTrace.facts hg₄) hd₅ hl₅ ht₅ hti
    replace hKx := hKx ⟨hd₄, hl₄, ht₄, hi₄⟩
    obtain ⟨hRD, hcont⟩ := hPt c.before x hB₄ hg₄
    obtain ⟨t₃, et₃, hret⟩ := hcl
    cases et₃
    have hxv : (x.g.V, x.g.rd) = c.before.endAt v := by
      rw [he₄]; simp only [RunState.resume]; rw [htV, htrd]
    rw [← hxv, hbytes] at hret
    -- `OverReturn`'s domain at `x`, where it runs
    have hmfx : m.rf = false → m.hdr.rc ≠ 1 → 1 ≤ x.mine f := fun h0 h1 => by
      have e0 : c₀ f = 0 := by simp only [c₀]; simp [h0, h1]
      have h1f := hargs f; have h2f := argRefs_take_le args (d.ar - d.fixed.length) f
      rw [hm₄]; simp only [RunState.resume, htm]; rw [hm₃, hmine₁', e0]
      rw [argRefs_append]; simp only [single_self] at h1f ⊢; omega
    have hfull : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) _ _ s x :=
      ((hrr.append hr₂.envMixed).append hnest).append hr₄.envMixed
    have hR := (hfull.callMut hd₁ hQ₀ hM).2.2.2.2.1
    have hdomx : m.rf = false → m.hdr.rc ≠ 1 →
        (∀ c', DropExhausts x.g.V.heap f c' → ∀ oc, x.g.V.heap c' = some oc →
          AllocBacked x.g.V c' oc ∧ (c' ≠ f → Packable c') ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs) ∧
        ∀ y oy, Q₀ y → x.g.V.heap y = some oy → 0 < oy.1.rc → ¬ DropTouches x.g.V.heap f y := by
      intro h0 h1
      obtain ⟨hfr, hch⟩ := hRD h0 h1
      have hinc : IncEach (ObjBody.closure d.fn d.ar d.fixed).refs s.g.V s.g.rd b.stop.1 b.stop.2 := by
        simpa [OverCall, h0, h1] using hoc
      have ho₁ : ∃ h₁ : ObjHdr, s₁.g.V.heap f = some (h₁, .closure d.fn d.ar d.fixed) := by
        rw [hV₁, hinc.1]; simp; exact ⟨_, _, ho, rfl⟩
      obtain ⟨h₁, ho₁⟩ := ho₁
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
      · obtain ⟨o, hoy, hpos₀⟩ := hR.pos_back hq hy hpos
        rintro (ey | ⟨b', ob, hb, hob, hmm⟩)
        · subst ey; rw [ho] at hoy; cases hoy; have := hQf' h0 h1 hq; simp only at hpos₀; omega
        · by_cases eb : b' = f
          · subst eb; rw [ho₄] at hob; cases hob
            have := hws h1 y hmm hq o hoy; omega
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
    let Bσ : Nat → Nat := fun q => σ.mine q - argRefs (f :: args) q
    have hA : GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
        ∀ q, Bσ q ≤ u₁.mine q) (OtherStep A Ψ Q hf) _ _ σ u :=
      (((((hr₁.envAbove.append (hrr.aboveM (B := Bσ) fun q => by
          simp only [Bσ]; rw [argRefs_cons_obj hfs, ← hm₁]; have := hargs q; have := hc₀le q
          simp only [c₀] at this ⊢; omega)).append hr₂.envAbove).append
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

/-! ## A sequential application is an interleaved one -/

/-- **A sequential application is one among other threads with no other
threads' step** (`ApplyObsI.NoEnv`): each round with no step at its
boundaries, its phases the batches `ApplyAux` composes, and each code's
sequential execution its execution among other threads as itself
(`CodeSpec.LegalI`'s first clause, asked at every entry the
precondition admits), aborts included. `OpsOnly` (permanent: the
codes' observations are of operations, `CallObs.toI`, as `NoEnv`
asks) is what makes each observation a `CallObs`'s; without it a code
may mark, and `ApplyAux.toInterleaved_events` concludes the general
form, `ApplyObsI.NoEnvE`. -/
theorem ApplyAux.toInterleaved {S : CodeSpecs} {E : RuntimeEnv A}
    (hLegal : ∀ fn spec, S fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd)
    (hops : CodeSpecs.OpsOnly S) :
    ∀ (fuel f : Nat) (args : List Nat) (V : AllocView) (rd : ByteReader)
      (out : Outcome (Nat × AllocView × ByteReader)),
      ApplyAux S E fuel f args V rd out →
      ∃ obs : ApplyObsI Unit, obs.NoEnv ∧ ApplyAuxI S (ApplyPhaseB E) fuel f args (V, rd) obs out
  | 0, _, _, _, _, _, h => h.elim
  | fuel + 1, f, args, V, rd, out, h => by
    by_cases hfs : IsScalar f
    · simp only [ApplyAux, hfs, ↓reduceIte] at h
      cases out with
      | abort => exact h.elim
      | ok res =>
        obtain ⟨r, V', rd'⟩ := res
        obtain ⟨rfl, hdec⟩ := h
        exact ⟨.scalar ⟨[], (), (V', rd')⟩ [], ⟨rfl, rfl⟩, .scalar hfs ⟨(V', rd'), rfl, hdec⟩⟩
    simp only [ApplyAux, hfs, ↓reduceIte] at h
    obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
    revert h
    generalize hcase : applyCase fixed.length ar args.length = ac
    intro h
    cases ac with
    | under =>
      cases out with
      | abort =>
        exact ⟨.underAbort [] (), rfl, .underAbort (hdr := hdr) (d := ⟨fn, ar, fixed⟩) hfs ho hcase
          ⟨rfl, h⟩⟩
      | ok res =>
        obtain ⟨r, V', rd'⟩ := res
        exact ⟨.under ⟨[], (), (V', rd')⟩ r [], ⟨rfl, rfl⟩,
          .under (hdr := hdr) (d := ⟨fn, ar, fixed⟩) hfs ho hcase ⟨(V', rd'), rfl, h⟩⟩
    | exact =>
      obtain ⟨spec, hS, V₁, rd₁, hrel, hpre, io, hobs⟩ := h
      obtain ⟨obs, rfl⟩ := hops _ spec hS _ _ _ _ _ hobs
      have hI := ((hLegal fn spec hS _ _ _ hpre).1 _ _ hobs).1
      cases out with
      | abort =>
        exact ⟨.exactAbort ⟨[], (), (V₁, rd₁)⟩ ⟨fn, ar, fixed⟩ [] obs.toI, ⟨rfl, rfl, obs, rfl⟩,
          .exactAbort (hdr := hdr) hfs ho hcase ⟨(V₁, rd₁), rfl, hrel⟩ ⟨spec, hS, hpre, hI⟩⟩
      | ok res =>
        obtain ⟨r, V', rd'⟩ := res
        exact ⟨.exact ⟨[], (), (V₁, rd₁)⟩ ⟨fn, ar, fixed⟩ [] obs.toI r (V', rd') [],
          ⟨rfl, rfl, rfl, obs, rfl⟩,
          .exact (hdr := hdr) hfs ho hcase ⟨(V₁, rd₁), rfl, hrel⟩ ⟨spec, hS, hpre, hI⟩⟩
    | over rf =>
      obtain ⟨spec, hS, n, V₀, rd₀, hoc, hpre, hrest⟩ := h
      rcases hrest with ⟨⟨io, hobs⟩, rfl⟩ | ⟨g, V₂, rd₂, V₃, rd₃, ⟨io, hobs⟩, hret, hrec⟩
      · obtain ⟨obs, rfl⟩ := hops _ spec hS _ _ _ _ _ hobs
        have hI := ((hLegal fn spec hS _ _ _ hpre).1 _ _ hobs).1
        exact ⟨.overAbort ⟨[], (), (V₀, rd₀)⟩ ⟨fn, ar, fixed⟩ ⟨rf, hdr, n, rd₀⟩ [] obs.toI,
          ⟨rfl, rfl, obs, rfl⟩,
          .overAbort (m := ⟨rf, hdr, n, rd₀⟩) hfs ho hcase ⟨(V₀, rd₀), rfl, hoc, rfl⟩
            ⟨spec, hS, hpre, hI⟩⟩
      · obtain ⟨obs, rfl⟩ := hops _ spec hS _ _ _ _ _ hobs
        have hI := ((hLegal fn spec hS _ _ _ hpre).1 _ _ hobs).1
        obtain ⟨rest, hne, hrest⟩ := ApplyAux.toInterleaved hLegal hops fuel g _ V₃ rd₃ out hrec
        exact ⟨.over ⟨[], (), (V₀, rd₀)⟩ ⟨fn, ar, fixed⟩ ⟨rf, hdr, n, rd₀⟩ [] obs.toI g (V₂, rd₂)
            ⟨[], (), (V₃, rd₃)⟩ rest, ⟨rfl, rfl, rfl, ⟨obs, rfl⟩, hne⟩,
          .over (m := ⟨rf, hdr, n, rd₀⟩) hfs ho hcase ⟨(V₀, rd₀), rfl, hoc, rfl⟩
            ⟨spec, hS, hpre, hI⟩ ⟨(V₃, rd₃), rfl, hret⟩ hrest⟩

/-- **`Apply` is an `ApplyI`** with no other threads' step
(`ApplyAux.toInterleaved`), the argument kept. -/
theorem Apply.toInterleaved {S : CodeSpecs} {E : RuntimeEnv A}
    (hLegal : ∀ fn spec, S fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd)
    (hops : CodeSpecs.OpsOnly S) {f : Nat} {args : List Nat} {V : AllocView} {rd : ByteReader}
    {out : Outcome (Nat × AllocView × ByteReader)} (h : Apply S E f args V rd out) :
    ∃ obs : ApplyObsI Unit, obs.NoEnv ∧ ApplyI S (ApplyPhaseB E) f args (V, rd) obs out := by
  obtain ⟨obs, hn, ha⟩ := ApplyAux.toInterleaved hLegal hops _ f args V rd out h.2
  exact ⟨obs, hn, h.1, ha⟩

/-- A sequential observation of operations has no other thread's event. -/
theorem ApplyObsI.NoEnvE.code_toI (obs : CallObs) : ApplyObsI.NoEnvE.code obs.toI := by
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp he
    exact .inl ⟨t, rfl⟩
  · cases h : obs.ending with
    | none => exact .inl (by simp [CallObs.toI, h])
    | some why => exact .inr (.inl ⟨why, by simp [CallObs.toI, h]⟩)

/-- An observation of a sequential execution, its exchanges admitted,
has no other thread's event. -/
theorem ApplyObsI.NoEnvE.code_of_seqX {io : ICallObs} {s : CallState} (h : io.SeqX s) :
    ApplyObsI.NoEnvE.code io := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases h.1.kinds e he with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · cases e : io.ending with
    | none => exact .inl rfl
    | some en =>
      cases en with
      | ordinary why => exact .inr (.inl ⟨why, rfl⟩)
      | markFailed w prior n V rd => exact .inr (.inr ⟨w, prior, n, V, rd, rfl⟩)

/-- An observation of a sequential execution has no other thread's
event. -/
theorem ApplyObsI.NoEnvE.code_of_seq {io : ICallObs} {s : CallState} (h : io.Seq s) :
    ApplyObsI.NoEnvE.code io := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases h.1.own_or_mark e he with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · cases e : io.ending with
    | none => exact .inl rfl
    | some en =>
      cases en with
      | ordinary why => exact .inr (.inl ⟨why, rfl⟩)
      | markFailed w prior n V rd => exact .inr (.inr ⟨w, prior, n, V, rd, rfl⟩)

/-- **`ApplyObsI.NoEnv` refines `ApplyObsI.NoEnvE`.** -/
theorem ApplyObsI.NoEnv.noEnvE : ∀ {obs : ApplyObsI Unit}, obs.NoEnv → obs.NoEnvE
  | .scalar .., h => h
  | .under .., h => h
  | .underAbort .., h => h
  | .exact .., ⟨h1, h2, h3, obs, rfl⟩ => ⟨h1, h2, h3, ApplyObsI.NoEnvE.code_toI obs⟩
  | .exactAbort .., ⟨h1, h2, obs, rfl⟩ => ⟨h1, h2, ApplyObsI.NoEnvE.code_toI obs⟩
  | .over .., ⟨h1, h2, h3, ⟨obs, rfl⟩, hr⟩ => ⟨h1, h2, h3, ApplyObsI.NoEnvE.code_toI obs, hr.noEnvE⟩
  | .overAbort .., ⟨h1, h2, obs, rfl⟩ => ⟨h1, h2, ApplyObsI.NoEnvE.code_toI obs⟩

/-- **A sequential application whose codes' executions are observed as
events is an interleaved transcript with no boundary step and no `.env`
event** (`ApplyObsI.NoEnvE`): `ApplyAux.toInterleaved` without `OpsOnly`,
each code's observation its sequential one (`CodeSpec.LegalI`'s first
clause: an execution's observation is sequential, its exchanges of a
reference admitted, `ICallObs.SeqX`, so it has no `.env` event), marks,
failed marks and exchanges included. A claim about the
transcript's events, not about a run realizing them: a `.mark` event's
lifted run may interleave other threads' steps inside its walk; a run of
the code's own steps alone is `ILiftsAt.codeRunSeq`'s. -/
theorem ApplyAux.toInterleaved_events {S : CodeSpecs} {E : RuntimeEnv A}
    (hLegal : ∀ fn spec, S fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd) :
    ∀ (fuel f : Nat) (args : List Nat) (V : AllocView) (rd : ByteReader)
      (out : Outcome (Nat × AllocView × ByteReader)),
      ApplyAux S E fuel f args V rd out →
      ∃ obs : ApplyObsI Unit, obs.NoEnvE ∧ ApplyAuxI S (ApplyPhaseB E) fuel f args (V, rd) obs out
  | 0, _, _, _, _, _, h => h.elim
  | fuel + 1, f, args, V, rd, out, h => by
    by_cases hfs : IsScalar f
    · simp only [ApplyAux, hfs, ↓reduceIte] at h
      cases out with
      | abort => exact h.elim
      | ok res =>
        obtain ⟨r, V', rd'⟩ := res
        obtain ⟨rfl, hdec⟩ := h
        exact ⟨.scalar ⟨[], (), (V', rd')⟩ [], ⟨rfl, rfl⟩, .scalar hfs ⟨(V', rd'), rfl, hdec⟩⟩
    simp only [ApplyAux, hfs, ↓reduceIte] at h
    obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
    revert h
    generalize hcase : applyCase fixed.length ar args.length = ac
    intro h
    cases ac with
    | under =>
      cases out with
      | abort =>
        exact ⟨.underAbort [] (), rfl, .underAbort (hdr := hdr) (d := ⟨fn, ar, fixed⟩) hfs ho hcase
          ⟨rfl, h⟩⟩
      | ok res =>
        obtain ⟨r, V', rd'⟩ := res
        exact ⟨.under ⟨[], (), (V', rd')⟩ r [], ⟨rfl, rfl⟩,
          .under (hdr := hdr) (d := ⟨fn, ar, fixed⟩) hfs ho hcase ⟨(V', rd'), rfl, h⟩⟩
    | exact =>
      obtain ⟨spec, hS, V₁, rd₁, hrel, hpre, io, hobs⟩ := h
      obtain ⟨hI, hseq⟩ := (hLegal fn spec hS _ _ _ hpre).1 _ _ hobs
      cases out with
      | abort =>
        exact ⟨.exactAbort ⟨[], (), (V₁, rd₁)⟩ ⟨fn, ar, fixed⟩ [] io,
          ⟨rfl, rfl, ApplyObsI.NoEnvE.code_of_seqX hseq⟩,
          .exactAbort (hdr := hdr) hfs ho hcase ⟨(V₁, rd₁), rfl, hrel⟩ ⟨spec, hS, hpre, hI⟩⟩
      | ok res =>
        obtain ⟨r, V', rd'⟩ := res
        exact ⟨.exact ⟨[], (), (V₁, rd₁)⟩ ⟨fn, ar, fixed⟩ [] io r (V', rd') [],
          ⟨rfl, rfl, rfl, ApplyObsI.NoEnvE.code_of_seqX hseq⟩,
          .exact (hdr := hdr) hfs ho hcase ⟨(V₁, rd₁), rfl, hrel⟩ ⟨spec, hS, hpre, hI⟩⟩
    | over rf =>
      obtain ⟨spec, hS, n, V₀, rd₀, hoc, hpre, hrest⟩ := h
      rcases hrest with ⟨⟨io, hobs⟩, rfl⟩ | ⟨g, V₂, rd₂, V₃, rd₃, ⟨io, hobs⟩, hret, hrec⟩
      · obtain ⟨hI, hseq⟩ := (hLegal fn spec hS _ _ _ hpre).1 _ _ hobs
        exact ⟨.overAbort ⟨[], (), (V₀, rd₀)⟩ ⟨fn, ar, fixed⟩ ⟨rf, hdr, n, rd₀⟩ [] io,
          ⟨rfl, rfl, ApplyObsI.NoEnvE.code_of_seqX hseq⟩,
          .overAbort (m := ⟨rf, hdr, n, rd₀⟩) hfs ho hcase ⟨(V₀, rd₀), rfl, hoc, rfl⟩
            ⟨spec, hS, hpre, hI⟩⟩
      · obtain ⟨hI, hseq⟩ := (hLegal fn spec hS _ _ _ hpre).1 _ _ hobs
        obtain ⟨rest, hne, hrest⟩ := ApplyAux.toInterleaved_events hLegal fuel g _ V₃ rd₃ out hrec
        exact ⟨.over ⟨[], (), (V₀, rd₀)⟩ ⟨fn, ar, fixed⟩ ⟨rf, hdr, n, rd₀⟩ [] io g (V₂, rd₂)
            ⟨[], (), (V₃, rd₃)⟩ rest, ⟨rfl, rfl, rfl, ApplyObsI.NoEnvE.code_of_seqX hseq, hne⟩,
          .over (m := ⟨rf, hdr, n, rd₀⟩) hfs ho hcase ⟨(V₀, rd₀), rfl, hoc, rfl⟩
            ⟨spec, hS, hpre, hI⟩ ⟨(V₃, rd₃), rfl, hret⟩ hrest⟩

/-- **`Apply` is an `ApplyI`** with no other threads' step
(`ApplyObsI.NoEnvE`, `ApplyAux.toInterleaved_events`), the argument
kept. -/
theorem Apply.toInterleaved_events {S : CodeSpecs} {E : RuntimeEnv A}
    (hLegal : ∀ fn spec, S fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd)
    {f : Nat} {args : List Nat} {V : AllocView} {rd : ByteReader}
    {out : Outcome (Nat × AllocView × ByteReader)} (h : Apply S E f args V rd out) :
    ∃ obs : ApplyObsI Unit, obs.NoEnvE ∧ ApplyI S (ApplyPhaseB E) f args (V, rd) obs out := by
  obtain ⟨obs, hn, ha⟩ := ApplyAux.toInterleaved_events hLegal _ f args V rd out h.2
  exact ⟨obs, hn, h.1, ha⟩

/-! ## With no other threads' step at the boundaries, the domain is `ApplyDom` -/

/-- With no other threads' step admitted at a boundary, its closure is
its continuation where it starts. -/
theorem ApplyGapClose.nil_iff {Q : Nat → Prop} {hf : Nat → Nat} {j : ApplyBoundary} {s : RunState}
    {K : RunState → Prop} :
    ApplyGapClose A Ψ Q hf (fun _ es => es = []) j s K ↔ K s := by
  refine ⟨fun h => h [] s rfl (.nil s), fun h es u hes hg => ?_⟩
  subst hes; cases hg; exact h

/-- **With no other threads' step at the boundaries, `ApplyDomI` is
`ApplyDom`**: each boundary's closure is its continuation at the phase's
end, the code's entry the release's or `OverCall`'s end
(`ReleaseEntry`, `OverEntry`), and the resumed drop's domain asked at
the code's end. -/
theorem ApplyDomI.nil_iff {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {P : Nat → RunState → Prop} :
    ∀ (fuel : Nat) (σ : RunState) (f : Nat) (args : List Nat),
      ApplyDomI A Ψ Q₀ Q hf S E (fun _ es => es = []) P fuel σ f args ↔
        ApplyDom A Ψ Q₀ Q hf S E P fuel σ f args
  | 0, _, _, _ => by simp only [ApplyDomI, ApplyDomIP, ApplyDom, ApplyDomP]
  | fuel + 1, σ, f, args => by
    simp only [ApplyDomI, ApplyDomIP, ApplyDom, ApplyDomP, ApplyGapClose.nil_iff]
    by_cases hfs : IsScalar f
    · simp only [hfs, ↓reduceIte]
    · simp only [hfs, ↓reduceIte]
      refine forall_congr' fun hdr => forall_congr' fun fn => forall_congr' fun ar =>
        forall_congr' fun fixed => imp_congr_right fun _ => ?_
      generalize applyCase fixed.length ar args.length = ac
      cases ac with
      | under => exact Iff.rfl
      | exact =>
        refine and_congr_right fun _ => forall_congr' fun spec => imp_congr_right fun _ =>
          forall_congr' fun V₁ => forall_congr' fun rd₁ => imp_congr_right fun _ =>
          forall_congr' fun s₁ => imp_congr_right fun hRE => ?_
        obtain ⟨-, -, K, -, rfl⟩ := hRE
        exact Iff.rfl
      | over rf =>
        simp only [ApplyDomI.nil_iff fuel]
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun spec =>
          imp_congr_right fun _ => forall_congr' fun n => forall_congr' fun V₀ =>
          forall_congr' fun rd₀ => imp_congr_right fun _ => forall_congr' fun s₁ =>
          imp_congr_right fun hOE => ?_
        obtain ⟨-, K, raw', mt, -, -, rfl⟩ := hOE
        exact Iff.rfl

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.closureKept` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.closureKept : type_of% @OtherStep.closureKept := @OtherStep.closureKept

/-- `ApplyGapTrace.facts` under the dot name of `ApplyGapTraceP`, at `P = ⊥`. -/
theorem ApplyGapTraceP.facts : type_of% @ApplyGapTrace.facts := @ApplyGapTrace.facts

/-- `ApplyGapTrace.tokKept` under the dot name of `ApplyGapTraceP`, at `P = ⊥`. -/
theorem ApplyGapTraceP.tokKept : type_of% @ApplyGapTrace.tokKept := @ApplyGapTrace.tokKept

end LeanObjectModel
