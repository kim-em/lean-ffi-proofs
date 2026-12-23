/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplySPrim

/-!
# Each phase among other threads' steps as one caller run (milestone 5, A3d-3b)

Each phase of `ApplyPhaseS`, walked operation by operation
(`ApplyPhase.walk`), with the invariant its operations need: the scalar
arm's drops (`ApplyPhaseS.scalarRun`), the release of a closure
(`ApplyPhaseS.releaseRun`), `fix_args` (`ApplyPhaseS.underRun`) and
`OverCall` (`ApplyPhaseS.overRun`), each with the other threads' steps
its inner policy admits between its operations; what those steps keep
is `ApplyGapTrace.closureKept`, `ApplyGapTrace.nonpos_kept` and
`ApplyGapTrace.rawKept`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- A successful phase other than `fix_args`'s abort: its operations, from
its start, run to its end. -/
theorem ApplyPhaseS.steps {E : RuntimeEnv A} {op : ApplyPhaseOp} {s t : ApplySnap}
    {log : ApplyPhaseLog} (h : ApplyPhaseS A E op s log (.ok t)) :
    ∃ ps, ApplyPhaseProg op s = some ps ∧ ApplyStepsI A E ps s log t ∧
      (∀ f d m, op = .over f d m → m.bytes = t.2) ∧ ∀ e ∈ log.head?, e.1 = [] := by
  cases op with
  | underAbort => obtain ⟨h, -⟩ := h; cases h
  | _ =>
    obtain ⟨ps, t', hp, ht, hh, hs, hb⟩ := h
    cases ht
    exact ⟨ps, hp, hs, hb, hh⟩

/-! ## The scalar arm's drops -/

theorem argRefs_of_scalars {l : List Nat} (hl : ∀ w ∈ l, ¬ ¬ IsScalar w) (q : Nat) : argRefs l q = 0 := by
  simp only [argRefs]
  split
  · rfl
  · rename_i hq
    exact List.count_eq_zero.mpr fun hm => hl q hm hq

/-- **The scalar arm's drops among other threads' steps as one run of
the caller's**: from a state the application's run reaches, in which
the call holds the arguments, each drop's domain at the state it runs
at, the drops are the call's own steps among the inner steps the policy
admits, to a state at the phase's end, which the run reaches, the call
holding what it held less the arguments. -/
theorem ApplyPhaseS.scalarRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {Bi : ApplyStepPolicy} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {args : List Nat} {s : RunState} {log : ApplyPhaseLog} {t : ApplySnap} {K K' : RunState → Prop}
    {B : Nat → Nat}
    (hr : ApplyReady A Q hf s) (hph : ApplyPhaseS A E (.scalar args) (s.g.V, s.g.rd) log (.ok t))
    (hE : ∀ ps, ApplyPhaseProg (.scalar args) (s.g.V, s.g.rd) = some ps →
      ApplyPhaseEnv A Ψ Q hf Bi (.scalar args) 0 ps log s K)
    (hD : ∀ ps, ApplyPhaseProg (.scalar args) (s.g.V, s.g.rd) = some ps →
      ApplyPhaseDom A Ψ Q₀ Q hf E Bi (.scalar args) 0 ps s K')
    (hw : ∀ q, argRefs args q ≤ s.mine q) (hB : ∀ q, B q ≤ s.mine q - argRefs args q) :
    ∃ (c c' : Nat → Nat) (w : RunState),
      GRun (fun c p s s' => OwnStepM A Ψ Q₀ Q hf c p s s' ∧ ∀ q, B q ≤ s'.mine q)
        (OtherStep A Ψ Q hf) c c' s w ∧
      (w.g.V, w.g.rd) = t ∧ ApplyReady A Q hf w ∧ (∀ q, w.mine q + argRefs args q = s.mine q) ∧
      K w ∧ K' w ∧ w.hfTok = s.hfTok := by
  obtain ⟨ps, hp, hsteps, -, -⟩ := hph.steps
  let I : List ApplyPrim → RunState → Prop := fun ps u => ∃ rest, rest <:+ args ∧
    ps = (rest.filter fun w => ¬ IsScalar w).map .dec ∧
    ∀ q, u.mine q + argRefs args q = s.mine q + argRefs rest q
  have hI0 : I ps s := ⟨args, List.suffix_refl _, by simpa [ApplyPhaseProg] using hp.symm,
    fun _ => rfl⟩
  obtain ⟨c, c', w, hrun, hw', hrw, ⟨_, rest, -, hps, hm⟩, hK, hK', hh⟩ :=
    ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .scalar args) (B := B) hQ₀ hM (fun _ => I)
      (fun k p ps u g e _ _ hI hr htr => by
        obtain ⟨rest, hsuf, hps, hm⟩ := hI
        obtain ⟨hd, hl, ht, hi⟩ := hr
        have hme := (htr.facts hd hl ht hi).2.2.2.2.2.1
        exact ⟨rest, hsuf, hps, fun q => by rw [hme]; exact hm q⟩)
      (fun _ p ps e hI _ => by
        obtain ⟨rest, -, hps, hm⟩ := hI
        obtain ⟨w, ws, hpw, rfl, hmap⟩ := List.map_eq_cons_iff.mp hps.symm
        obtain ⟨l₁, l₂, rfl, -, hws, -⟩ := List.filter_eq_cons_iff.mp hpw
        show 1 ≤ e.mine w
        have h1 := hm w; have h2 := hw w
        have h3 : 0 < argRefs (l₁ ++ w :: l₂) w := argRefs_pos (by simp) (by simpa using hws)
        omega)
      (fun _ p ps e t u hI _ _ _ hP _ => by
        obtain ⟨rest, hsuf, hps, hm⟩ := hI
        obtain ⟨w, ws, hpw, rfl, hmap⟩ := List.map_eq_cons_iff.mp hps.symm
        obtain ⟨l₁, l₂, rfl, hl₁, hws, hl₂⟩ := List.filter_eq_cons_iff.mp hpw
        obtain ⟨L₂, -, rfl⟩ := hP
        refine ⟨l₂, List.IsSuffix.trans ⟨l₁ ++ [w], by simp⟩ hsuf,
          by rw [← hmap, hl₂], fun q => ?_⟩
        have h1 := hm q
        rw [argRefs_append, argRefs_cons_obj (by simpa using hws),
          argRefs_of_scalars (l := l₁) (fun x hx => by simpa using hl₁ x hx)] at h1
        have h3 : single w q ≤ e.mine q := by
          by_cases e' : q = w
          · subst e'; simp only [single_self]
            have := hm q; have := hw q
            have h4 : 0 < argRefs (l₁ ++ q :: l₂) q := argRefs_pos (by simp) (by simpa using hws)
            omega
          · simp [single_ne e']
        simp only; omega)
      (fun _ ps u hI q => by
        obtain ⟨rest, hsuf, -, hm⟩ := hI
        have h1 := hm q; have h2 := hB q
        omega)
      hsteps 0 s K K' rfl hI0 hr (hE ps hp) (hD ps hp)
  refine ⟨c, c', w, hrun, hw', hrw, fun q => ?_, hK, hK', hh⟩
  have h0 : argRefs rest q = 0 := by
    have : (rest.filter fun w => ¬ IsScalar w) = [] := by
      cases h : (rest.filter fun w => ¬ IsScalar w) with
      | nil => rfl
      | cons a l => rw [h] at hps; cases hps
    rw [← filter_count_argRefs]
    rw [show (rest.filter fun w => !decide (IsScalar w)) = rest.filter fun w => ¬ IsScalar w by
      simp]
    rw [this]; rfl
  have := hm q; omega

/-! ## The release of a closure -/

/-- **Other threads' steps alone keep an unshared object the call holds**
(`OtherStep.held_kept`): its heap entry and its bytes. -/
theorem GRun.envHeldKept {Q : Nat → Prop} {hf c p : Nat → Nat} {s u : RunState}
    (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p s u) {x : Nat} {o : Obj}
    (ho : s.g.V.heap x = some o) (hu : isUnshared o.1.rc = true) (hm : 0 < s.mine x + hf x) :
    u.g.V.heap x = some o ∧ Agree s.g.rd u.g.rd x o.extent := by
  induction h with
  | done => exact ⟨ho, fun _ _ _ => rfl⟩
  | own hs => exact hs.elim
  | env hs _ ih =>
    obtain ⟨h1, h2⟩ := hs.held_kept ho hu hm
    obtain ⟨i1, i2⟩ := ih h1 (by rw [hs.mine_eq]; exact hm)
    exact ⟨i1, fun y hy hy' => (i2 y hy hy').trans (h2 y hy hy')⟩

/-- What the release of the closure `f` (`closure fn ar fixed`) has left
to do at `u`, from a state at which the call held `m₀`: an exclusive
one's free, `f` still at a count of 1; a shared one's increments of the
captures not yet incremented (`ws`, after `done`), then its drop, `f`
still the closure; or nothing, the call holding the captures instead of
`f`. -/
def ApplyRelInv (f fn ar : Nat) (fixed : List Nat) (m₀ : Nat → Nat) (ps : List ApplyPrim)
    (u : RunState) : Prop :=
  (ps = [.free f] ∧ (∀ q, u.mine q = m₀ q) ∧
    ∃ hdr, u.g.V.heap f = some (hdr, .closure fn ar fixed) ∧ hdr.rc = 1) ∨
  (∃ done ws, (ObjBody.closure fn ar fixed).refs = done ++ ws ∧ ps = ws.map .inc ++ [.dec f] ∧
    (∀ q, u.mine q = m₀ q + done.count q) ∧ ∃ hdr, u.g.V.heap f = some (hdr, .closure fn ar fixed)) ∨
  (ps = [] ∧ ∀ q, u.mine q = m₀ q + (ObjBody.closure fn ar fixed).refs.count q - single f q)

theorem ApplyRelInv.start {f fn ar : Nat} {fixed : List Nat} {hdr : ObjHdr} {m₀ : Nat → Nat}
    {u : RunState} (ho : u.g.V.heap f = some (hdr, .closure fn ar fixed)) (hm : ∀ q, u.mine q = m₀ q) :
    ApplyRelInv f fn ar fixed m₀ (ApplyReleaseProg f (hdr, .closure fn ar fixed)) u := by
  unfold ApplyReleaseProg
  by_cases h1 : hdr.rc = 1
  · exact .inl ⟨by simp [h1], hm, hdr, ho, h1⟩
  · exact .inr (.inl ⟨[], _, rfl, by simp only [h1, ↓reduceIte]; rfl, fun q => by simp [hm q], hdr, ho⟩)

theorem ApplyRelInv.gap {Q : Nat → Prop} {hf : Nat → Nat} {f fn ar : Nat} {fixed : List Nat}
    {m₀ : Nat → Nat} {ps : List ApplyPrim} {u e : RunState} {c p : Nat → Nat}
    (hf1 : 1 ≤ m₀ f) (h : ApplyRelInv f fn ar fixed m₀ ps u) (hd : Discipline Q hf u)
    (hr : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p u e) (hme : e.mine = u.mine) :
    ApplyRelInv f fn ar fixed m₀ ps e := by
  rcases h with ⟨rfl, hm, hdr, ho, h1⟩ | ⟨done, ws, hrefs, rfl, hm, hdr, ho⟩ | h
  · refine .inl ⟨rfl, fun q => by rw [hme]; exact hm q, hdr, ?_, h1⟩
    exact (hr.envHeldKept ho (by simp [isUnshared, h1]) (by have := hm f; omega)).1
  · obtain ⟨hdr', ho'⟩ := hr.envClosureKept hd (by have := hm f; omega) ho
    exact .inr (.inl ⟨done, ws, hrefs, rfl, fun q => by rw [hme]; exact hm q, hdr', ho'⟩)
  · exact .inr (.inr ⟨h.1, fun q => by rw [hme]; exact h.2 q⟩)

theorem ApplyRelInv.ctx {f fn ar : Nat} {fixed : List Nat} {m₀ : Nat → Nat} {p : ApplyPrim}
    {ps : List ApplyPrim} {e : RunState} (hf1 : 1 ≤ m₀ f) (h : ApplyRelInv f fn ar fixed m₀ (p :: ps) e) :
    ApplyPrimCtx p e := by
  rcases h with ⟨hp, hm, hdr, ho, h1⟩ | ⟨done, ws, hrefs, hp, hm, hdr, ho⟩ | ⟨h, -⟩
  · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
    exact ⟨by rw [hm]; exact hf1, _, ho, h1, trivial⟩
  · cases ws with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
      show 1 ≤ e.mine f
      rw [hm]; omega
    | cons w ws =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
      exact ⟨f, _, by rw [hm]; omega, ho, by rw [hrefs]; simp⟩
  · cases h

theorem ApplyRelInv.post {E : RuntimeEnv A} {f fn ar : Nat} {fixed : List Nat} {m₀ : Nat → Nat}
    {p : ApplyPrim} {ps : List ApplyPrim} {e u : RunState} {t : ApplySnap}
    (h : ApplyRelInv f fn ar fixed m₀ (p :: ps) e) (hI : ApplyPrimI A E p (e.g.V, e.g.rd) t)
    (hP : ApplyPrimPost p e t u) : ApplyRelInv f fn ar fixed m₀ ps u := by
  rcases h with ⟨hp, hm, hdr, ho, h1⟩ | ⟨done, ws, hrefs, hp, hm, hdr, ho⟩ | ⟨h, -⟩
  · simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨o, ho', rfl⟩ := hP
    rw [ho] at ho'; cases ho'
    exact .inr (.inr ⟨rfl, fun q => by simp only; rw [hm]⟩)
  · cases ws with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨L₂, -, rfl⟩ := hP
      refine .inr (.inr ⟨rfl, fun q => ?_⟩)
      simp only; rw [hm, hrefs, List.append_nil]
    | cons w ws =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      subst hP
      obtain ⟨o, ho₁, hV, -, -⟩ := hI
      have hb := setRc_body e.g.V.heap w (incRefN o.1.rc 1) f
      rw [ho] at hb
      obtain ⟨⟨hdr', b⟩, hb', eb⟩ := Option.map_eq_some_iff.mp hb
      simp only at eb; subst eb
      refine .inr (.inl ⟨done ++ [w], ws, by rw [hrefs]; simp, rfl, fun q => ?_, hdr', ?_⟩)
      · simp only; rw [hm, List.count_append]; simp only [single, List.count_cons, List.count_nil, beq_iff_eq]
        by_cases e' : q = w <;> simp [e', eq_comm] <;> omega
      · show t.1.heap f = _; rw [hV]; exact hb'
  · cases h

/-- A closure's references are its object captures: `argRefs` of its
fixed arguments. -/
theorem closure_refs_count_eq (fn ar : Nat) (fixed : List Nat) (q : Nat) :
    (ObjBody.closure fn ar fixed).refs.count q = argRefs fixed q := by
  by_cases hq : IsScalar q
  · simp only [argRefs, hq, ite_true]
    refine List.count_eq_zero.mpr fun hm => ?_
    simp only [ObjBody.refs, ObjBody.fields, List.mem_filter] at hm
    simp [hq] at hm
  · simp only [argRefs, hq, ite_false]
    exact closure_refs_count hq

/-- **The release of a closure among other threads' steps as one run of
the caller's** (`lean_apply_*`'s saturated arm): from a state the
application's run reaches, in which the call holds the closure `f`, each
operation's domain at the state it runs at, an exclusive `f` freed or a
shared one's captures incremented one at a time and `f` dropped, among
the inner steps the policy admits, to a state at the phase's end, which
the run reaches, the call holding `f`'s fixed arguments instead of `f`. -/
theorem ApplyPhaseS.releaseRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {Bi : ApplyStepPolicy} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {op : ApplyPhaseOp} {f : Nat} {s : RunState} {log : ApplyPhaseLog} {t : ApplySnap}
    {K K' : RunState → Prop} {B : Nat → Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (hr : ApplyReady A Q hf s) (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hsteps : ApplyStepsI A E (ApplyReleaseProg f (hdr, .closure fn ar fixed)) (s.g.V, s.g.rd) log t)
    (hE : ApplyPhaseEnv A Ψ Q hf Bi op 0 (ApplyReleaseProg f (hdr, .closure fn ar fixed)) log s K)
    (hD : ApplyPhaseDom A Ψ Q₀ Q hf E Bi op 0 (ApplyReleaseProg f (hdr, .closure fn ar fixed)) s K')
    (hf1 : 1 ≤ s.mine f) (hB : ∀ q, B q ≤ s.mine q - single f q) :
    ∃ (c c' : Nat → Nat) (w : RunState),
      GRun (fun c p s s' => OwnStepM A Ψ Q₀ Q hf c p s s' ∧ ∀ q, B q ≤ s'.mine q)
        (OtherStep A Ψ Q hf) c c' s w ∧
      (w.g.V, w.g.rd) = t ∧ ApplyReady A Q hf w ∧
      (∀ q, w.mine q = s.mine q + argRefs fixed q - single f q) ∧ K w ∧ K' w ∧ w.hfTok = s.hfTok := by
  obtain ⟨c, c', w, hrun, hw', hrw, ⟨_, hI⟩, hK, hK', hh⟩ :=
    ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := op) (B := B) hQ₀ hM
      (fun _ => ApplyRelInv f fn ar fixed s.mine)
      (fun _ _ _ u _ _ _ _ hI hr htr => by
        obtain ⟨hd, hl, ht, hi⟩ := hr
        obtain ⟨⟨c₁, p₁, hr₁⟩, -, -, -, -, hme, -⟩ := htr.facts hd hl ht hi
        exact hI.gap hf1 hd hr₁ hme)
      (fun _ _ _ _ hI _ => hI.ctx hf1)
      (fun _ _ _ _ _ _ hI _ hp _ hP _ => hI.post hp hP)
      (fun _ ps u hI q => by
        have := hB q
        rcases hI with ⟨-, hm, -⟩ | ⟨done, ws, -, -, hm, -⟩ | ⟨-, hm⟩ <;> rw [hm q] <;> omega)
      hsteps 0 s K K' rfl (ApplyRelInv.start ho fun _ => rfl) hr hE hD
  refine ⟨c, c', w, hrun, hw', hrw, fun q => ?_, hK, hK', hh⟩
  rcases hI with ⟨h, -⟩ | ⟨done, ws, -, h, -⟩ | ⟨-, hm⟩
  · cases h
  · cases ws <;> simp at h
  · rw [hm q, closure_refs_count_eq]

/-! ## What other threads' steps inside a phase keep -/

/-- **A closure the call holds keeps its body across a gap**, exclusive
(count `1`) exactly when it was, and an exclusive one kept whole
(`OtherStep.closureKept`, `OtherStep.held_kept`, `EnvStep.shared_fwd`). -/
theorem ApplyGapTrace.closureKept {Q : Nat → Prop} {hf : Nat → Nat} {s u : RunState} {es : ApplyGap}
    (h : ApplyGapTrace A Ψ Q hf s es u) (hd : Discipline Q hf s) {x : Nat} (hx : 1 ≤ s.mine x)
    {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : s.g.V.heap x = some (hdr, .closure fn ar fixed)) :
    ∃ hdr', u.g.V.heap x = some (hdr', .closure fn ar fixed) ∧ (hdr'.rc = 1 ↔ hdr.rc = 1) ∧
      (hdr.rc = 1 → hdr' = hdr) := by
  induction h generalizing hdr with
  | nil s => exact ⟨hdr, ho, Iff.rfl, fun _ => rfl⟩
  | @cons s t u v es c p hs _ _ _ ih =>
    have hs : OtherStep A Ψ Q hf c p s t := hs
    obtain ⟨h₁, ho₁⟩ := hs.closureKept hd hx ho
    have hstep : (h₁.rc = 1 ↔ hdr.rc = 1) ∧ (hdr.rc = 1 → h₁ = hdr) := by
      by_cases hu : isUnshared hdr.rc = true
      · have e := (hs.held_kept ho hu (by omega)).1
        rw [e] at ho₁; cases ho₁; exact ⟨Iff.rfl, fun _ => rfl⟩
      · have hu' := hs.step.shared_fwd ho ho₁ (by simpa using hu)
        have h1 : hdr.rc ≠ 1 := fun h1 => hu (by simp [isUnshared, h1])
        have h1' : h₁.rc ≠ 1 := fun h1 => by simp [isUnshared, h1] at hu'
        exact ⟨⟨fun h => absurd h h1', fun h => absurd h h1⟩, fun h => absurd h h1⟩
    obtain ⟨h₂, ho₂, hiff₂, heq₂⟩ :=
      ih (hs.discipline hd).2.1 (by rw [hs.mine_eq]; exact hx) ho₁
    exact ⟨h₂, ho₂, hiff₂.trans hstep.1, fun h1 => by
      rw [heq₂ (hstep.1.mpr h1), hstep.2 h1]⟩

/-- **An object the call holds at a count at most 0 stays so across a
gap**: one the call holds stays allocated (`held_live`); an unshared one
is kept whole (`OtherStep.held_kept`), a shared one stays shared
(`EnvStep.shared_fwd`), a count at most 0. -/
theorem ApplyGapTrace.nonpos_kept {Q : Nat → Prop} {hf : Nat → Nat} {s u : RunState} {es : ApplyGap}
    (h : ApplyGapTrace A Ψ Q hf s es u) (hd : Discipline Q hf s) {y : Nat} (hy : 1 ≤ s.mine y)
    (hn : ∀ o, s.g.V.heap y = some o → o.1.rc ≤ 0) : ∀ o, u.g.V.heap y = some o → o.1.rc ≤ 0 := by
  induction h with
  | nil s => exact hn
  | @cons s t u v es c p hs _ _ _ ih =>
    have hs : OtherStep A Ψ Q hf c p s t := hs
    refine ih (hs.discipline hd).2.1 (by rw [hs.mine_eq]; exact hy) fun o' ho' => ?_
    obtain ⟨-, o, ho⟩ := hd.inv.1.held_live (a := y) (by have := hd.held_ge y; omega)
    by_cases hu : isUnshared o.1.rc = true
    · have e := (hs.held_kept ho hu (by omega)).1
      rw [e] at ho'; obtain rfl := Option.some.inj ho'; exact hn _ ho
    · have hu' := hs.step.shared_fwd ho ho' (by simpa using hu)
      simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu'
      omega

/-- **The call's raw token stays its raw block across a gap**: a token
keeps its count among the raw and reserved lists (`ApplyGapTrace.tokKept`),
and a block of another size than a reservation's is not reserved. -/
theorem ApplyGapTrace.rawKept {Q : Nat → Prop} {hf : Nat → Nat} {s u : RunState} {es : ApplyGap}
    (h : ApplyGapTrace A Ψ Q hf s es u) (ht : u.g.TokensOK) {b : Nat × Nat} (hb : s.mineTok b)
    (hr : b ∈ s.g.raw) (hn : b.2 ≠ miMallocExtent 0) : b ∈ u.g.raw := by
  have hc := (h.tokKept (.inl hb)).1
  have hm : b ∈ u.g.raw ++ u.g.resv := by
    apply List.count_pos_iff.mp
    rw [hc]; exact List.count_pos_iff.mpr (List.mem_append_left _ hr)
  rcases List.mem_append.mp hm with hm | hm
  · exact hm
  · exact absurd (ht.2.2.1 b hm) hn

/-! ## `fix_args` -/

/-- Operations all stores into the block `(r, n)`. -/
def ApplyStores (r n : Nat) (ps : List ApplyPrim) : Prop := ∀ x ∈ ps, ∃ p bs, x = .store r n p bs

theorem ApplyStores.hdr (r n fn ar k : Nat) : ApplyStores r n (fixArgsHdrProg r n fn ar k) := by
  intro x hx
  simp only [fixArgsHdrProg, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem ApplyStores.slots (r n : Nat) :
    ∀ (i : Nat) (ws : List Nat), ApplyStores r n (fixArgsSlotsProg r n false i ws)
  | _, [] => fun _ h => by cases h
  | i, w :: ws => by
    intro x hx
    simp only [fixArgsSlotsProg, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append,
      List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, _, rfl⟩
    · exact ApplyStores.slots r n (i + 1) ws x hx

theorem ApplyStores.tail {r n : Nat} {x : ApplyPrim} {ps : List ApplyPrim} (h : ApplyStores r n (x :: ps)) :
    ApplyStores r n ps := fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `fix_args`'s operations after its fixed arguments' loop: the release
of `f`'s reference, the new arguments' stores and the adoption. -/
def fixArgsRest (f r : Nat) (excl : Bool) (fn ar : Nat) (fixed args : List Nat) : List ApplyPrim :=
  [if excl then ApplyPrim.free f else ApplyPrim.dec f] ++
    fixArgsSlotsProg r (fixArgsObj fn ar (fixed ++ args)).extent false fixed.length args ++
    [.adopt r (fixArgsObj fn ar (fixed ++ args))]

theorem fixArgsProg_eq (f r : Nat) (excl : Bool) (fn ar : Nat) (fixed args : List Nat) :
    fixArgsProg f r excl fn ar fixed args =
      .alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
        (fixArgsHdrProg r (fixArgsObj fn ar (fixed ++ args)).extent fn ar (fixed.length + args.length) ++
          (fixArgsSlotsProg r (fixArgsObj fn ar (fixed ++ args)).extent (!excl) 0 fixed ++
          fixArgsRest f r excl fn ar fixed args)) := by
  simp only [fixArgsProg, fixArgsRest, List.append_assoc, List.cons_append]

/-- `fix_args`'s operations, from the closure `f` read as `(hdr, closure fn ar fixed)`. -/
theorem ApplyPhaseProg.under_eq {f r : Nat} {args : List Nat} {s : ApplySnap} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} (ho : s.1.heap f = some (hdr, .closure fn ar fixed)) :
    ApplyPhaseProg (.under f args r) s = some (fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args) := by
  simp only [ApplyPhaseProg, ho]

theorem closure_mem_refs {fn ar w : Nat} {fixed : List Nat} (hw : w ∈ fixed) (hs : ¬ IsScalar w) :
    w ∈ (ObjBody.closure fn ar fixed).refs := by
  simp only [ObjBody.refs, ObjBody.fields, List.mem_filter]
  exact ⟨hw, by simpa using hs⟩

theorem argRefs_snoc_scalar {l : List Nat} {w : Nat} (hw : IsScalar w) (q : Nat) :
    argRefs (l ++ [w]) q = argRefs l q := by
  rw [argRefs_append, argRefs_cons_scalar hw]; simp [argRefs]

theorem argRefs_snoc_obj {l : List Nat} {w : Nat} (hw : ¬ IsScalar w) (q : Nat) :
    argRefs (l ++ [w]) q = argRefs l q + single w q := by
  rw [argRefs_append, argRefs_cons_obj hw]; simp [argRefs]

/-- What `fix_args` has left to do at `u`, from its start `s`: all of it;
once granted, the block the call's raw token throughout, and: header
stores, the call's references and `f` as at the start; the fixed
arguments' loop, after the slots of `done` (each incremented, shared,
just after its store: the operation left the increment of `w`, its
store made), the call holding `done`'s references more, `f` still the
closure (for an exclusive one, at its header); the new arguments'
stores and the adoption, the call holding the fixed arguments instead
of `f`; nothing, the call holding the fresh closure `r` instead of `f`
and the arguments. -/
def ApplyUnderInv (s : RunState) (f r : Nat) (hdr : ObjHdr) (fn ar : Nat) (fixed args : List Nat)
    (k : Nat) (ps : List ApplyPrim) (u : RunState) : Prop :=
  (k = 0 ∧ ps = fixArgsProg f r (decide (hdr.rc = 1)) fn ar fixed args ∧ u = s) ∨
  ((r, (fixArgsObj fn ar (fixed ++ args)).extent) ∈ u.g.raw ∧
    u.mineTok (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∧
    ((∃ x pre, ApplyStores r (fixArgsObj fn ar (fixed ++ args)).extent (x :: pre) ∧
        ps = x :: (pre ++ fixArgsSlotsProg r (fixArgsObj fn ar (fixed ++ args)).extent
          (!decide (hdr.rc = 1)) 0 fixed ++ fixArgsRest f r (decide (hdr.rc = 1)) fn ar fixed args) ∧
        (∀ q, u.mine q = s.mine q) ∧
        ∃ hdr', u.g.V.heap f = some (hdr', .closure fn ar fixed) ∧ (hdr.rc = 1 → hdr' = hdr)) ∨
    (∃ done ws, fixed = done ++ ws ∧
      (ps = fixArgsSlotsProg r (fixArgsObj fn ar (fixed ++ args)).extent (!decide (hdr.rc = 1))
          done.length ws ++ fixArgsRest f r (decide (hdr.rc = 1)) fn ar fixed args ∨
        ∃ w ws', ws = w :: ws' ∧ hdr.rc ≠ 1 ∧ ¬ IsScalar w ∧
          ps = .inc w :: (fixArgsSlotsProg r (fixArgsObj fn ar (fixed ++ args)).extent
            (!decide (hdr.rc = 1)) (done.length + 1) ws' ++ fixArgsRest f r (decide (hdr.rc = 1)) fn ar fixed args)) ∧
      (∀ q, u.mine q = s.mine q + (if hdr.rc = 1 then 0 else argRefs done q)) ∧
      ∃ hdr', u.g.V.heap f = some (hdr', .closure fn ar fixed) ∧ (hdr.rc = 1 → hdr' = hdr)) ∨
    (∃ pre, ApplyStores r (fixArgsObj fn ar (fixed ++ args)).extent pre ∧
      ps = pre ++ [.adopt r (fixArgsObj fn ar (fixed ++ args))] ∧
      ∀ q, u.mine q = s.mine q + argRefs fixed q - single f q))) ∨
  (ps = [] ∧ ∀ q, u.mine q = s.mine q + single r q - single f q - argRefs args q)

/-- **`fix_args` as one run of the caller's**, among the other threads'
steps its policy `Bi` admits inside it (each keeping the call's block,
its token and its references, and, until the call's release of `f`,
`f`'s closure, `ApplyGapTrace.rawKept`, `ApplyGapTrace.closureKept`):
from a state the
application's run reaches, in which the call holds `f` and the
arguments, each operation's domain at the state it runs at, the grant,
the stores, the increments, the release of `f`'s reference and the
adoption are the call's own steps, to a state at the phase's end, which
the run reaches, the call holding the fresh closure `r` instead of `f`
and the arguments. -/
theorem ApplyPhaseS.underRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {Bi : ApplyStepPolicy} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {f r : Nat} {args : List Nat} {s : RunState} {log : ApplyPhaseLog} {t : ApplySnap}
    {K K' : RunState → Prop} {B : Nat → Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (hr : ApplyReady A Q hf s) (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hph : ApplyPhaseS A E (.under f args r) (s.g.V, s.g.rd) log (.ok t))
    (hE : ∀ ps, ApplyPhaseProg (.under f args r) (s.g.V, s.g.rd) = some ps →
      ApplyPhaseEnv A Ψ Q hf Bi (.under f args r) 0 ps log s K)
    (hD : ∀ ps, ApplyPhaseProg (.under f args r) (s.g.V, s.g.rd) = some ps →
      ApplyPhaseDom A Ψ Q₀ Q hf E Bi (.under f args r) 0 ps s K')
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hB : ∀ q, B q ≤ s.mine q - single f q - argRefs args q)
    (hPk : Packable r) :
    ∃ (c c' : Nat → Nat) (w : RunState),
      GRun (fun c p s s' => OwnStepM A Ψ Q₀ Q hf c p s s' ∧ ∀ q, B q ≤ s'.mine q)
        (OtherStep A Ψ Q hf) c c' s w ∧
      (w.g.V, w.g.rd) = t ∧ ApplyReady A Q hf w ∧
      (∀ q, w.mine q = s.mine q + single r q - single f q - argRefs args q) ∧ K w ∧ K' w ∧
      w.hfTok = s.hfTok ∧ ¬ IsScalar r := by
  obtain ⟨ps, hp, hsteps, -, -⟩ := hph.steps
  have hpe := ApplyPhaseProg.under_eq (args := args) (r := r) (s := (s.g.V, s.g.rd)) ho
  rw [hpe] at hp; cases hp
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  -- `r` is an object address: the grant's
  have hrs : ¬ IsScalar r := by
    cases hsteps with
    | cons hp₁ _ =>
      obtain ⟨hfb, -⟩ := hp₁
      intro hs; have := hfb.2.2.1.2.1; unfold IsScalar at hs; omega
  have hcl := closure_refs_count_eq fn ar fixed
  have hR : ∀ q, (fixArgsObj fn ar (fixed ++ args)).2.refs.count q =
      argRefs fixed q + argRefs args q := fun q => by
    rw [fixArgsObj_refs_count, argRefs_append]
  -- the block's token kept by a store's end
  have hstok : ∀ {p bs e t u}, ApplyPrimPost (.store r (fixArgsObj fn ar (fixed ++ args)).extent p bs) e t u →
      (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∈ e.g.raw →
      e.mineTok (r, (fixArgsObj fn ar (fixed ++ args)).extent) →
      (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∈ u.g.raw ∧
        u.mineTok (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∧ (∀ q, u.mine q = e.mine q) ∧
        u.g.V = t.1 := by
    intro p bs e t u hP hraw hmt
    subst hP
    exact ⟨hraw, ⟨.inl hmt, List.mem_append_left _ hraw⟩, fun _ => rfl, rfl⟩
  obtain ⟨c, c', w, hrun, hw', hrw, ⟨_, hI⟩, hK, hK', hh⟩ :=
    ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .under f args r) (B := B) hQ₀ hM
      (ApplyUnderInv s f r hdr fn ar fixed args)
      (fun k _ _ u g e hk _ hI hre htr => by
        obtain ⟨hd, hl, ht, hi⟩ := hre
        obtain ⟨-, -, -, ht', -, hme, hmte, -⟩ := htr.facts hd hl ht hi
        have hraw : ∀ {u'}, ApplyGapTrace A Ψ Q hf u g u' → u'.g.TokensOK →
            u.mineTok (r, (fixArgsObj fn ar (fixed ++ args)).extent) →
            (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∈ u.g.raw →
            (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∈ u'.g.raw := fun htr' ht'' hmt hr =>
          htr'.rawKept ht'' hmt hr (by
            simp only [fixArgsObj, Obj.extent, miMallocExtent, ↓reduceIte, Layout.miMinBlock,
              Layout.closureObjsOff]; omega)
        rcases hI with ⟨hk0, -⟩ | ⟨hr', hmt, hJ⟩ | ⟨hp, hm⟩
        · exact absurd hk0 hk
        · refine .inr (.inl ⟨hraw htr ht' hmt hr', by rw [hmte]; exact hmt, ?_⟩)
          rcases hJ with ⟨x, pre, hst, hp, hm, hdr', hof, hex⟩ |
              ⟨done, ws, hfx, hjb, hm, hdr', hof, hex⟩ | ⟨pre, hst, hp, hm⟩
          · have hf1' : 1 ≤ u.mine f := by rw [hm]; exact hf1
            obtain ⟨h₂, ho₂, -, he₂⟩ := htr.closureKept hd hf1' hof
            exact .inl ⟨x, pre, hst, hp, fun q => by rw [hme, hm], h₂, ho₂, fun h1 => by
              rw [he₂ (by rw [hex h1]; exact h1), hex h1]⟩
          · have hf1' : 1 ≤ u.mine f := by rw [hm]; split <;> omega
            obtain ⟨h₂, ho₂, -, he₂⟩ := htr.closureKept hd hf1' hof
            exact .inr (.inl ⟨done, ws, hfx, hjb, fun q => by rw [hme, hm], h₂, ho₂, fun h1 => by
              rw [he₂ (by rw [hex h1]; exact h1), hex h1]⟩)
          · exact .inr (.inr ⟨pre, hst, hp, fun q => by rw [hme, hm]⟩)
        · exact .inr (.inr ⟨hp, fun q => by rw [hme, hm]⟩))
      (fun _ p ps e hI _ => by
        rcases hI with ⟨-, hp, -⟩ | ⟨hraw, hmt, ⟨x, pre, hst, hp, -⟩ |
            ⟨done, ws, hfx, hjb, hm, hdr', hof, hex⟩ | ⟨pre, hst, hp, hm⟩⟩ | ⟨hp, -⟩
        rotate_left 2
        rcases hjb with hp | ⟨w, ws', hwe, h1, hws, hp⟩
        rotate_left 1
        subst hwe
        rotate_right 3
        · rw [fixArgsProg_eq] at hp
          simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp; exact hPk
        · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
          obtain ⟨_, _, rfl⟩ := hst p List.mem_cons_self
          exact ⟨hraw, hmt⟩
        · cases ws with
          | nil =>
            simp only [fixArgsSlotsProg, List.nil_append, fixArgsRest, List.cons_append,
              List.cons.injEq] at hp
            obtain ⟨rfl, -⟩ := hp
            by_cases h1 : hdr.rc = 1
            · simp only [h1, decide_true, ↓reduceIte]
              refine ⟨?_, _, hof, by rw [hex h1]; exact h1, trivial⟩
              rw [hm]; simp only [h1, ↓reduceIte]; omega
            · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
              show 1 ≤ e.mine f
              rw [hm]; omega
          | cons w ws =>
            simp only [fixArgsSlotsProg, List.cons_append, List.cons.injEq] at hp
            obtain ⟨rfl, -⟩ := hp
            exact ⟨hraw, hmt⟩
        · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
          refine ⟨f, _, ?_, hof, closure_mem_refs (by rw [hfx]; simp) hws⟩
          rw [hm]; omega
        · cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
            refine ⟨hraw, hmt, rfl, ⟨rfl, rfl⟩, fun q => ?_⟩
            rw [hR, hm]; have := hargs q; omega
          | cons x pre =>
            simp only [List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
            obtain ⟨_, _, rfl⟩ := hst p List.mem_cons_self
            exact ⟨hraw, hmt⟩
        · cases hp)
      (fun _ p ps e t u hI hre hpI _ hP _ => by
        rcases hI with ⟨-, hp, rfl⟩ | ⟨hraw, hmt, ⟨x, pre, hst, hp, hm, hdr₀, hof, hex₀⟩ |
            ⟨done, ws, hfx, hjb, hm, hdr', hof, hex⟩ | ⟨pre, hst, hp, hm⟩⟩ | ⟨hp, -⟩
        rotate_left 2
        rcases hjb with hp | ⟨w, ws', hwe, h1, hws, hp⟩
        rotate_left 1
        subst hwe
        rotate_right 3
        · -- the grant
          rw [fixArgsProg_eq] at hp
          simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨hfb, -, hV, -⟩ := hpI
          subst hP
          have hnot : (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∉ e.g.raw ++ e.g.resv := fun hm => by
            rcases hfb.2.2.2.2.1 _ (hre.2.2.1.2.1 _ hm) with h | h <;> simp at h <;> have := hfb.1 <;>
              omega
          refine .inr (.inl ⟨List.mem_cons_self, ⟨.inr hnot, by simp⟩, .inl ⟨_, _,
            ApplyStores.hdr _ _ _ _ _, rfl, fun _ => rfl, hdr, ?_, fun _ => rfl⟩⟩)
          show t.1.heap f = _; rw [hV]; exact ho
        · -- a header store
          simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨_, _, rfl⟩ := hst p List.mem_cons_self
          obtain ⟨hraw', hmt', hm', hV'⟩ := hstok hP hraw hmt
          obtain ⟨-, -, -, rfl⟩ := hpI
          have hof' : u.g.V.heap f = some (hdr₀, .closure fn ar fixed) := by rw [hV']; exact hof
          cases pre with
          | nil =>
            exact .inr (.inl ⟨hraw', hmt', .inr (.inl ⟨[], fixed, rfl, .inl rfl,
              fun q => by rw [hm', hm]; simp [argRefs], hdr₀, hof', hex₀⟩)⟩)
          | cons y pre =>
            exact .inr (.inl ⟨hraw', hmt', .inl ⟨y, pre, hst.tail, rfl, fun q => by rw [hm', hm],
              hdr₀, hof', hex₀⟩⟩)
        · cases ws with
          | nil =>
            -- the release of `f`'s reference
            simp only [fixArgsSlotsProg, List.nil_append, fixArgsRest, List.cons_append,
              List.cons.injEq] at hp
            obtain ⟨hp₁, rfl⟩ := hp
            simp only [List.append_nil] at hfx; subst hfx
            by_cases h1 : hdr.rc = 1
            · simp only [h1, decide_true, ↓reduceIte] at hp₁; subst hp₁
              obtain ⟨o, ho', rfl⟩ := hP
              rw [hof] at ho'; cases ho'
              refine .inr (.inl ⟨hraw, hmt, .inr (.inr ⟨_, ApplyStores.slots _ _ _ _, rfl,
                fun q => ?_⟩)⟩)
              simp only; rw [hm, hcl]; simp [h1]
            · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hp₁; subst hp₁
              obtain ⟨L₂, -, rfl⟩ := hP
              refine .inr (.inl ⟨hraw, hmt, .inr (.inr ⟨_, ApplyStores.slots _ _ _ _, rfl,
                fun q => ?_⟩)⟩)
              simp only; rw [hm]; simp [h1]
          | cons w ws =>
            -- a fixed argument's store
            simp only [fixArgsSlotsProg, List.cons_append, List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            obtain ⟨hraw', hmt', hm', hV'⟩ := hstok hP hraw hmt
            obtain ⟨-, -, -, rfl⟩ := hpI
            have hof' : u.g.V.heap f = some (hdr', .closure fn ar fixed) := by rw [hV']; exact hof
            by_cases hinc : hdr.rc ≠ 1 ∧ ¬ IsScalar w
            · have hb : ((!decide (hdr.rc = 1)) = true ∧ ¬ IsScalar w) := by simpa using hinc
              rw [iteT hb, List.singleton_append]
              exact .inr (.inl ⟨hraw', hmt', .inr (.inl ⟨done, w :: ws, hfx,
                .inr ⟨w, ws, rfl, hinc.1, hinc.2, rfl⟩, fun q => by rw [hm', hm], hdr', hof', hex⟩)⟩)
            · have hb : ¬ ((!decide (hdr.rc = 1)) = true ∧ ¬ IsScalar w) := by simpa using hinc
              rw [iteF hb, List.nil_append]
              refine .inr (.inl ⟨hraw', hmt', .inr (.inl ⟨done ++ [w], ws, by rw [hfx]; simp,
                .inl (by simp), fun q => ?_, hdr', hof', hex⟩)⟩)
              rw [hm', hm]
              by_cases h1 : hdr.rc = 1
              · simp [h1]
              · have hsw : IsScalar w := by simp only [not_and, Classical.not_not] at hinc; exact hinc h1
                simp only [h1, ↓reduceIte, argRefs_snoc_scalar hsw]
        · -- an increment
          simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
          subst hP
          obtain ⟨o, ho₁, hV, -, -⟩ := hpI
          have hb := setRc_body e.g.V.heap w (incRefN o.1.rc 1) f
          rw [hof] at hb
          obtain ⟨⟨hdr'', b⟩, hb', eb⟩ := Option.map_eq_some_iff.mp hb
          simp only at eb; subst eb
          refine .inr (.inl ⟨hraw, hmt, .inr (.inl ⟨done ++ [w], ws', by rw [hfx]; simp,
            .inl (by simp), fun q => ?_, hdr'', ?_, fun h => absurd h h1⟩)⟩)
          · simp only; rw [hm, iteF h1, iteF h1, argRefs_snoc_obj hws]; omega
          · show t.1.heap f = _; rw [hV]; exact hb'
        · cases pre with
          | nil =>
            -- the adoption
            simp only [List.nil_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
            subst hP
            refine .inr (.inr ⟨rfl, fun q => ?_⟩)
            simp only; rw [hR, hm]; have := hargs q; omega
          | cons x pre =>
            -- a new argument's store
            simp only [List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
            obtain ⟨_, _, rfl⟩ := hst p List.mem_cons_self
            obtain ⟨hraw', hmt', hm', -⟩ := hstok hP hraw hmt
            exact .inr (.inl ⟨hraw', hmt', .inr (.inr ⟨pre, hst.tail, rfl, fun q => by rw [hm', hm]⟩)⟩)
        · cases hp)
      (fun _ ps u hI q => by
        have := hB q; have := hargs q
        rcases hI with ⟨-, -, rfl⟩ | ⟨-, -, ⟨-, -, -, -, hm, -⟩ | ⟨done, ws, -, -, hm, -⟩ |
            ⟨-, -, -, hm⟩⟩ | ⟨-, hm⟩
        · omega
        · rw [hm]; omega
        · rw [hm]; split <;> omega
        · rw [hm]; omega
        · rw [hm]; omega)
      hsteps 0 s K K' rfl (.inl ⟨rfl, rfl, rfl⟩) hr (hE _ hpe) (hD _ hpe)
  refine ⟨c, c', w, hrun, hw', hrw, fun q => ?_, hK, hK', hh, hrs⟩
  rcases hI with ⟨-, h, -⟩ | ⟨-, -, hJ⟩ | ⟨-, hm⟩
  · rw [fixArgsProg_eq] at h; cases h
  · exfalso
    rcases hJ with ⟨_, _, _, h, _⟩ | ⟨_, _, _, hjb, _⟩ | ⟨_, _, h, _⟩
    · have := congrArg List.length h; simp at this
    · rcases hjb with h | ⟨_, _, _, _, _, h⟩
      · have := congrArg List.length h; simp [fixArgsRest] at this
      · have := congrArg List.length h; simp at this
    · have := congrArg List.length h; simp at this
  · exact hm q

/-! ## `OverCall` -/

/-- What `apply_oversat`'s increments of a shared closure's captures have
left to do at `u`, from a state at which the call held `m₀`: the
increments of the captures `ws` not yet incremented (after `done`), `f`
still the closure, and each protected capture incremented at a count at
most 0 (a count not single-threaded, which the drop after the call does
not change). -/
def ApplyOverIncInv (Q₀ : Nat → Prop) (f fn ar : Nat) (fixed : List Nat) (m₀ : Nat → Nat)
    (ps : List ApplyPrim) (u : RunState) : Prop :=
  ∃ done ws, (ObjBody.closure fn ar fixed).refs = done ++ ws ∧ ps = ws.map .inc ∧
    (∀ q, u.mine q = m₀ q + done.count q) ∧ (∃ hdr, u.g.V.heap f = some (hdr, .closure fn ar fixed)) ∧
    ∀ y ∈ done, Q₀ y → ∀ o, u.g.V.heap y = some o → o.1.rc ≤ 0

/-- **`OverCall` as one run of the caller's**, other threads' steps
inside it wherever the policy `Bi` admits them: through
`lean_apply_m` the release (`ApplyPhaseS.releaseRun`), through
`apply_oversat` an exclusive `f` retired, its block the call's token, a
shared one's captures incremented, each protected one at a count at most
0 at the end, `f` still the closure; to a state at the phase's end,
which the run reaches, the call holding the fixed arguments and, but
through `lean_apply_m` or for an exclusive `f`, `f`. -/
theorem ApplyPhaseS.overRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {Bi : ApplyStepPolicy} (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    {f : Nat} {d : ApplyTarget} {m : ApplySaved} {s : RunState} {log : ApplyPhaseLog} {t : ApplySnap}
    {K K' : RunState → Prop} {B : Nat → Nat}
    (hr : ApplyReady A Q hf s) (ho : s.g.V.heap f = some (m.hdr, .closure d.fn d.ar d.fixed))
    (hph : ApplyPhaseS A E (.over f d m) (s.g.V, s.g.rd) log (.ok t))
    (hE : ∀ ps, ApplyPhaseProg (.over f d m) (s.g.V, s.g.rd) = some ps →
      ApplyPhaseEnv A Ψ Q hf Bi (.over f d m) 0 ps log s K)
    (hD : ∀ ps, ApplyPhaseProg (.over f d m) (s.g.V, s.g.rd) = some ps →
      ApplyPhaseDom A Ψ Q₀ Q hf E Bi (.over f d m) 0 ps s K')
    (hf1 : 1 ≤ s.mine f) (hB : ∀ q, B q ≤ s.mine q - single f q) :
    ∃ (c c' : Nat → Nat) (w : RunState),
      GRun (fun c p s s' => OwnStepM A Ψ Q₀ Q hf c p s s' ∧ ∀ q, B q ≤ s'.mine q)
        (OtherStep A Ψ Q hf) c c' s w ∧
      (w.g.V, w.g.rd) = t ∧ m.bytes = t.2 ∧ ApplyReady A Q hf w ∧
      (∀ q, w.mine q = s.mine q + argRefs d.fixed q -
        (if m.rf = true ∨ m.hdr.rc = 1 then single f q else 0)) ∧
      (m.rf = false → m.hdr.rc = 1 → w.mineTok (f, m.n)) ∧
      (m.rf = false → m.hdr.rc ≠ 1 → (∃ h', w.g.V.heap f = some (h', .closure d.fn d.ar d.fixed)) ∧
        ∀ y ∈ (ObjBody.closure d.fn d.ar d.fixed).refs, Q₀ y → ∀ o, w.g.V.heap y = some o → o.1.rc ≤ 0) ∧
      K w ∧ K' w ∧ w.hfTok = s.hfTok := by
  obtain ⟨ps, hp, hsteps, hbytes, -⟩ := hph.steps
  have hbt := hbytes f d m rfl
  have hcl := closure_refs_count_eq d.fn d.ar d.fixed
  cases hrf : m.rf with
  | true =>
    simp only [ApplyPhaseProg, hrf, ↓reduceIte, Option.some.injEq] at hp
    subst hp
    have hp' : ApplyPhaseProg (.over f d m) (s.g.V, s.g.rd) =
        some (ApplyReleaseProg f (m.hdr, .closure d.fn d.ar d.fixed)) := by
      simp [ApplyPhaseProg, hrf]
    obtain ⟨c, c', w, hrun, hw', hrw, hm, hK, hK', hh⟩ :=
      ApplyPhaseS.releaseRun (Ψ := Ψ) hQ₀ hM hr ho hsteps (hE _ hp') (hD _ hp') hf1 hB
    exact ⟨c, c', w, hrun, hw', hbt, hrw, fun q => by rw [hm]; simp, (fun h => by cases h),
      (fun h => by cases h), hK, hK', hh⟩
  | false =>
    by_cases h1 : m.hdr.rc = 1
    · simp only [ApplyPhaseProg, hrf, h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hp' : ApplyPhaseProg (.over f d m) (s.g.V, s.g.rd) = some [.retire f m.n] := by
        simp [ApplyPhaseProg, hrf, h1]
      let I : Nat → List ApplyPrim → RunState → Prop := fun k ps u =>
        (k = 0 ∧ ps = [.retire f m.n] ∧ u = s) ∨
        (ps = [] ∧ (∀ q, u.mine q = s.mine q + argRefs d.fixed q - single f q) ∧ u.mineTok (f, m.n))
      obtain ⟨c, c', w, hrun, hw', hrw, ⟨_, hI⟩, hK, hK', hh⟩ :=
        ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .over f d m) (B := B) hQ₀ hM I
          (fun _ _ _ _ _ _ hk _ hI _ _ => by
            rcases hI with ⟨hk0, -⟩ | ⟨hp, -⟩
            · exact absurd hk0 hk
            · cases hp)
          (fun _ p ps e hI _ => by
            rcases hI with ⟨-, hp, rfl⟩ | ⟨hp, -⟩
            · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
              exact ⟨hf1, _, ho, h1⟩
            · cases hp)
          (fun _ p ps e t u hI hre hpI _ hP _ => by
            rcases hI with ⟨-, hp, rfl⟩ | ⟨hp, -⟩
            · simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
              obtain ⟨hb, ⟨o', ho', hn⟩, -⟩ := hpI
              rw [ho] at ho'; cases ho'
              obtain ⟨o, ho'', rfl⟩ := hP
              rw [ho] at ho''; cases ho''
              have hnp := (AllocView.LaidOff.retire hre.2.1 ho (hn ▸ hb)).2
              refine .inr ⟨rfl, fun q => by simp only; rw [hcl], ?_, by simp⟩
              exact .inr fun hm => hnp (by rw [← hn]; exact hre.2.2.1.2.1 _ hm)
            · cases hp)
          (fun _ ps u hI q => by
            have := hB q
            rcases hI with ⟨-, -, rfl⟩ | ⟨-, hm, -⟩
            · omega
            · rw [hm]; omega)
          hsteps 0 s K K' rfl (.inl ⟨rfl, rfl, rfl⟩) hr (hE _ hp') (hD _ hp')
      rcases hI with ⟨-, h, -⟩ | ⟨-, hm, hmt⟩
      · cases h
      exact ⟨c, c', w, hrun, hw', hbt, hrw, fun q => by rw [hm]; simp [h1], fun _ _ => hmt,
        fun _ h => absurd h1 h, hK, hK', hh⟩
    · simp only [ApplyPhaseProg, hrf, h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hp' : ApplyPhaseProg (.over f d m) (s.g.V, s.g.rd) =
          some ((ObjBody.closure d.fn d.ar d.fixed).refs.map .inc) := by
        simp [ApplyPhaseProg, hrf, h1]
      obtain ⟨c, c', w, hrun, hw', hrw, ⟨_, done, ws, hrefs, hps, hm, hof, hQy⟩, hK, hK', hh⟩ :=
        ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .over f d m) (B := B) hQ₀ hM
          (fun _ => ApplyOverIncInv Q₀ f d.fn d.ar d.fixed s.mine)
          (fun _ _ _ u _ _ _ _ hI hre htr => by
            obtain ⟨hd, hl, ht, hi⟩ := hre
            obtain ⟨-, -, -, -, -, hme, -⟩ := htr.facts hd hl ht hi
            obtain ⟨done, ws, hrefs, hp, hm, ⟨hdr', hof⟩, hQy⟩ := hI
            obtain ⟨h₂, ho₂, -⟩ := htr.closureKept hd (by rw [hm]; omega) hof
            exact ⟨done, ws, hrefs, hp, fun q => by rw [hme, hm], ⟨h₂, ho₂⟩,
              fun y hy hq => htr.nonpos_kept hd (by
                have := List.count_pos_iff.mpr hy; rw [hm]; omega) (hQy y hy hq)⟩)
          (fun _ p ps e hI _ => by
            obtain ⟨done, ws, hrefs, hp, hm, ⟨hdr', hof⟩, -⟩ := hI
            cases ws with
            | nil => cases hp
            | cons w ws =>
              simp only [List.map_cons, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
              exact ⟨f, _, by rw [hm]; omega, hof, by rw [hrefs]; simp⟩)
          (fun _ p ps e t u hI hre hpI hdom hP _ => by
            obtain ⟨done, ws, hrefs, hp, hm, ⟨hdr', hof⟩, hQy⟩ := hI
            cases ws with
            | nil => cases hp
            | cons w ws =>
              simp only [List.map_cons, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
              subst hP
              obtain ⟨o, ho₁, hV, -, -⟩ := hpI
              have hwr : w ∈ (hdr', ObjBody.closure d.fn d.ar d.fixed).2.refs := by
                show w ∈ (ObjBody.closure d.fn d.ar d.fixed).refs; rw [hrefs]; simp
              obtain ⟨-, ⟨o₁, ho₁', -, hrg, -⟩, -⟩ :=
                hre.1.incDomain hre.2.1 (by rw [hm]; omega) hof hwr
              have hheap : ∀ y, t.1.heap y = e.g.V.heap.setRc w (incRefN o.1.rc 1) y := fun y => by
                rw [hV]
              have hb := setRc_body e.g.V.heap w (incRefN o.1.rc 1) f
              rw [hof] at hb
              obtain ⟨⟨hdr'', b⟩, hb', eb⟩ := Option.map_eq_some_iff.mp hb
              simp only at eb; subst eb
              refine ⟨done ++ [w], ws, by rw [hrefs]; simp, rfl, fun q => ?_, ⟨hdr'', ?_⟩,
                fun y hy hq oy hoy => ?_⟩
              · simp only; rw [hm, List.count_append]
                simp only [single, List.count_cons, List.count_nil, beq_iff_eq]
                by_cases e' : q = w <;> simp [e', eq_comm] <;> omega
              · show t.1.heap f = _; rw [hheap]; exact hb'
              · have hoy' : t.1.heap y = some oy := hoy
                rw [hheap, LeanHeap.setRc_apply] at hoy'
                split at hoy'
                · rename_i ey; subst ey
                  rw [ho₁] at hoy'
                  simp only [Option.map_some, Option.some.injEq] at hoy'; subst hoy'
                  rw [ho₁'] at ho₁; cases ho₁
                  exact incRefN_one_nonpos hrg (hdom hq o ho₁')
                · simp only [List.mem_append, List.mem_singleton] at hy
                  rcases hy with hy | hy
                  · exact hQy y hy hq oy hoy'
                  · contradiction)
          (fun _ ps u hI q => by
            obtain ⟨done, ws, -, -, hm, -⟩ := hI
            have := hB q; rw [hm]; omega)
          hsteps 0 s K K' rfl ⟨[], _, rfl, rfl, fun _ => by simp, ⟨_, ho⟩, fun _ h => by cases h⟩ hr
          (hE _ hp') (hD _ hp')
      cases ws with
      | cons => cases hps
      | nil =>
        rw [List.append_nil] at hrefs
        refine ⟨c, c', w, hrun, hw', hbt, hrw, fun q => ?_, fun _ h => absurd h h1,
          fun _ _ => ⟨hof, fun y hy => hQy y (hrefs ▸ hy)⟩, hK, hK', hh⟩
        rw [hm, ← hrefs, hcl]; simp [h1]

/-! ## `OverReturn` -/

/-- **`OverReturn`'s phase is its batch**: at most one operation and no
other threads' step before it (the steps after the code are the
`cleanup` boundary's), so the phase from `s` to `t` is `OverReturn`. -/
theorem ApplyPhaseS.cleanup_overReturn {E : RuntimeEnv A} {f : Nat} {m : ApplySaved}
    {s t : ApplySnap} {log : ApplyPhaseLog} (h : ApplyPhaseS A E (.cleanup f m) s log (.ok t)) :
    OverReturn m.rf f m.hdr m.n m.bytes s.1 s.2 t.1 t.2 := by
  obtain ⟨ps, hp, hsteps, -, hhd⟩ := h.steps
  simp only [ApplyPhaseProg, Option.some.injEq] at hp
  subst hp
  unfold OverReturn
  cases hrf : m.rf with
  | true =>
    simp only [hrf, ↓reduceIte] at hsteps ⊢
    cases hsteps; exact ⟨rfl, rfl⟩
  | false =>
    simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hsteps ⊢
    by_cases h1 : m.hdr.rc = 1
    · rw [iteT h1] at hsteps ⊢
      cases hsteps with
      | cons hp₁ hr =>
        cases hr
        have hg := hhd _ rfl
        simp only at hg; subst hg
        exact hp₁
    · rw [iteF h1] at hsteps ⊢
      cases hsteps with
      | cons hp₁ hr =>
        cases hr
        have hg := hhd _ rfl
        simp only at hg; subst hg
        exact hp₁

/-! ## The decision of a phase, read again -/

/-- **A release's decision is the same at every read**: from a state of
the discipline at which the call holds a closure `f`, along other
threads' steps and own steps that keep `f`'s heap entry and the call's
holding of it (`fix_args`'s grant and private stores before its
release), `f` is still that closure, exclusive (count `1`) exactly when
it was: an unshared `f` the call holds is kept whole
(`OtherStep.held_kept`); a shared one stays shared
(`EnvStep.shared_fwd`), its count never `1`. So `ApplyPhaseProg`'s
decision, at the phase's start, is the runtime's at its own read. -/
theorem ApplyPhaseProg.decision_stable {Q : Nat → Prop} {hf c p : Nat → Nat}
    {own : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {s t : RunState} {f : Nat}
    (h : GRun own (OtherStep A Ψ Q hf) c p s t)
    (hown : ∀ c p u u', own c p u u' → Discipline Q hf u → 1 ≤ u.mine f →
      Discipline Q hf u' ∧ u'.g.V.heap f = u.g.V.heap f ∧ 1 ≤ u'.mine f)
    (hd : Discipline Q hf s) (hx : 1 ≤ s.mine f) {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed)) :
    ∃ hdr', t.g.V.heap f = some (hdr', .closure fn ar fixed) ∧ (hdr'.rc = 1 ↔ hdr.rc = 1) := by
  induction h generalizing hdr with
  | done => exact ⟨hdr, ho, Iff.rfl⟩
  | own hs _ ih =>
    obtain ⟨hd₁, he, hx₁⟩ := hown _ _ _ _ hs hd hx
    exact ih hd₁ hx₁ (by rw [he]; exact ho)
  | env hs _ ih =>
    obtain ⟨h₁, ho₁⟩ := hs.closureKept hd hx ho
    have hiff : h₁.rc = 1 ↔ hdr.rc = 1 := by
      by_cases hu : isUnshared hdr.rc = true
      · have e := (hs.held_kept ho hu (by omega)).1
        rw [e] at ho₁; cases ho₁; exact Iff.rfl
      · have hu' := hs.step.shared_fwd ho ho₁ (by simpa using hu)
        simp only [isUnshared, Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu hu'
        omega
    obtain ⟨h₂, ho₂, hiff₂⟩ := ih (hs.discipline hd).2.1 (by rw [hs.mine_eq]; exact hx) ho₁
    exact ⟨h₂, ho₂, hiff₂.trans hiff⟩

end LeanObjectModel
