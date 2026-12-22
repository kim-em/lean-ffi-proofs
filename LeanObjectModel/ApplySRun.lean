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
(`ApplyPhaseS.releaseRun`), and, with no other threads' step inside,
`fix_args` (`ApplyPhaseS.underRun`) and `OverCall`
(`ApplyPhaseS.overRun`).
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
  obtain ⟨c, c', w, hrun, hw', hrw, ⟨rest, -, hps, hm⟩, hK, hK', hh⟩ :=
    ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .scalar args) (B := B) hQ₀ hM I
      (fun k p ps u g e _ _ hI hr htr => by
        obtain ⟨rest, hsuf, hps, hm⟩ := hI
        obtain ⟨hd, hl, ht, hi⟩ := hr
        have hme := (htr.facts hd hl ht hi).2.2.2.2.2.1
        exact ⟨rest, hsuf, hps, fun q => by rw [hme]; exact hm q⟩)
      (fun p ps e hI _ => by
        obtain ⟨rest, -, hps, hm⟩ := hI
        obtain ⟨w, ws, hpw, rfl, hmap⟩ := List.map_eq_cons_iff.mp hps.symm
        obtain ⟨l₁, l₂, rfl, -, hws, -⟩ := List.filter_eq_cons_iff.mp hpw
        show 1 ≤ e.mine w
        have h1 := hm w; have h2 := hw w
        have h3 : 0 < argRefs (l₁ ++ w :: l₂) w := argRefs_pos (by simp) (by simpa using hws)
        omega)
      (fun p ps e t u hI _ _ _ hP _ => by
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
      (fun ps u hI q => by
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
  obtain ⟨c, c', w, hrun, hw', hrw, hI, hK, hK', hh⟩ :=
    ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := op) (B := B) hQ₀ hM
      (ApplyRelInv f fn ar fixed s.mine)
      (fun _ _ _ u _ _ _ _ hI hr htr => by
        obtain ⟨hd, hl, ht, hi⟩ := hr
        obtain ⟨⟨c₁, p₁, hr₁⟩, -, -, -, -, hme, -⟩ := htr.facts hd hl ht hi
        exact hI.gap hf1 hd hr₁ hme)
      (fun _ _ _ hI _ => hI.ctx hf1)
      (fun _ _ _ _ _ hI _ hp _ hP _ => hI.post hp hP)
      (fun ps u hI q => by
        have := hB q
        rcases hI with ⟨-, hm, -⟩ | ⟨done, ws, -, -, hm, -⟩ | ⟨-, hm⟩ <;> rw [hm q] <;> omega)
      hsteps 0 s K K' rfl (ApplyRelInv.start ho fun _ => rfl) hr hE hD
  refine ⟨c, c', w, hrun, hw', hrw, fun q => ?_, hK, hK', hh⟩
  rcases hI with ⟨h, -⟩ | ⟨done, ws, -, h, -⟩ | ⟨-, hm⟩
  · cases h
  · cases ws <;> simp at h
  · rw [hm q, closure_refs_count_eq]

/-! ## `fix_args` -/

/-- The stores of `fix_args`'s new arguments and the adoption, after the
release. -/
def fixArgsTail (r fn ar : Nat) (fixed args : List Nat) : List ApplyPrim :=
  [.init r (fixArgsObj fn ar (fixed ++ args)).extent (r + Layout.closureObjsOff + 8 * fixed.length)
      (8 * args.length),
    .adopt r (fixArgsObj fn ar (fixed ++ args))]

/-- `fix_args`'s operations, from the closure `f` read as `(hdr, closure fn ar fixed)`. -/
theorem ApplyPhaseProg.under_eq {f r : Nat} {args : List Nat} {s : ApplySnap} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} (ho : s.1.heap f = some (hdr, .closure fn ar fixed)) :
    ApplyPhaseProg (.under f args r) s = some
      (.alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
        .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
        (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args)) := by
  simp [ApplyPhaseProg, ho, fixArgsTail]

/-- What `fix_args` has left to do at `u`, from its start `s`: all of it;
the stores of the header and fixed arguments, the block granted; the
release (`ApplyRelInv`) and the rest; the adoption, the new arguments
stored; nothing, the call holding the closure instead of `f` and the
arguments. Throughout, once granted, the block is the call's raw token. -/
def ApplyUnderInv (s : RunState) (f r : Nat) (hdr : ObjHdr) (fn ar : Nat) (fixed args : List Nat)
    (ps : List ApplyPrim) (u : RunState) : Prop :=
  (ps = .alloc r (fixArgsObj fn ar (fixed ++ args)).extent ::
      .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
      (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args) ∧ u = s) ∨
  ((r, (fixArgsObj fn ar (fixed ++ args)).extent) ∈ u.g.raw ∧
    u.mineTok (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∧
    ((ps = .init r (fixArgsObj fn ar (fixed ++ args)).extent r (Layout.closureObjsOff + 8 * fixed.length) ::
        (ApplyReleaseProg f (hdr, .closure fn ar fixed) ++ fixArgsTail r fn ar fixed args) ∧
      (∀ q, u.mine q = s.mine q) ∧ u.g.V.heap f = some (hdr, .closure fn ar fixed)) ∨
    (∃ rps, ps = rps ++ fixArgsTail r fn ar fixed args ∧ ApplyRelInv f fn ar fixed s.mine rps u) ∨
    (ps = [.adopt r (fixArgsObj fn ar (fixed ++ args))] ∧
      ∀ q, u.mine q = s.mine q + argRefs fixed q - single f q))) ∨
  (ps = [] ∧ ∀ q, u.mine q = s.mine q + single r q - single f q - argRefs args q)

/-- The release's operations keep the token lists and the call's tokens. -/
theorem ApplyRelInv.post_tok {f fn ar : Nat} {fixed : List Nat} {m₀ : Nat → Nat}
    {p : ApplyPrim} {ps : List ApplyPrim} {e u : RunState} {t : ApplySnap}
    (h : ApplyRelInv f fn ar fixed m₀ (p :: ps) e) (hP : ApplyPrimPost p e t u) :
    u.g.raw = e.g.raw ∧ u.g.resv = e.g.resv ∧ u.mineTok = e.mineTok := by
  rcases h with ⟨hp, -⟩ | ⟨done, ws, -, hp, -⟩ | ⟨h, -⟩
  · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
    obtain ⟨o, -, rfl⟩ := hP; exact ⟨rfl, rfl, rfl⟩
  · cases ws with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
      obtain ⟨L₂, -, rfl⟩ := hP; exact ⟨rfl, rfl, rfl⟩
    | cons w ws =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
      subst hP; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- No operation of a release is a store or an adoption. -/
theorem ApplyReleaseProg.not_tail {f : Nat} {o : Obj} {r n q m : Nat} {R : Obj} :
    ApplyPrim.init r n q m ∉ ApplyReleaseProg f o ∧ ApplyPrim.adopt r R ∉ ApplyReleaseProg f o := by
  unfold ApplyReleaseProg; split <;> simp

theorem ApplyRelInv.not_tail {f fn ar : Nat} {fixed : List Nat} {m₀ : Nat → Nat}
    {ps : List ApplyPrim} {u : RunState} (h : ApplyRelInv f fn ar fixed m₀ ps u) {r n q m : Nat} :
    ApplyPrim.init r n q m ∉ ps := by
  rcases h with ⟨rfl, -⟩ | ⟨done, ws, -, rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-- **`fix_args` as one run of the caller's**, with no other threads'
step inside it (the policy `Bi` admits none there): from a state the
application's run reaches, in which the call holds `f` and the
arguments, each operation's domain at the state it runs at, the grant,
the stores, the release and the adoption are the call's own steps, to a
state at the phase's end, which the run reaches, the call holding the
fresh closure `r` instead of `f` and the arguments. -/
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
    (hnog : ∀ k g, Bi (.under f args r) k g → g = []) (hPk : Packable r) :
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
  obtain ⟨c, c', w, hrun, hw', hrw, hI, hK, hK', hh⟩ :=
    ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .under f args r) (B := B) hQ₀ hM
      (ApplyUnderInv s f r hdr fn ar fixed args)
      (fun k _ _ u g e _ hB' hI _ htr => by
        obtain rfl := hnog k g hB'
        cases htr; exact hI)
      (fun p ps e hI _ => by
        rcases hI with ⟨hp, -⟩ | ⟨hraw, hmt, ⟨hp, -⟩ | ⟨rps, hp, hrel⟩ | ⟨hp, hm⟩⟩ | ⟨hp, -⟩
        · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp; exact hPk
        · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp; exact ⟨hraw, hmt⟩
        · cases rps with
          | nil =>
            simp only [List.nil_append, fixArgsTail, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
            exact ⟨hraw, hmt⟩
          | cons p' rps =>
            simp only [List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
            exact hrel.ctx hf1
        · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
          refine ⟨hraw, hmt, rfl, ⟨rfl, rfl⟩, fun q => ?_⟩
          rw [hR, hm]; have := hargs q; omega
        · cases hp)
      (fun p ps e t u hI hre hpI _ hP _ => by
        rcases hI with ⟨hp, rfl⟩ | ⟨hraw, hmt, ⟨hp, hm, hof⟩ | ⟨rps, hp, hrel⟩ | ⟨hp, hm⟩⟩ | ⟨hp, -⟩
        · -- the grant
          simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨hfb, -, hV, -⟩ := hpI
          subst hP
          have hnot : (r, (fixArgsObj fn ar (fixed ++ args)).extent) ∉ e.g.raw ++ e.g.resv := fun hm => by
            rcases hfb.2.2.2.2.1 _ (hre.2.2.1.2.1 _ hm) with h | h <;> simp at h <;> have := hfb.1 <;>
              omega
          refine .inr (.inl ⟨List.mem_cons_self, ⟨.inr hnot, by simp⟩, .inl ⟨rfl, fun _ => rfl, ?_⟩⟩)
          show t.1.heap f = _; rw [hV]; exact ho
        · -- the header's and fixed arguments' stores
          simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨-, -, -, hV, -⟩ := hpI
          subst hP
          refine .inr (.inl ⟨hraw, ⟨.inl hmt, List.mem_append_left _ hraw⟩, .inr (.inl ⟨_, rfl, ?_⟩)⟩)
          exact ApplyRelInv.start (by show t.1.heap f = _; rw [hV]; exact hof) hm
        · cases rps with
          | nil =>
            -- the new arguments' stores
            simp only [List.nil_append, fixArgsTail, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
            subst hP
            rcases hrel with ⟨h, -⟩ | ⟨done, ws, -, h, -⟩ | ⟨-, hm⟩
            · cases h
            · cases ws <;> simp at h
            · refine .inr (.inl ⟨hraw, ⟨.inl hmt, List.mem_append_left _ hraw⟩, .inr (.inr ⟨rfl,
                fun q => ?_⟩)⟩)
              simp only; rw [hm, hcl]
          | cons p' rps =>
            simp only [List.cons_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
            obtain ⟨hraw', -, hmt'⟩ := hrel.post_tok hP
            exact .inr (.inl ⟨by rw [hraw']; exact hraw, by rw [hmt']; exact hmt,
              .inr (.inl ⟨rps, rfl, hrel.post hpI hP⟩)⟩)
        · -- the adoption
          simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
          subst hP
          refine .inr (.inr ⟨rfl, fun q => ?_⟩)
          simp only; rw [hR, hm]; have := hargs q; omega
        · cases hp)
      (fun ps u hI q => by
        have := hB q; have := hargs q
        rcases hI with ⟨-, rfl⟩ | ⟨-, -, ⟨-, hm, -⟩ | ⟨rps, -, hrel⟩ | ⟨-, hm⟩⟩ | ⟨-, hm⟩
        · omega
        · rw [hm]; omega
        · rcases hrel with ⟨-, hm, -⟩ | ⟨done, ws, -, -, hm, -⟩ | ⟨-, hm⟩ <;> rw [hm q] <;> omega
        · rw [hm]; omega
        · rw [hm]; omega)
      hsteps 0 s K K' rfl (.inl ⟨rfl, rfl⟩) hr (hE _ hpe) (hD _ hpe)
  refine ⟨c, c', w, hrun, hw', hrw, fun q => ?_, hK, hK', hh, hrs⟩
  rcases hI with ⟨h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨rps, h, -⟩ | ⟨h, -⟩⟩ | ⟨-, hm⟩
  · cases h
  · cases h
  · cases rps <;> simp [fixArgsTail] at h
  · cases h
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

/-- **`OverCall` as one run of the caller's**, with no other threads'
step inside it (the policy `Bi` admits none there): through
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
    (hf1 : 1 ≤ s.mine f) (hB : ∀ q, B q ≤ s.mine q - single f q)
    (hnog : ∀ k g, Bi (.over f d m) k g → g = []) :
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
      let I : List ApplyPrim → RunState → Prop := fun ps u =>
        (ps = [.retire f m.n] ∧ u = s) ∨
        (ps = [] ∧ (∀ q, u.mine q = s.mine q + argRefs d.fixed q - single f q) ∧ u.mineTok (f, m.n))
      obtain ⟨c, c', w, hrun, hw', hrw, hI, hK, hK', hh⟩ :=
        ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .over f d m) (B := B) hQ₀ hM I
          (fun k _ _ u g e _ hB' hI _ htr => by
            obtain rfl := hnog k g hB'
            cases htr; exact hI)
          (fun p ps e hI _ => by
            rcases hI with ⟨hp, rfl⟩ | ⟨hp, -⟩
            · simp only [List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
              exact ⟨hf1, _, ho, h1⟩
            · cases hp)
          (fun p ps e t u hI hre hpI _ hP _ => by
            rcases hI with ⟨hp, rfl⟩ | ⟨hp, -⟩
            · simp only [List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
              obtain ⟨hb, ⟨o', ho', hn⟩, -⟩ := hpI
              rw [ho] at ho'; cases ho'
              obtain ⟨o, ho'', rfl⟩ := hP
              rw [ho] at ho''; cases ho''
              have hnp := (AllocView.LaidOff.retire hre.2.1 ho (hn ▸ hb)).2
              refine .inr ⟨rfl, fun q => by simp only; rw [hcl], ?_, by simp⟩
              exact .inr fun hm => hnp (by rw [← hn]; exact hre.2.2.1.2.1 _ hm)
            · cases hp)
          (fun ps u hI q => by
            have := hB q
            rcases hI with ⟨-, rfl⟩ | ⟨-, hm, -⟩
            · omega
            · rw [hm]; omega)
          hsteps 0 s K K' rfl (.inl ⟨rfl, rfl⟩) hr (hE _ hp') (hD _ hp')
      rcases hI with ⟨h, -⟩ | ⟨-, hm, hmt⟩
      · cases h
      exact ⟨c, c', w, hrun, hw', hbt, hrw, fun q => by rw [hm]; simp [h1], fun _ _ => hmt,
        fun _ h => absurd h1 h, hK, hK', hh⟩
    · simp only [ApplyPhaseProg, hrf, h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hp' : ApplyPhaseProg (.over f d m) (s.g.V, s.g.rd) =
          some ((ObjBody.closure d.fn d.ar d.fixed).refs.map .inc) := by
        simp [ApplyPhaseProg, hrf, h1]
      obtain ⟨c, c', w, hrun, hw', hrw, ⟨done, ws, hrefs, hps, hm, hof, hQy⟩, hK, hK', hh⟩ :=
        ApplyPhase.walk (Ψ := Ψ) (Bi := Bi) (op := .over f d m) (B := B) hQ₀ hM
          (ApplyOverIncInv Q₀ f d.fn d.ar d.fixed s.mine)
          (fun k _ _ u g e _ hB' hI _ htr => by
            obtain rfl := hnog k g hB'
            cases htr; exact hI)
          (fun p ps e hI _ => by
            obtain ⟨done, ws, hrefs, hp, hm, ⟨hdr', hof⟩, -⟩ := hI
            cases ws with
            | nil => cases hp
            | cons w ws =>
              simp only [List.map_cons, List.cons.injEq] at hp; obtain ⟨rfl, -⟩ := hp
              exact ⟨f, _, by rw [hm]; omega, hof, by rw [hrefs]; simp⟩)
          (fun p ps e t u hI hre hpI hdom hP _ => by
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
          (fun ps u hI q => by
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
