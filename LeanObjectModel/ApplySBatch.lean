/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplySNest

/-!
# The batch phases as stepped phases with no inner step (milestone 5, A3d-3b)

With an inner policy that admits no other threads' step inside a phase
(`ApplyNoInner`), a phase's realization (`ApplyPhaseEnv`) and domain
(`ApplyPhaseDom`) are walks of its operations' post-states
(`ApplyPostWalk`, `ApplyDomWalk`). This file relates them, phase by
phase, to A3d-3a's batch phases (`ApplyPhaseB`): each batch phase is its
operations in order (`…toSteps`), its operations in order are the batch
phase (`…ofSteps`), and the post-states compose to the batch end states
(`ApplyEnd`, `ReleaseEntry`, `OverEntry`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- The inner policy that admits no other threads' step inside a phase:
the batch phases. -/
abbrev ApplyNoInner : ApplyStepPolicy := fun _ _ g => g = []

/-- A log with no other threads' step inside the phase. -/
def ApplyPhaseLog.NoInner (log : ApplyPhaseLog) : Prop := ∀ e ∈ log, e.1 = []

/-! ## Walks with no inner step -/

/-- A phase's operations' post-states walked from `u` along `log`, with
no other threads' step: `K` at every end, each asked at a reached state. -/
def ApplyPostWalk (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) :
    List ApplyPrim → ApplyPhaseLog → RunState → (RunState → Prop) → Prop
  | [], [], u, K => K u
  | p :: ps, (g, t) :: log, u, K => g = [] ∧
      (ApplyReady A Q hf u → ∀ u', ApplyPrimPost p u t u' → ApplyReady A Q hf u' →
        ApplyPostWalk A Q hf ps log u' K)
  | _, _, _, _ => False

/-- A phase's domains walked from `u`, with no other threads' step. -/
def ApplyDomWalk (A : AddrProfile) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (E : RuntimeEnv A) :
    List ApplyPrim → RunState → (RunState → Prop) → Prop
  | [], u, K => ApplyReady A Q hf u → K u
  | p :: ps, u, K => ApplyReady A Q hf u → ∀ t, ApplyPrimI A E p (u.g.V, u.g.rd) t →
      ApplyPrimDom Q₀ p u t ∧ ∀ u', ApplyPrimPost p u t u' → ApplyReady A Q hf u' →
        ApplyDomWalk A Q₀ Q hf E ps u' K

theorem ApplyPostWalk.env {Q : Nat → Prop} {hf : Nat → Nat} {op : ApplyPhaseOp} {K : RunState → Prop} :
    ∀ {ps : List ApplyPrim} {log : ApplyPhaseLog} {u : RunState}, ApplyPostWalk A Q hf ps log u K →
      ∀ k, ApplyPhaseEnv A Ψ Q hf ApplyNoInner op k ps log u K
  | [], [], _, h, _ => h
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, (g, _) :: _, u, h, k => by
    obtain ⟨rfl, h⟩ := h
    by_cases hk : k = 0
    · simp only [ApplyPhaseEnvP, hk, ↓reduceIte]
      exact ⟨trivial, fun hr u' hp hr' => (h hr u' hp hr').env _⟩
    · simp only [ApplyPhaseEnvP, hk, ↓reduceIte]
      exact ⟨trivial, u, .nil u, fun hr u' hp hr' => (h hr u' hp hr').env _⟩

theorem ApplyDomWalk.dom {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {op : ApplyPhaseOp}
    {K : RunState → Prop} :
    ∀ {ps : List ApplyPrim} {u : RunState}, ApplyDomWalk A Q₀ Q hf E ps u K →
      ∀ k, ApplyPhaseDom A Ψ Q₀ Q hf E ApplyNoInner op k ps u K
  | [], _, h, _ => h
  | _ :: _, u, h, k => by
    intro g e hg htr hr t hp
    have hg' : g = [] := by by_cases hk : k = 0 <;> simp_all
    subst hg'
    cases htr
    obtain ⟨hD, hK⟩ := h hr t hp
    exact ⟨hD, fun u' hP hr' => (hK u' hP hr').dom _⟩

/-- A log with no inner step: each operation runs where the previous one
ended. -/
theorem ApplyStepsI.cons_noInner {E : RuntimeEnv A} {p : ApplyPrim} {ps : List ApplyPrim}
    {s u : ApplySnap} {g : ApplyGap} {t : ApplySnap} {log : ApplyPhaseLog}
    (h : ApplyStepsI A E (p :: ps) s ((g, t) :: log) u) (hg : g = []) :
    ApplyPrimI A E p s t ∧ ApplyStepsI A E ps t log u := by
  cases h with
  | cons hp hr => subst hg; exact ⟨hp, hr⟩

theorem ApplyPhaseLog.NoInner.tail {g : ApplyGap} {t : ApplySnap} {log : ApplyPhaseLog}
    (h : ApplyPhaseLog.NoInner ((g, t) :: log)) : g = [] ∧ ApplyPhaseLog.NoInner log :=
  ⟨h _ List.mem_cons_self, fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem ApplyPhaseLog.NoInner.cons {t : ApplySnap} {log : ApplyPhaseLog}
    (h : ApplyPhaseLog.NoInner log) : ApplyPhaseLog.NoInner (([], t) :: log) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · exact h e he

theorem ApplyPhaseLog.NoInner.nil : ApplyPhaseLog.NoInner [] := fun _ h => by cases h

theorem ApplyPhaseLog.NoInner.append {l₁ l₂ : ApplyPhaseLog} (h₁ : ApplyPhaseLog.NoInner l₁)
    (h₂ : ApplyPhaseLog.NoInner l₂) : ApplyPhaseLog.NoInner (l₁ ++ l₂) := fun e he => by
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem ApplyStepsI.append {E : RuntimeEnv A} :
    ∀ {ps₁ ps₂ : List ApplyPrim} {s t u : ApplySnap} {l₁ l₂ : ApplyPhaseLog},
      ApplyStepsI A E ps₁ s l₁ t → ApplyStepsI A E ps₂ t l₂ u → ApplyStepsI A E (ps₁ ++ ps₂) s (l₁ ++ l₂) u
  | _, _, _, _, _, _, _, .nil _, h₂ => h₂
  | _, _, _, _, _, _, _, .cons hp hr, h₂ => .cons hp (hr.append h₂)

/-- A log with no inner step, split at an operation list's split. -/
theorem ApplyStepsI.split {E : RuntimeEnv A} :
    ∀ {ps₁ ps₂ : List ApplyPrim} {s u : ApplySnap} {log : ApplyPhaseLog},
      ApplyStepsI A E (ps₁ ++ ps₂) s log u → ∃ t l₁ l₂, log = l₁ ++ l₂ ∧
        ApplyStepsI A E ps₁ s l₁ t ∧ ApplyStepsI A E ps₂ t l₂ u
  | [], _, s, _, _, h => ⟨s, [], _, rfl, .nil s, h⟩
  | _ :: _, _, _, _, _, .cons hp hr => by
    obtain ⟨t, l₁, l₂, rfl, h₁, h₂⟩ := hr.split
    exact ⟨t, _ :: l₁, l₂, rfl, .cons hp h₁, h₂⟩

theorem ApplyPostWalk.append {Q : Nat → Prop} {hf : Nat → Nat} {K : RunState → Prop} :
    ∀ {ps₁ ps₂ : List ApplyPrim} {l₁ l₂ : ApplyPhaseLog} {u : RunState},
      ApplyPostWalk A Q hf ps₁ l₁ u (fun w => ApplyReady A Q hf w → ApplyPostWalk A Q hf ps₂ l₂ w K) →
      ApplyReady A Q hf u → ApplyPostWalk A Q hf (ps₁ ++ ps₂) (l₁ ++ l₂) u K
  | [], _, [], _, _, h, hr => h hr
  | [], _, _ :: _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, h, _ => h.elim
  | _ :: _, _, (_, _) :: _, _, _, h, _ => by
    obtain ⟨hg, h⟩ := h
    exact ⟨hg, fun hr u' hp hr' => (h hr u' hp hr').append hr'⟩

theorem ApplyDomWalk.append {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {K : RunState → Prop} :
    ∀ {ps₁ ps₂ : List ApplyPrim} {u : RunState},
      ApplyDomWalk A Q₀ Q hf E ps₁ u (fun w => ApplyDomWalk A Q₀ Q hf E ps₂ w K) →
      ApplyDomWalk A Q₀ Q hf E (ps₁ ++ ps₂) u K
  | [], ps₂, _, h => by cases ps₂ <;> exact fun hr => h hr hr
  | _ :: _, _, _, h => fun hr t hp => by
    obtain ⟨hD, h⟩ := h hr t hp
    exact ⟨hD, fun u' hP hr' => (h u' hP hr').append⟩

/-- An operation's post-state is at its outcome's view and bytes. -/
theorem ApplyPrimPost.snap {p : ApplyPrim} {e u : RunState} {t : ApplySnap}
    (h : ApplyPrimPost p e t u) : (u.g.V, u.g.rd) = t := by
  cases p <;> simp only [ApplyPrimPost] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)

/-! ## The scalar arm's drops -/

/-- The scalar arm's drops' operations. -/
abbrev ApplyDecsProg (args : List Nat) : List ApplyPrim := (args.filter fun w => ¬ IsScalar w).map .dec

/-- The state the scalar arm's drops leave from `u`: `DecEach`'s view
and bytes, the ledger gaining its skips (`DecEachSkips`), the call and
the threads holding the arguments no more, all else kept. -/
def ApplyDecsEnd (args : List Nat) (u u' : RunState) : Prop :=
  DecEach args u.g.V u.g.rd u'.g.V u'.g.rd ∧
  (∃ K, DecEachSkips args u.g.V u.g.rd u'.g.V u'.g.rd K ∧ u'.g.L = u.g.L ++ K) ∧
  (∀ q, u'.mine q = u.mine q - argRefs args q) ∧ (∀ q, u'.g.held q = u.g.held q - argRefs args q) ∧
  u'.g.D = u.g.D ∧ u'.g.dels = u.g.dels ∧ u'.g.raw = u.g.raw ∧ u'.g.resv = u.g.resv ∧
  u'.g.marks = u.g.marks ∧ u'.g.pend = u.g.pend ∧ u'.mineTok = u.mineTok ∧ u'.hfTok = u.hfTok

theorem ApplyDecsEnd.refl (u : RunState) : ApplyDecsEnd [] u u :=
  ⟨⟨rfl, rfl⟩, ⟨[], .nil _ _, by simp⟩, fun q => by simp [argRefs], fun q => by simp [argRefs],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ApplyDecsEnd.scalar {w : Nat} {ws : List Nat} {u u' : RunState} (hw : IsScalar w)
    (h : ApplyDecsEnd ws u u') : ApplyDecsEnd (w :: ws) u u' := by
  obtain ⟨hD, ⟨K, hK, hL⟩, hm, hh, rest⟩ := h
  refine ⟨?_, ⟨K, .scalar hw hK, hL⟩, fun q => by rw [hm, argRefs_cons_scalar hw],
    fun q => by rw [hh, argRefs_cons_scalar hw], rest⟩
  simp only [DecEach, hw, ↓reduceIte]; exact hD

theorem ApplyDecsEnd.drop {w : Nat} {ws : List Nat} {u u₁ u' : RunState} {t : ApplySnap}
    (hw : ¬ IsScalar w) (hI : DecRef w u.g.V u.g.rd (.ok t)) (hP : ApplyPrimPost (.dec w) u t u₁)
    (h : ApplyDecsEnd ws u₁ u') : ApplyDecsEnd (w :: ws) u u' := by
  obtain ⟨L₂, hS, rfl⟩ := hP
  obtain ⟨hD, ⟨K, hK, hL⟩, hm, hh, hD', hdl, hraw, hrv, hmk, hpd, hmt, hft⟩ := h
  refine ⟨?_, ⟨L₂ ++ K, .drop hw hI hS hK, by rw [hL, List.append_assoc]⟩, fun q => ?_, fun q => ?_,
    hD', hdl, hraw, hrv, hmk, hpd, hmt, hft⟩
  · simp only [DecEach, hw, ↓reduceIte]; exact ⟨t.1, t.2, hI, hD⟩
  · rw [hm, argRefs_cons_obj hw]; simp only; omega
  · rw [hh, argRefs_cons_obj hw]; simp only; omega

/-- **`DecEach` is its drops in order**, with no inner step. -/
theorem DecEach.toSteps {E : RuntimeEnv A} :
    ∀ {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader}, DecEach args V rd V' rd' →
      ∃ log, ApplyPhaseLog.NoInner log ∧ ApplyStepsI A E (ApplyDecsProg args) (V, rd) log (V', rd')
  | [], V, V', rd, rd', h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], .nil, .nil _⟩
  | w :: ws, V, V', rd, rd', h => by
    by_cases hw : IsScalar w
    · simp only [DecEach, hw, ↓reduceIte] at h
      obtain ⟨log, hn, hs⟩ := DecEach.toSteps (E := E) h
      refine ⟨log, hn, ?_⟩
      simpa [ApplyDecsProg, hw] using hs
    · simp only [DecEach, hw, ↓reduceIte] at h
      obtain ⟨V₁, rd₁, hI, hr⟩ := h
      obtain ⟨log, hn, hs⟩ := DecEach.toSteps (E := E) hr
      refine ⟨([], (V₁, rd₁)) :: log, hn.cons, ?_⟩
      have : ApplyDecsProg (w :: ws) = .dec w :: ApplyDecsProg ws := by simp [ApplyDecsProg, hw]
      rw [this]
      exact .cons hI hs

/-- **The drops in order, with no inner step, are `DecEach`.** -/
theorem DecEach.ofSteps {E : RuntimeEnv A} :
    ∀ {args : List Nat} {s t : ApplySnap} {log : ApplyPhaseLog},
      ApplyStepsI A E (ApplyDecsProg args) s log t → ApplyPhaseLog.NoInner log →
      DecEach args s.1 s.2 t.1 t.2
  | [], s, t, log, h, _ => by
    cases h; exact ⟨rfl, rfl⟩
  | w :: ws, s, t, log, h, hn => by
    by_cases hw : IsScalar w
    · have : ApplyDecsProg (w :: ws) = ApplyDecsProg ws := by simp [ApplyDecsProg, hw]
      rw [this] at h
      simp only [DecEach, hw, ↓reduceIte]
      exact DecEach.ofSteps h hn
    · have : ApplyDecsProg (w :: ws) = .dec w :: ApplyDecsProg ws := by simp [ApplyDecsProg, hw]
      rw [this] at h
      cases h with
      | @cons _ _ _ t₁ _ g log' hp hr =>
        obtain ⟨hg, hn'⟩ := hn.tail
        subst hg
        simp only [DecEach, hw, ↓reduceIte]
        exact ⟨t₁.1, t₁.2, hp, DecEach.ofSteps hr hn'⟩

/-- The drops' post-states, with no inner step, compose to `ApplyDecsEnd`. -/
theorem ApplyPostWalk.decs {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} :
    ∀ (args : List Nat) (u : RunState) {log : ApplyPhaseLog} {t : ApplySnap},
      ApplyStepsI A E (ApplyDecsProg args) (u.g.V, u.g.rd) log t → ApplyPhaseLog.NoInner log →
      ∀ {K : RunState → Prop}, (∀ u', ApplyReady A Q hf u' → (u'.g.V, u'.g.rd) = t →
        ApplyDecsEnd args u u' → K u') →
      ApplyReady A Q hf u → ApplyPostWalk A Q hf (ApplyDecsProg args) log u K
  | [], u, log, t, h, _, K, hK, hr => by
    cases h; exact hK u hr rfl (.refl u)
  | w :: ws, u, log, t, h, hn, K, hK, hr => by
    by_cases hw : IsScalar w
    · have e : ApplyDecsProg (w :: ws) = ApplyDecsProg ws := by simp [ApplyDecsProg, hw]
      rw [e] at h ⊢
      exact ApplyPostWalk.decs ws u h hn (fun u' hr' ht hend => hK u' hr' ht (hend.scalar hw)) hr
    · have e : ApplyDecsProg (w :: ws) = .dec w :: ApplyDecsProg ws := by simp [ApplyDecsProg, hw]
      rw [e] at h ⊢
      cases h with
      | @cons _ _ _ t₁ _ g log' hp hrest =>
        obtain ⟨hg, hn'⟩ := hn.tail
        subst hg
        refine ⟨rfl, fun _ u₁ hP hr₁ => ?_⟩
        have hu₁ : (u₁.g.V, u₁.g.rd) = t₁ := by obtain ⟨L₂, -, rfl⟩ := hP; rfl
        exact ApplyPostWalk.decs ws u₁ (by rw [hu₁]; exact hrest) hn'
          (fun u' hr' ht hend => hK u' hr' ht (hend.drop hw hp hP)) hr₁

/-- The drops' domains, from `DecEachDom`, the end `ApplyDecsEnd`. -/
theorem ApplyDomWalk.decs {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} :
    ∀ (args : List Nat) (u : RunState), DecEachDom A Q₀ hf u args →
      ∀ {K : RunState → Prop}, (∀ u', ApplyReady A Q hf u' → ApplyDecsEnd args u u' → K u') →
      ApplyDomWalk A Q₀ Q hf E (ApplyDecsProg args) u K
  | [], u, _, K, hK => fun hr => hK u hr (.refl u)
  | w :: ws, u, hD, K, hK => by
    by_cases hw : IsScalar w
    · have e : ApplyDecsProg (w :: ws) = ApplyDecsProg ws := by simp [ApplyDecsProg, hw]
      rw [e]
      simp only [DecEachDom, hw, ↓reduceIte] at hD
      exact ApplyDomWalk.decs ws u hD fun u' hr' hend => hK u' hr' (hend.scalar hw)
    · have e : ApplyDecsProg (w :: ws) = .dec w :: ApplyDecsProg ws := by simp [ApplyDecsProg, hw]
      rw [e]
      simp only [DecEachDom, hw, ↓reduceIte] at hD
      obtain ⟨hdd, hnext⟩ := hD
      intro _ t hp
      refine ⟨hdd, fun u₁ hP _ => ?_⟩
      have hP' := hP
      obtain ⟨L₂, hS, rfl⟩ := hP'
      exact ApplyDomWalk.decs ws _ (hnext t.1 t.2 L₂ hp hS)
        fun u' hr' hend => hK u' hr' (hend.drop hw hp hP)

/-! ## Increments one at a time -/

/-- What the increments of `ws` need of the view and bytes for one at a
time to be `IncEach`: each count word readable (`CountWordAt`) and apart
from everything else (`AllocView.CountApart`), as `Discipline.incDomain`
gives for a closure's captures. -/
def IncLaid (A : AddrProfile) (V : AllocView) (rd : ByteReader) (ws : List Nat) : Prop :=
  ∀ w ∈ ws, CountWordAt A V rd w ∧ V.CountApart w

/-- One increment keeps the rest's `IncLaid`. -/
theorem IncLaid.step {V V₁ : AllocView} {rd rd₁ : ByteReader} {w : Nat} {ws : List Nat}
    (h : IncLaid A V rd (w :: ws)) (hup : RcUpdate (fun rc => incRefN rc 1) w V rd V₁ rd₁) :
    IncLaid A V₁ rd₁ ws := by
  obtain ⟨⟨o, ho, hok, hrr, -, hhdr, -⟩, hca⟩ := h w List.mem_cons_self
  obtain ⟨o', ho', rfl, hwo, hb⟩ := hup
  rw [ho] at ho'; cases ho'
  intro w' hm
  obtain ⟨⟨o₂, ho₂, hok₂, hrr₂, hb₂, hh₂, hcap₂⟩, hca₂⟩ := h w' (List.mem_cons_of_mem _ hm)
  refine ⟨?_, hca₂.setRc⟩
  by_cases e : w' = w
  · subst e; rw [ho] at ho₂; cases ho₂
    refine ⟨({ o.1 with rc := incRefN o.1.rc 1 }, o.2), ?_, hok, incRefN_one_range hrr, hb,
      by rw [Obj.extent_withRc]; exact hhdr, fun _ => hca.setRc⟩
    simp [LeanHeap.setRc, ho]
  · refine ⟨o₂, by simp [LeanHeap.setRc, e, ho₂], hok₂, hrr₂, fun i hi => ?_, hh₂,
      fun h => (hcap₂ h).setRc⟩
    rw [rcBytes_length] at hi
    rw [hwo (w' + i) (by
      have := hca.1 w' o₂ ho₂ e; simp only [Layout.hdrSize] at hh₂; omega)]
    exact hb₂ i (by rw [rcBytes_length]; exact hi)

/-- `IncEach` of no reference: nothing changes. -/
theorem IncEach.nil (V : AllocView) (rd : ByteReader) : IncEach [] V rd V rd := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ _ hne => absurd rfl hne⟩
  obtain ⟨H, P, B⟩ := V
  simp only [List.count_nil, incIter, AllocView.mk.injEq, and_true]
  funext c; cases H c <;> rfl

theorem IncEach.nil_eq {V V' : AllocView} {rd rd' : ByteReader} (h : IncEach [] V rd V' rd') :
    V' = V ∧ rd' = rd := by
  obtain ⟨hV, hb, -⟩ := h
  refine ⟨?_, funext fun x => hb x fun c o _ hne => absurd rfl hne⟩
  rw [hV]
  obtain ⟨H, P, B⟩ := V
  simp only [List.count_nil, incIter, AllocView.mk.injEq, and_true]
  funext c; cases H c <;> rfl

/-- An increment of `w` and then `IncEach ws` is `IncEach (w :: ws)`. -/
theorem IncEach.cons_of {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader} {w : Nat} {ws : List Nat}
    (hl : IncLaid A V rd (w :: ws)) (hup : RcUpdate (fun rc => incRefN rc 1) w V rd V₁ rd₁)
    (h : IncEach ws V₁ rd₁ V' rd') : IncEach (w :: ws) V rd V' rd' := by
  obtain ⟨⟨o, ho, -, -, hbytes, -, -⟩, hca⟩ := hl w List.mem_cons_self
  obtain ⟨o', ho', hV₁e, hwo, hb₁⟩ := hup
  rw [ho] at ho'; cases ho'
  simp only at hV₁e hb₁
  have hV₁ : ∀ c, V₁.heap c =
      if c = w then some ({ o.1 with rc := incRefN o.1.rc 1 }, o.2) else V.heap c := fun c => by
    rw [hV₁e]
    by_cases e : c = w
    · subst e; simp [LeanHeap.setRc, ho]
    · simp [LeanHeap.setRc, e]
  have hext : ∀ c ∈ w :: ws, ∀ oc, V.heap c = some oc → 4 ≤ oc.extent := fun c hc oc h => by
    obtain ⟨⟨oc', hoc', -, -, -, hh, -⟩, -⟩ := hl c hc
    rw [h] at hoc'; cases hoc'; simp [Layout.hdrSize] at hh; omega
  have hdisj : ∀ x, w ≤ x → x < w + 4 → ∀ c oc, V.heap c = some oc → c ≠ w →
      incIter oc.1.rc ((w :: ws).count c) ≠ oc.1.rc → x < c ∨ c + 4 ≤ x :=
    fun x h1 h2 c oc hc e hne => by
      have hmem : c ∈ w :: ws := by
        refine Classical.byContradiction fun hm => ?_
        rw [List.count_eq_zero.mpr hm] at hne; exact hne rfl
      have := hext c hmem oc hc
      rcases hca.1 c oc hc e with e' | e' <;> omega
  obtain ⟨hVe, hout, hin⟩ := h
  have hbyte : ∀ {rd₂ : ByteReader} {rc : Int}, BytesAt rd₂ w (rcBytes rc) → ∀ x, w ≤ x → x < w + 4 →
      rd₂ x = some (rcBytes rc)[x - w]! := fun hb x h1 h2 => by
    have := hb (x - w) (by rw [rcBytes_length]; omega)
    rw [show w + (x - w) = x by omega] at this
    rw [this, getElem!_pos]
  refine ⟨?_, fun x hx => ?_, fun c oc hc hne => ?_⟩
  · rw [hVe, hV₁e]
    congr 1
    funext c
    by_cases e : c = w
    · subst e; simp [LeanHeap.setRc, ho, incIter_succ']
    · simp [LeanHeap.setRc, e, Ne.symm e]
  · by_cases hxw : w ≤ x ∧ x < w + 4
    · have hfin : incIter (incRefN o.1.rc 1) (ws.count w) = o.1.rc := by
        refine Classical.byContradiction fun hne => ?_
        have := hx w o ho (by rw [List.count_cons_self, incIter_succ']; exact hne)
        omega
      rw [hbyte hbytes x hxw.1 hxw.2]
      by_cases hch : incIter (incRefN o.1.rc 1) (ws.count w) = incRefN o.1.rc 1
      · rw [hout x fun c oc hc hne => by
          by_cases e : c = w
          · subst e; rw [hV₁, iteT rfl] at hc; cases hc; exact absurd hch hne
          · rw [hV₁, iteF e] at hc
            exact hdisj x hxw.1 hxw.2 c oc hc e (by simpa [List.count_cons, Ne.symm e] using hne)]
        rw [hbyte hb₁ x hxw.1 hxw.2, ← hch, hfin]
      · have := hin w _ (by rw [hV₁, iteT rfl]) hch
        simp only at this
        rw [hbyte this x hxw.1 hxw.2, hfin]
    · rw [hout x fun c oc hc hne => by
          by_cases e : c = w
          · subst e; omega
          · rw [hV₁, iteF e] at hc
            exact hx c oc hc (by simpa [List.count_cons, Ne.symm e] using hne)]
      exact hwo x (by omega)
  · by_cases e : c = w
    · subst e
      rw [ho] at hc; cases hc
      rw [List.count_cons_self, incIter_succ'] at hne ⊢
      by_cases hch : incIter (incRefN o.1.rc 1) (ws.count c) = incRefN o.1.rc 1
      · rw [hch]
        intro i hi
        rw [rcBytes_length] at hi
        rw [hout (c + i) fun c' oc' hc' hne' => by
          by_cases e' : c' = c
          · subst e'; rw [hV₁, iteT rfl] at hc'; cases hc'; exact absurd hch hne'
          · rw [hV₁, iteF e'] at hc'
            exact hdisj (c + i) (by omega) (by omega) c' oc' hc' e'
              (by simpa [List.count_cons, Ne.symm e'] using hne')]
        exact hb₁ i (by rw [rcBytes_length]; exact hi)
      · have := hin c _ (by rw [hV₁, iteT rfl]) hch
        simpa using this
    · have := hin c oc (by rw [hV₁, iteF e]; exact hc) (by simpa [List.count_cons, Ne.symm e] using hne)
      simpa [List.count_cons, Ne.symm e] using this

/-- `IncEach (w :: ws)` is an increment of `w` and then `IncEach ws`. -/
theorem IncEach.cons_split {V V' : AllocView} {rd rd' : ByteReader} {w : Nat} {ws : List Nat}
    (hl : IncLaid A V rd (w :: ws)) (h : IncEach (w :: ws) V rd V' rd') :
    ∃ V₁ rd₁, RcUpdate (fun rc => incRefN rc 1) w V rd V₁ rd₁ ∧ IncEach ws V₁ rd₁ V' rd' := by
  obtain ⟨⟨o, ho, -, -, hbytes, -, -⟩, hca⟩ := hl w List.mem_cons_self
  let rc₁ := incRefN o.1.rc 1
  let V₁ : AllocView := { V with heap := V.heap.setRc w rc₁ }
  let rd₁ := writeBytes rd w (rcBytes rc₁)
  have hwo : WritesOnly rd rd₁ w 4 := by
    have := writeBytes_writesOnly rd w (rcBytes rc₁); rwa [rcBytes_length] at this
  have hup : RcUpdate (fun rc => incRefN rc 1) w V rd V₁ rd₁ :=
    ⟨o, ho, rfl, hwo, writeBytes_bytesAt _ _ _⟩
  refine ⟨V₁, rd₁, hup, ?_⟩
  have hV₁ : ∀ c, V₁.heap c = if c = w then some ({ o.1 with rc := rc₁ }, o.2) else V.heap c :=
    fun c => by
      by_cases e : c = w
      · subst e; simp [V₁, LeanHeap.setRc, ho]
      · simp [V₁, LeanHeap.setRc, e]
  have hfar : ∀ c oc, V.heap c = some oc → c ≠ w → 4 ≤ oc.extent → ∀ x, w ≤ x → x < w + 4 →
      x < c ∨ c + 4 ≤ x := fun c oc hc hne h4 x h1 h2 => by
    rcases hca.1 c oc hc hne with e | e <;> omega
  have hrd₁ : ∀ x, rd₁ x = if w ≤ x ∧ x < w + 4 then (rcBytes rc₁)[x - w]? else rd x := fun x => by
    simp only [rd₁, writeBytes, rcBytes_length]
  have hext : ∀ c ∈ w :: ws, ∀ oc, V.heap c = some oc → 4 ≤ oc.extent := fun c hc oc h => by
    obtain ⟨⟨oc', hoc', -, -, -, hh, -⟩, -⟩ := hl c hc
    rw [h] at hoc'; cases hoc'; simp [Layout.hdrSize] at hh; omega
  obtain ⟨hVe, hout, hin⟩ := h
  have hdisj : ∀ x, w ≤ x → x < w + 4 → ∀ c oc, V.heap c = some oc → c ≠ w →
      incIter oc.1.rc ((w :: ws).count c) ≠ oc.1.rc → x < c ∨ c + 4 ≤ x :=
    fun x h1 h2 c oc hc e hne => by
      have hmem : c ∈ w :: ws := by
        refine Classical.byContradiction fun hm => ?_
        rw [List.count_eq_zero.mpr hm] at hne; exact hne rfl
      exact hfar c oc hc e (hext c hmem oc hc) x h1 h2
  refine ⟨?_, fun x hx => ?_, fun c oc hc hne => ?_⟩
  · rw [hVe]
    simp only [V₁]
    congr 1
    funext c
    by_cases e : c = w
    · subst e; simp [LeanHeap.setRc, ho, incIter_succ', rc₁]
    · simp [LeanHeap.setRc, e, Ne.symm e]
  · by_cases hxw : w ≤ x ∧ x < w + 4
    · have hw₁ : incIter rc₁ (ws.count w) = rc₁ := by
        refine Classical.byContradiction fun hne => ?_
        rcases hx w ({ o.1 with rc := rc₁ }, o.2) (by rw [hV₁]; simp) hne with e | e <;> omega
      have hfin : incIter o.1.rc ((w :: ws).count w) = rc₁ := by
        rw [List.count_cons_self, incIter_succ']; exact hw₁
      rw [hrd₁, iteT hxw]
      by_cases hch : rc₁ = o.1.rc
      · have : rd' x = rd x := hout x fun c oc hc hne => by
          by_cases e : c = w
          · subst e; rw [ho] at hc; cases hc; exact absurd (hfin.trans hch) hne
          · exact hdisj x hxw.1 hxw.2 c oc hc e hne
        rw [this]
        have hb := hbytes (x - w) (by rw [rcBytes_length]; omega)
        rw [show w + (x - w) = x by omega] at hb
        rw [hb, hch, List.getElem?_eq_getElem]
      · have hb := hin w o ho (by rw [hfin]; exact hch)
        rw [hfin] at hb
        have := hb (x - w) (by rw [rcBytes_length]; omega)
        rw [show w + (x - w) = x by omega] at this
        rw [this, List.getElem?_eq_getElem]
    · rw [hrd₁, iteF hxw]
      exact hout x fun c oc hc hne => by
        by_cases e : c = w
        · subst e; omega
        · exact hx c oc (by rw [hV₁, iteF e]; exact hc)
            (by simpa [List.count_cons, Ne.symm e] using hne)
  · by_cases e : c = w
    · subst e
      rw [hV₁, iteT rfl] at hc; cases hc
      have hfin : incIter o.1.rc ((c :: ws).count c) = incIter rc₁ (ws.count c) := by
        rw [List.count_cons_self, incIter_succ']
      by_cases hch : incIter rc₁ (ws.count c) = o.1.rc
      · rw [hch]
        intro i hi
        rw [hout (c + i) fun c' oc hc' hne' => by
          by_cases e' : c' = c
          · subst e'; rw [ho] at hc'; cases hc'; exact absurd (hfin.trans hch) hne'
          · exact hdisj (c + i) (by omega) (by rw [rcBytes_length] at hi; omega) c' oc hc' e' hne']
        exact hbytes i hi
      · have := hin c o ho (by rw [hfin]; exact hch); rwa [hfin] at this
    · rw [hV₁, iteF e] at hc
      have := hin c oc hc (by simpa [List.count_cons, Ne.symm e] using hne)
      simpa [List.count_cons, Ne.symm e] using this

/-- **`IncEach` is its increments one at a time**, with no inner step. -/
theorem IncEach.toSteps {E : RuntimeEnv A} :
    ∀ {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}, IncEach ws V rd V' rd' →
      IncLaid A V rd ws →
      ∃ log, ApplyPhaseLog.NoInner log ∧ ApplyStepsI A E (ws.map .inc) (V, rd) log (V', rd')
  | [], V, V', rd, rd', h, _ => by
    obtain ⟨rfl, rfl⟩ := h.nil_eq
    exact ⟨[], .nil, .nil _⟩
  | w :: ws, V, V', rd, rd', h, hl => by
    obtain ⟨V₁, rd₁, hup, hr⟩ := IncEach.cons_split hl h
    obtain ⟨log, hn, hs⟩ := IncEach.toSteps (E := E) hr (hl.step hup)
    exact ⟨([], (V₁, rd₁)) :: log, hn.cons, .cons hup hs⟩

/-- **The increments one at a time, with no inner step, are `IncEach`.** -/
theorem IncEach.ofSteps {E : RuntimeEnv A} :
    ∀ {ws : List Nat} {s t : ApplySnap} {log : ApplyPhaseLog},
      ApplyStepsI A E (ws.map .inc) s log t → ApplyPhaseLog.NoInner log → IncLaid A s.1 s.2 ws →
      IncEach ws s.1 s.2 t.1 t.2
  | [], s, t, log, h, _, _ => by
    cases h; exact IncEach.nil _ _
  | w :: ws, s, t, log, h, hn, hl => by
    cases h with
    | @cons _ _ _ t₁ _ g log' hp hr =>
      obtain ⟨hg, hn'⟩ := hn.tail
      subst hg
      exact IncEach.cons_of hl hp (IncEach.ofSteps hr hn' (hl.step hp))

/-! ## The release of a closure -/

theorem ApplyPhaseLog.NoInner.of_append {l₁ l₂ : ApplyPhaseLog} (h : ApplyPhaseLog.NoInner (l₁ ++ l₂)) :
    ApplyPhaseLog.NoInner l₁ ∧ ApplyPhaseLog.NoInner l₂ :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

/-- **`ReleaseClosure` is the release's operations in order**, with no
inner step. -/
theorem ReleaseClosure.toSteps {E : RuntimeEnv A} {f : Nat} {V V₁ : AllocView} {rd rd₁ : ByteReader}
    (h : ReleaseClosure f V rd V₁ rd₁)
    (hlaid : ∀ o, V.heap f = some o → o.1.rc ≠ 1 → IncLaid A V rd o.2.refs) :
    ∃ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) ∧ ∃ log, ApplyPhaseLog.NoInner log ∧
      ApplyStepsI A E (ApplyReleaseProg f (hdr, .closure fn ar fixed)) (V, rd) log (V₁, rd₁) := by
  obtain ⟨hdr, fn, ar, fixed, ho, hif⟩ := h
  refine ⟨hdr, fn, ar, fixed, ho, ?_⟩
  by_cases h1 : hdr.rc = 1
  · rw [iteT h1] at hif
    simp only [ApplyReleaseProg, h1, ↓reduceIte]
    exact ⟨[([], (V₁, rd₁))], ApplyPhaseLog.NoInner.nil.cons, .cons hif (.nil _)⟩
  · rw [iteF h1] at hif
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hif
    simp only [ApplyReleaseProg, h1, ↓reduceIte]
    obtain ⟨log, hn, hs⟩ := IncEach.toSteps (E := E) hinc (hlaid _ ho h1)
    exact ⟨log ++ [([], (V₁, rd₁))], hn.append ApplyPhaseLog.NoInner.nil.cons,
      hs.append (.cons hdec (.nil _))⟩

/-- **The release's operations in order, with no inner step, are
`ReleaseClosure`.** -/
theorem ReleaseClosure.ofSteps {E : RuntimeEnv A} {f : Nat} {V : AllocView} {rd : ByteReader}
    {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {log : ApplyPhaseLog} {t : ApplySnap}
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (h : ApplyStepsI A E (ApplyReleaseProg f (hdr, .closure fn ar fixed)) (V, rd) log t)
    (hn : ApplyPhaseLog.NoInner log)
    (hlaid : hdr.rc ≠ 1 → IncLaid A V rd (ObjBody.closure fn ar fixed).refs) :
    ReleaseClosure f V rd t.1 t.2 := by
  refine ⟨hdr, fn, ar, fixed, ho, ?_⟩
  by_cases h1 : hdr.rc = 1
  · rw [iteT h1]
    simp only [ApplyReleaseProg, h1, ↓reduceIte] at h
    cases h with
    | cons hp hr =>
      cases hr
      obtain ⟨hg, -⟩ := hn.tail
      subst hg
      exact hp
  · rw [iteF h1]
    simp only [ApplyReleaseProg, h1, ↓reduceIte] at h
    obtain ⟨t₂, l₁, l₂, rfl, h₁, h₂⟩ := h.split
    obtain ⟨hn₁, hn₂⟩ := hn.of_append
    refine ⟨t₂.1, t₂.2, IncEach.ofSteps h₁ hn₁ (hlaid h1), ?_⟩
    cases h₂ with
    | cons hp hr =>
      cases hr
      obtain ⟨hg, -⟩ := hn₂.tail
      subst hg
      exact hp

/-- The state increments of each of `ws` in turn leave from `u`:
`IncEach`'s view and bytes, the call and the threads each holding one
more reference per occurrence, the ledger gaining the increments' skips
in order (`incEachList`), all else kept. -/
def ApplyIncsEnd (ws : List Nat) (u u' : RunState) : Prop :=
  IncEach ws u.g.V u.g.rd u'.g.V u'.g.rd ∧ (∀ q, u'.g.held q = u.g.held q + ws.count q) ∧
  u'.g.L = u.g.L ++ incEachList u.g.V.heap ws ∧ (∀ q, u'.mine q = u.mine q + ws.count q) ∧
  u'.g.D = u.g.D ∧ u'.g.dels = u.g.dels ∧ u'.g.raw = u.g.raw ∧ u'.g.resv = u.g.resv ∧
  u'.g.marks = u.g.marks ∧ u'.g.pend = u.g.pend ∧ u'.mineTok = u.mineTok ∧ u'.hfTok = u.hfTok ∧
  u'.callWin = u.callWin

theorem ApplyIncsEnd.refl (u : RunState) : ApplyIncsEnd [] u u :=
  ⟨IncEach.nil _ _, fun _ => by simp, by simp [incEachList], fun _ => by simp,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ApplyIncsEnd.cons {w : Nat} {ws : List Nat} {u u₁ u' : RunState} {t : ApplySnap}
    (hl : IncLaid A u.g.V u.g.rd (w :: ws)) (hI : RcUpdate (fun rc => incRefN rc 1) w u.g.V u.g.rd t.1 t.2)
    (hP : ApplyPrimPost (.inc w) u t u₁) (h : ApplyIncsEnd ws u₁ u') : ApplyIncsEnd (w :: ws) u u' := by
  subst hP
  obtain ⟨hI', hh, hL, hm, rest⟩ := h
  have hinc := IncEach.cons_of hl hI hI'
  obtain ⟨o, ho, hV, -, -⟩ := hI
  refine ⟨hinc, fun q => ?_, ?_, fun q => ?_, rest⟩
  · rw [hh]; by_cases e : q = w <;> simp [List.count_cons, single, e] <;> omega
  · rw [hL]; simp only [incEachList, ho, List.append_assoc, List.append_nil]
    simp only at hV ⊢; rw [hV]
  · rw [hm]; by_cases e : q = w <;> simp [List.count_cons, single, e] <;> omega

/-- The increments' post-states, with no inner step, compose to
`ApplyIncsEnd`. -/
theorem ApplyPostWalk.incs {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} :
    ∀ (ws : List Nat) (u : RunState) {log : ApplyPhaseLog} {t : ApplySnap},
      ApplyStepsI A E (ws.map .inc) (u.g.V, u.g.rd) log t → ApplyPhaseLog.NoInner log →
      IncLaid A u.g.V u.g.rd ws →
      ∀ {K : RunState → Prop}, (∀ u', ApplyReady A Q hf u' → (u'.g.V, u'.g.rd) = t →
        ApplyIncsEnd ws u u' → K u') →
      ApplyReady A Q hf u → ApplyPostWalk A Q hf (ws.map .inc) log u K
  | [], u, log, t, h, _, _, K, hK, hr => by
    cases h; exact hK u hr rfl (.refl u)
  | w :: ws, u, log, t, h, hn, hl, K, hK, hr => by
    cases h with
    | @cons _ _ _ t₁ _ g log' hp hrest =>
      obtain ⟨hg, hn'⟩ := hn.tail
      subst hg
      refine ⟨rfl, fun _ u₁ hP hr₁ => ?_⟩
      have hu₁ : (u₁.g.V, u₁.g.rd) = t₁ := by rw [hP]
      have hl₁ : IncLaid A u₁.g.V u₁.g.rd ws := by
        have := hl.step hp; rw [hP]; exact this
      exact ApplyPostWalk.incs ws u₁ (by rw [hu₁]; exact hrest) hn' hl₁
        (fun u' hr' ht hend => hK u' hr' ht (ApplyIncsEnd.cons hl hp hP hend)) hr₁

/-- The increments' domains: a protected capture's count at most 0 at
the start stays so. -/
theorem ApplyDomWalk.incs {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} :
    ∀ (ws : List Nat) (u : RunState), IncLaid A u.g.V u.g.rd ws →
      (∀ w ∈ ws, Q₀ w → ∀ o, u.g.V.heap w = some o → o.1.rc ≤ 0) →
      ∀ {K : RunState → Prop}, (∀ u', ApplyReady A Q hf u' → ApplyIncsEnd ws u u' → K u') →
      ApplyDomWalk A Q₀ Q hf E (ws.map .inc) u K
  | [], u, _, _, K, hK => fun hr => hK u hr (.refl u)
  | w :: ws, u, hl, hQ, K, hK => by
    intro _ t hp
    refine ⟨hQ w List.mem_cons_self, fun u₁ hP _ => ?_⟩
    have hl₁ : IncLaid A u₁.g.V u₁.g.rd ws := by
      have := hl.step hp; rw [hP]; exact this
    refine ApplyDomWalk.incs ws u₁ hl₁ (fun w' hw' hq o' ho' => ?_)
      fun u' hr' hend => hK u' hr' (ApplyIncsEnd.cons hl hp hP hend)
    obtain ⟨o, ho, hV, -, -⟩ := hp
    rw [hP] at ho'; simp only at ho'; rw [hV] at ho'
    simp only [LeanHeap.setRc] at ho'
    split at ho'
    · rename_i e; subst e
      rw [ho] at ho'; cases ho'
      obtain ⟨⟨o₂, ho₂, -, hrr, -⟩, -⟩ := hl w' List.mem_cons_self
      rw [ho] at ho₂; cases ho₂
      exact incRefN_one_nonpos hrr (hQ w' List.mem_cons_self hq o ho)
    · exact hQ w' (List.mem_cons_of_mem _ hw') hq o' ho'

/-- A state named field by field. -/
theorem RunState.eq_mk {u : RunState} {V : AllocView} {rd : ByteReader} {held : Nat → Nat}
    {L : List InFlight} {D : List Nat} {dels : List DelRun} {raw resv : List (Nat × Nat)}
    {marks : List Marking} {pend : List PendingOp} {mine : Nat → Nat} {mt hft : Nat × Nat → Prop}
    {cw : Option Nat} (h1 : u.g.V = V) (h2 : u.g.rd = rd) (h3 : ∀ q, u.g.held q = held q) (h4 : u.g.L = L)
    (h5 : u.g.D = D) (h6 : u.g.dels = dels) (h7 : u.g.raw = raw) (h8 : u.g.resv = resv)
    (h9 : u.g.marks = marks) (h10 : u.g.pend = pend) (h11 : ∀ q, u.mine q = mine q)
    (h12 : u.mineTok = mt) (h13 : u.hfTok = hft) (h14 : u.callWin = cw) :
    u = ⟨⟨V, rd, held, L, D, dels, raw, resv, marks, pend⟩, mine, mt, hft, cw⟩ := by
  obtain ⟨⟨V', rd', held', L', D', dels', raw', resv', marks', pend'⟩, mine', mt', hft', cw'⟩ := u
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  subst h1 h2 h4 h5 h6 h7 h8 h9 h10 h12 h13 h14
  rw [show held' = held from funext h3, show mine' = mine from funext h11]

/-- A domain walk asked only from a reached state. -/
theorem ApplyDomWalk.of_ready {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A}
    {ps : List ApplyPrim} {u : RunState} {K : RunState → Prop}
    (h : ApplyReady A Q hf u → ApplyDomWalk A Q₀ Q hf E ps u K) : ApplyDomWalk A Q₀ Q hf E ps u K := by
  cases ps with
  | nil => exact fun hr => h hr hr
  | cons p ps => exact fun hr => h hr hr

/-- **The shared release's drop's domain**, at the state its increments
leave (the heap `incEach`'s): it exhausts only `f` (each capture
incremented), allocator-backed (`ReleaseDom`'s), and touches no
single-threaded protected object (the captures' and `f`'s counts at most
0 if protected, `ReleaseDom`'s, stay so). -/
theorem ReleaseDom.dropDom {Q Q₀ : Nat → Prop} {hf : Nat → Nat} {s : RunState} {f : Nat} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} (hd : Discipline Q hf s) (hl : s.Laid A hf) (hf1 : 1 ≤ s.mine f)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hQw : ∀ w ∈ (ObjBody.closure fn ar fixed).refs, Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hQf' : Q₀ f → hdr.rc ≤ 0)
    (hfx : DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
      AllocBacked s.g.V f (hdr, .closure fn ar fixed))
    {g : GState} (hH : g.V.heap = s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs)
    (hB : g.V.blocks = s.g.V.blocks) : DropDom Q₀ g f := by
  have hrange : ∀ c ∈ (hdr, ObjBody.closure fn ar fixed).2.refs, ∀ oc, s.g.V.heap c = some oc →
      RcRange oc.1.rc := fun c hc oc hoc => by
    obtain ⟨o₁, ho₁, -, hrg, -⟩ := (hd.incDomain hl hf1 ho hc).2.1
    rw [hoc] at ho₁; cases ho₁; exact hrg
  have hroot : ∀ {c}, DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f c → c = f := fun hc =>
    DropExhausts.eq_of_incEach_refs ho hrange hc
  refine ⟨fun c hc oc hoc => ?_, fun x ox hq hx hpos => ?_⟩
  · rw [hH] at hc hoc
    obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hoc
    obtain rfl := hroot hc
    rw [ho] at ho₀; cases ho₀
    refine ⟨(hfx hc).transfer rfl (Obj.extent_withRc _ _) fun n hn => ?_,
      fun h => absurd rfl h, fun size fs h => by cases h⟩
    rw [hB]; exact hn
  · rw [hH]
    have hxr : x ∉ (ObjBody.closure fn ar fixed).refs := fun hm => by
      rw [hH] at hx
      obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hx
      have hr0 := hQw x hm hq o₀ ho₀
      obtain ⟨o₁, ho₁, -, hrg, -⟩ := (hd.incDomain hl hf1 ho hm).2.1
      rw [ho₀] at ho₁; cases ho₁
      have := incIter_nonpos hrg hr0 ((ObjBody.closure fn ar fixed).refs.count x)
      simp only at hpos; omega
    have hxf : x ≠ f := fun e => by
      rw [e] at hq hx
      rw [hH, LeanHeap.incEach_of_some ho] at hx; cases hx
      have := incIter_nonpos (Obj.rcRange (hd.objAt_of_mine hl hf1 ho).2.1) (hQf' hq) ((ObjBody.closure fn ar fixed).refs.count f)
      simp only at hpos this; omega
    rintro (e | ⟨b, ob, hb, hob, hm⟩)
    · exact hxf e
    · obtain rfl := hroot hb
      rw [LeanHeap.incEach_of_some ho] at hob; cases hob
      exact hxr hm

/-- The release's post-states, with no inner step, compose to
`ReleaseEntry`. -/
theorem ApplyPostWalk.release {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f : Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {log : ApplyPhaseLog} {t : ApplySnap}
    {K : RunState → Prop} (hr : ApplyReady A Q hf s)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed)) (hf1 : 1 ≤ s.mine f)
    (h : ApplyStepsI A E (ApplyReleaseProg f (hdr, .closure fn ar fixed)) (s.g.V, s.g.rd) log t)
    (hn : ApplyPhaseLog.NoInner log)
    (hK : ∀ u, ApplyReady A Q hf u → (u.g.V, u.g.rd) = t → ReleaseEntry s f fixed u.g.V u.g.rd u → K u) :
    ApplyPostWalk A Q hf (ApplyReleaseProg f (hdr, .closure fn ar fixed)) log s K := by
  have ⟨hd, hl, _⟩ := hr
  have hlaid : hdr.rc ≠ 1 → IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun _ w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  have hRC := ReleaseClosure.ofSteps ho h hn hlaid
  have hcl := closure_refs_count_eq fn ar fixed
  by_cases h1 : hdr.rc = 1
  · simp only [ApplyReleaseProg, h1, ↓reduceIte] at h ⊢
    cases h with
    | cons hp hr' =>
      cases hr'
      obtain ⟨hg, -⟩ := hn.tail
      subst hg
      refine ⟨rfl, fun _ u hP hru => ?_⟩
      obtain ⟨o, ho', rfl⟩ := hP
      refine hK _ hru rfl ?_
      rw [ho] at ho'; cases ho'
      refine ⟨⟨hdr, fn, ar, ho⟩, hRC, [], ⟨_, ho, fun _ => rfl, fun h => absurd h1 h⟩, ?_⟩
      exact RunState.eq_mk rfl rfl (fun q => by simp only [hcl]) (by simp) rfl rfl rfl rfl rfl rfl
        (fun q => by simp only [hcl]) rfl rfl rfl
  · simp only [ApplyReleaseProg, h1, ↓reduceIte] at h ⊢
    obtain ⟨t₂, l₁, l₂, rfl, h₁, h₂⟩ := h.split
    obtain ⟨hn₁, hn₂⟩ := hn.of_append
    cases h₂ with
    | cons hp hr' =>
      cases hr'
      obtain ⟨hg, -⟩ := hn₂.tail
      subst hg
      refine ApplyPostWalk.append (ApplyPostWalk.incs _ s h₁ hn₁ (hlaid h1) (fun u₂ _ _ hend => ?_)
        ⟨hd, hl, hr.2.2⟩) ⟨hd, hl, hr.2.2⟩
      intro _
      refine ⟨rfl, fun _ u hP hru => ?_⟩
      obtain ⟨hinc, hh, hL, hm, hD', hdl, hraw, hrv, hmk, hpd, hmt, hft, hcw⟩ := hend
      obtain ⟨L₂, hS, rfl⟩ := hP
      refine hK _ hru rfl ?_
      have hH : u₂.g.V.heap = s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs := by
        rw [hinc.1]; rfl
      refine ⟨⟨hdr, fn, ar, ho⟩, hRC, incEachList s.g.V.heap (ObjBody.closure fn ar fixed).refs ++ L₂,
        ⟨_, ho, fun h => absurd h h1, fun _ => ⟨L₂, rfl, by rw [← hH]; exact hS⟩⟩, ?_⟩
      exact RunState.eq_mk rfl rfl (fun q => by simp only [hh, hcl]) (by rw [hL, List.append_assoc])
        hD' hdl hraw hrv hmk hpd (fun q => by simp only [hm, hcl]) hmt hft hcw

/-- The release's domains, from `ReleaseDom`, at the states the walk
reaches, with no inner step; the end `ReleaseEntry`. -/
theorem ApplyDomWalk.release {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {f : Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {K : RunState → Prop}
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed)) (hf1 : 1 ≤ s.mine f)
    (hRD : ReleaseDom Q₀ s.g f hdr fn ar fixed)
    (hK : ∀ u, ApplyReady A Q hf u → ReleaseEntry s f fixed u.g.V u.g.rd u → K u) :
    ApplyDomWalk A Q₀ Q hf E (ApplyReleaseProg f (hdr, .closure fn ar fixed)) s K := by
  refine ApplyDomWalk.of_ready fun hr => ?_
  obtain ⟨hd, hl, -, -⟩ := hr
  have hlaid : hdr.rc ≠ 1 → IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun _ w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  have hcl := closure_refs_count_eq fn ar fixed
  by_cases h1 : hdr.rc = 1
  · simp only [ApplyReleaseProg, h1, ↓reduceIte]
    intro _ t hp
    obtain ⟨hso, hab, hQf⟩ := hRD.1 h1
    refine ⟨fun o ho' => by rw [ho] at ho'; cases ho'; exact ⟨hso, hab, hQf⟩, fun u hP hru _ => hK u hru ?_⟩
    obtain ⟨o, ho', rfl⟩ := hP
    rw [ho] at ho'; cases ho'
    refine ⟨⟨hdr, fn, ar, ho⟩, ⟨hdr, fn, ar, fixed, ho, by rw [iteT h1]; exact hp⟩, [],
      ⟨_, ho, fun _ => rfl, fun h => absurd h1 h⟩, ?_⟩
    exact RunState.eq_mk rfl rfl (fun q => by simp only [hcl]) (by simp) rfl rfl rfl rfl rfl rfl
      (fun q => by simp only [hcl]) rfl rfl rfl
  · simp only [ApplyReleaseProg, h1, ↓reduceIte]
    obtain ⟨hQw, hQf', hfx⟩ := hRD.2 h1
    refine ApplyDomWalk.append (ApplyDomWalk.incs _ s (hlaid h1) hQw fun u₂ _ hend => ?_)
    intro _ t hp
    obtain ⟨hinc, hh, hL, hm, hD', hdl, hraw, hrv, hmk, hpd, hmt, hft, hcw⟩ := hend
    have hH : u₂.g.V.heap = s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs := by
      rw [hinc.1]; rfl
    have hB : u₂.g.V.blocks = s.g.V.blocks := by rw [hinc.1]
    refine ⟨ReleaseDom.dropDom hd hl hf1 ho hQw hQf' hfx hH hB, fun u hP hru _ => hK u hru ?_⟩
    obtain ⟨L₂, hS, rfl⟩ := hP
    refine ⟨⟨hdr, fn, ar, ho⟩, ⟨hdr, fn, ar, fixed, ho, by rw [iteF h1]; exact ⟨_, _, hinc, hp⟩⟩,
      incEachList s.g.V.heap (ObjBody.closure fn ar fixed).refs ++ L₂,
      ⟨_, ho, fun h => absurd h h1, fun _ => ⟨L₂, rfl, by rw [← hH]; exact hS⟩⟩, ?_⟩
    exact RunState.eq_mk rfl rfl (fun q => by simp only [hh, hcl]) (by rw [hL, List.append_assoc])
      hD' hdl hraw hrv hmk hpd (fun q => by simp only [hm, hcl]) hmt hft hcw

/-! ## `OverCall` and `OverReturn` -/

/-- `OverCall`'s operations (`ApplyPhaseProg`'s, for `.over`). -/
def ApplyOverProg (rf : Bool) (f : Nat) (hdr : ObjHdr) (fn ar : Nat) (fixed : List Nat) (n : Nat) :
    List ApplyPrim :=
  if rf then ApplyReleaseProg f (hdr, .closure fn ar fixed)
  else if hdr.rc = 1 then [.retire f n] else (ObjBody.closure fn ar fixed).refs.map .inc

theorem ApplyPhaseProg.over_eq (f : Nat) (d : ApplyTarget) (m : ApplySaved) (s : ApplySnap) :
    ApplyPhaseProg (.over f d m) s = some (ApplyOverProg m.rf f m.hdr d.fn d.ar d.fixed m.n) := by
  simp only [ApplyPhaseProg, ApplyOverProg]
  cases m.rf <;> by_cases h1 : m.hdr.rc = 1 <;> simp [h1]

/-- **`OverCall` is its operations in order**, with no inner step. -/
theorem OverCall.toSteps {E : RuntimeEnv A} {rf : Bool} {f : Nat} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {n : Nat} {V V₀ : AllocView} {rd rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀) (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hlaid : hdr.rc ≠ 1 → IncLaid A V rd (ObjBody.closure fn ar fixed).refs) :
    ∃ log, ApplyPhaseLog.NoInner log ∧
      ApplyStepsI A E (ApplyOverProg rf f hdr fn ar fixed n) (V, rd) log (V₀, rd₀) := by
  unfold OverCall at h
  cases rf with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨hdr', fn', ar', fixed', ho', log, hn, hs⟩ :=
      ReleaseClosure.toSteps (E := E) h fun o ho'' => by rw [ho] at ho''; cases ho''; exact hlaid
    rw [ho] at ho'; cases ho'
    exact ⟨log, hn, by simpa [ApplyOverProg] using hs⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : hdr.rc = 1
    · rw [iteT h1] at h
      obtain ⟨hb, hn, hV, hrd⟩ := h
      rw [hV, hrd]
      refine ⟨[([], (V.retire f n, rd))], ApplyPhaseLog.NoInner.nil.cons, ?_⟩
      simp only [ApplyOverProg, h1, Bool.false_eq_true, ↓reduceIte]
      exact .cons ⟨hb, ⟨_, ho, hn⟩, rfl⟩ (.nil _)
    · rw [iteF h1] at h
      obtain ⟨log, hn, hs⟩ := IncEach.toSteps (E := E) h (hlaid h1)
      exact ⟨log, hn, by simpa [ApplyOverProg, h1] using hs⟩

/-- **`OverCall`'s operations in order, with no inner step, are
`OverCall`.** -/
theorem OverCall.ofSteps {E : RuntimeEnv A} {rf : Bool} {f : Nat} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {n : Nat} {V : AllocView} {rd : ByteReader} {log : ApplyPhaseLog} {t : ApplySnap}
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (h : ApplyStepsI A E (ApplyOverProg rf f hdr fn ar fixed n) (V, rd) log t)
    (hn : ApplyPhaseLog.NoInner log)
    (hlaid : hdr.rc ≠ 1 → IncLaid A V rd (ObjBody.closure fn ar fixed).refs) :
    OverCall rf f hdr fn ar fixed n V rd t.1 t.2 := by
  unfold OverCall
  cases rf with
  | true =>
    simp only [ApplyOverProg, ↓reduceIte] at h ⊢
    exact ReleaseClosure.ofSteps ho h hn hlaid
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : hdr.rc = 1
    · rw [iteT h1]
      simp only [ApplyOverProg, h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | cons hp hr =>
        cases hr
        obtain ⟨hg, -⟩ := hn.tail
        subst hg
        obtain ⟨hb, ⟨o, ho', hn'⟩, rfl⟩ := hp
        simp only [ApplyGap.endAt] at hb ho' ⊢
        rw [ho] at ho'; cases ho'
        exact ⟨hb, hn', by simp, by simp⟩
    · rw [iteF h1]
      simp only [ApplyOverProg, h1, Bool.false_eq_true, ↓reduceIte] at h
      exact IncEach.ofSteps h hn (hlaid h1)

/-- `lean_apply_m`'s release's end is `OverCall`'s. -/
theorem OverEntry.of_release {s u : RunState} {f : Nat} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {n : Nat} (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (h : ReleaseEntry s f fixed u.g.V u.g.rd u) : OverEntry s true f hdr fixed n u.g.V u.g.rd u := by
  obtain ⟨-, hRC, K, hK, he⟩ := h
  refine ⟨⟨fn, ar, ho, by simpa [OverCall] using hRC⟩, K, s.g.raw, s.mineTok,
    by simpa [OverSkips] using hK, .inl ⟨by simp, rfl, rfl⟩, ?_⟩
  rw [he]; simp

/-- An exclusive closure's retirement's end is `OverCall`'s. -/
theorem OverEntry.of_retire {E : RuntimeEnv A} {s u : RunState} {f : Nat} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {n : Nat} {t : ApplySnap} (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (h1 : hdr.rc = 1) (hp : ApplyPrimI A E (.retire f n) (s.g.V, s.g.rd) t)
    (hP : ApplyPrimPost (.retire f n) s t u) : OverEntry s false f hdr fixed n u.g.V u.g.rd u := by
  obtain ⟨hb, ⟨o', ho', hn⟩, rfl⟩ := hp
  rw [ho] at ho'; cases ho'
  obtain ⟨o, ho'', rfl⟩ := hP
  rw [ho] at ho''; cases ho''
  have hcl := closure_refs_count_eq fn ar fixed
  refine ⟨⟨fn, ar, ho, by simp only [OverCall, Bool.false_eq_true, ↓reduceIte, h1]; exact ⟨hb, hn, by simp, by simp⟩⟩,
    [], _, _, ⟨_, ho, by simp [h1]⟩, .inr ⟨rfl, h1, rfl, rfl⟩, ?_⟩
  exact RunState.eq_mk rfl rfl (fun q => by simp [hcl, h1]) (by simp) rfl rfl rfl rfl rfl rfl
    (fun q => by simp [hcl, h1]) rfl rfl rfl

/-- A shared closure's captures' increments' end is `OverCall`'s. -/
theorem OverEntry.of_incs {s u : RunState} {f : Nat} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {n : Nat} (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (h1 : hdr.rc ≠ 1) (h : ApplyIncsEnd (ObjBody.closure fn ar fixed).refs s u) :
    OverEntry s false f hdr fixed n u.g.V u.g.rd u := by
  obtain ⟨hinc, hh, hL, hm, hD', hdl, hraw, hrv, hmk, hpd, hmt, hft, hcw⟩ := h
  have hcl := closure_refs_count_eq fn ar fixed
  refine ⟨⟨fn, ar, ho, by simp only [OverCall, Bool.false_eq_true, ↓reduceIte, h1]; exact hinc⟩,
    incEachList s.g.V.heap (ObjBody.closure fn ar fixed).refs, s.g.raw, s.mineTok,
    ⟨_, ho, by simp [h1]⟩, .inl ⟨by simp [h1], rfl, rfl⟩, ?_⟩
  exact RunState.eq_mk rfl rfl (fun q => by simp [hh, hcl, h1]) hL hD' hdl hraw hrv hmk hpd
    (fun q => by simp [hm, hcl, h1]) hmt hft hcw

/-- `OverCall`'s post-states, with no inner step, compose to `OverEntry`. -/
theorem ApplyPostWalk.over {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {rf : Bool} {f : Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {n : Nat}
    {log : ApplyPhaseLog} {t : ApplySnap} {K : RunState → Prop} (hr : ApplyReady A Q hf s)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed)) (hf1 : 1 ≤ s.mine f)
    (h : ApplyStepsI A E (ApplyOverProg rf f hdr fn ar fixed n) (s.g.V, s.g.rd) log t)
    (hn : ApplyPhaseLog.NoInner log)
    (hK : ∀ u, ApplyReady A Q hf u → (u.g.V, u.g.rd) = t → OverEntry s rf f hdr fixed n u.g.V u.g.rd u →
      K u) :
    ApplyPostWalk A Q hf (ApplyOverProg rf f hdr fn ar fixed n) log s K := by
  have ⟨hd, hl, _⟩ := hr
  have hlaid : hdr.rc ≠ 1 → IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun _ w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  cases rf with
  | true =>
    simp only [ApplyOverProg, ↓reduceIte] at h ⊢
    exact ApplyPostWalk.release hr ho hf1 h hn fun u hru ht he => hK u hru ht (OverEntry.of_release ho he)
  | false =>
    by_cases h1 : hdr.rc = 1
    · simp only [ApplyOverProg, h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h with
      | cons hp hr' =>
        cases hr'
        obtain ⟨hg, -⟩ := hn.tail
        subst hg
        exact ⟨rfl, fun _ u hP hru => hK u hru hP.snap (OverEntry.of_retire ho h1 hp hP)⟩
    · simp only [ApplyOverProg, h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ApplyPostWalk.incs _ s h hn (hlaid h1)
        (fun u hru ht he => hK u hru ht (OverEntry.of_incs ho h1 he)) hr

/-- `OverCall`'s domains, from A3d-3a's (`ApplyDomI`'s over arm), with no
inner step; the end `OverEntry`. -/
theorem ApplyDomWalk.over {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {s : RunState}
    {rf : Bool} {f : Nat} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} {n : Nat}
    {K : RunState → Prop}
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed)) (hf1 : 1 ≤ s.mine f)
    (hQf : hdr.rc = 1 → ¬ Q₀ f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧ (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hK : ∀ u, ApplyReady A Q hf u → OverEntry s rf f hdr fixed n u.g.V u.g.rd u → K u) :
    ApplyDomWalk A Q₀ Q hf E (ApplyOverProg rf f hdr fn ar fixed n) s K := by
  refine ApplyDomWalk.of_ready fun hr => ?_
  have ⟨hd, hl, _⟩ := hr
  have hlaid : hdr.rc ≠ 1 → IncLaid A s.g.V s.g.rd (ObjBody.closure fn ar fixed).refs :=
    fun _ w hw => ⟨(hd.incDomain hl hf1 ho hw).2.1, (hd.incDomain hl hf1 ho hw).2.2.1⟩
  cases rf with
  | true =>
    simp only [ApplyOverProg, ↓reduceIte]
    exact ApplyDomWalk.release ho hf1
      ⟨fun h1 => ⟨(hex h1).1, (hex h1).2 rfl, hQf h1⟩,
        fun h1 => ⟨hws h1, (hdrop rfl h1).1, (hdrop rfl h1).2⟩⟩
      fun u hru he => hK u hru (OverEntry.of_release ho he)
  | false =>
    by_cases h1 : hdr.rc = 1
    · simp only [ApplyOverProg, h1, Bool.false_eq_true, ↓reduceIte]
      intro _ t hp
      exact ⟨⟨(hex h1).1, hQf h1⟩, fun u hP hru _ => hK u hru (OverEntry.of_retire ho h1 hp hP)⟩
    · simp only [ApplyOverProg, h1, Bool.false_eq_true, ↓reduceIte]
      exact ApplyDomWalk.incs _ s (hlaid h1) (hws h1)
        fun u hru he => hK u hru (OverEntry.of_incs ho h1 he)

/-- **`OverReturn` is its operation**, the cleanup's (at most one, no
inner step). -/
theorem OverReturn.toPhaseS {E : RuntimeEnv A} {f : Nat} {m : ApplySaved} {V V' : AllocView}
    {rd rd' : ByteReader} (h : OverReturn m.rf f m.hdr m.n m.bytes V rd V' rd') :
    ∃ log, ApplyPhaseLog.NoInner log ∧ ApplyPhaseS A E (.cleanup f m) (V, rd) log (.ok (V', rd')) := by
  unfold OverReturn at h
  cases hrf : m.rf with
  | true =>
    rw [hrf] at h
    simp only [↓reduceIte] at h
    obtain ⟨hV, hrd⟩ := h
    rw [hV, hrd]
    exact ⟨[], .nil, [], (V, rd), by simp [ApplyPhaseProg, hrf], rfl, by simp, .nil _,
      fun _ _ _ h => by cases h⟩
  | false =>
    rw [hrf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : m.hdr.rc = 1
    · rw [iteT h1] at h
      exact ⟨[([], (V', rd'))], ApplyPhaseLog.NoInner.nil.cons, _, (V', rd'),
        by simp [ApplyPhaseProg, hrf, h1], rfl, by simp,
        ApplyStepsI.cons (p := .freeRetired f m.n m.bytes) h (.nil _), fun _ _ _ h => by cases h⟩
    · rw [iteF h1] at h
      exact ⟨[([], (V', rd'))], ApplyPhaseLog.NoInner.nil.cons, _, (V', rd'),
        by simp [ApplyPhaseProg, hrf, h1], rfl, by simp,
        ApplyStepsI.cons (p := .dec f) h (.nil _), fun _ _ _ h => by cases h⟩

end LeanObjectModel
