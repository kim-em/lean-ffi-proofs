/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnRuns

/-!
# A callee's run nested in its caller's (milestone 5)

A call's run (`GRun` of `OwnStep`s and `OtherStep`s) is relative to its
caller's frame: the references `hf` the suspended callers hold, which
the call may read through and no other thread consumes, and their tokens
(`RunState.hfTok`). When the call calls code (a closure's, through
`lean_apply_*`), that code runs as a call of its own whose frame is
bigger: the caller's frame, plus whatever the calling call keeps over
the call. The relabelling is explicit:

- `RunState.callee σ a`: the callee's entry from the caller's state `σ`,
  passing the references `a` (at most the caller's): the same global
  state; the callee holds `a` and no token; the caller's tokens join its
  caller's (`hfTok`);
- `RunState.calleeHf hf σ a`: the callee's frame references, the
  caller's `hf` plus what the caller keeps (`σ.mine - a`);
- `RunState.resume σ a t`: a callee state `t` seen from the caller: what
  the caller kept and its tokens added back to the callee's, the
  caller's own frame tokens restored.

`σ.resume a (σ.callee a) = σ` (`RunState.resume_callee`). The sums the
rules read are the same on both sides (`t.mine + calleeHf =
(σ.resume a t).mine + hf`), so what the call reaches, what the other
threads reach and what it may see are the same sets
(`Accessible.resume`, `CallAccessible.resume`, `Visible.resume`), and
what the caller's frame retains is retained by the callee's
(`Retained.mono`): every callee step is a step of the caller
(`OwnStep.resume`, `OtherStep.resume`), so the callee's whole run is a
run of the caller's (`GRun.nest`), from a caller state of the
discipline whose kept references to its protected objects are committed
(the callee's `Discipline.committed` asks it of its frame,
`Discipline.callee`).

Nothing here is trusted but the three relabelling definitions, which
are statement-level (docs/TRUST.md).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The relabelling -/

/-- The frame references of a callee called from `σ` with `a`: its
caller's frame `hf` and what the caller keeps over the call. -/
def RunState.calleeHf (hf : Nat → Nat) (σ : RunState) (a : Nat → Nat) : Nat → Nat :=
  fun q => hf q + (σ.mine q - a q)

/-- The entry state of a callee called from `σ` with the references `a`:
the same global state; the callee holds `a` and no storage token; the
caller's tokens are among its frame's. -/
def RunState.callee (σ : RunState) (a : Nat → Nat) : RunState :=
  ⟨σ.g, a, fun _ => False, fun b => σ.hfTok b ∨ σ.mineTok b⟩

/-- A state `t` of a callee called from `σ` with `a`, seen from the
caller: the same global state; the caller holds the callee's references
and what it kept over the call, the callee's tokens and its own; its
frame's tokens are its caller's. -/
def RunState.resume (σ : RunState) (a : Nat → Nat) (t : RunState) : RunState :=
  ⟨t.g, fun q => t.mine q + (σ.mine q - a q), fun b => t.mineTok b ∨ σ.mineTok b, σ.hfTok⟩

/-- Resuming at the callee's entry is the caller's state. -/
theorem RunState.resume_callee {σ : RunState} {a : Nat → Nat} (ha : ∀ q, a q ≤ σ.mine q) :
    σ.resume a (σ.callee a) = σ := by
  obtain ⟨g, mine, mt, ht⟩ := σ
  simp only [RunState.resume, RunState.callee, RunState.mk.injEq, true_and, and_true]
  refine ⟨funext fun q => ?_, funext fun b => propext ⟨fun h => h.resolve_left id, .inr⟩⟩
  have := ha q; simp only at this; omega

/-- The sums the rules read are the same seen from either side. -/
theorem RunState.resume_sum (hf : Nat → Nat) (σ : RunState) (a : Nat → Nat) (t : RunState) (q : Nat) :
    (σ.resume a t).mine q + hf q = t.mine q + σ.calleeHf hf a q := by
  simp only [RunState.resume, RunState.calleeHf]; omega

theorem Accessible.resume {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} (t : RunState) :
    Accessible hf (σ.resume a t) = Accessible (σ.calleeHf hf a) t := by
  unfold Accessible
  simp only [RunState.resume_sum]
  rfl

theorem CallAccessible.resume {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} (t : RunState) :
    CallAccessible hf (σ.resume a t) = CallAccessible (σ.calleeHf hf a) t := by
  unfold CallAccessible
  simp only [RunState.resume_sum]
  rfl

theorem Visible.resume {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} (t : RunState) :
    Visible hf (σ.resume a t) = Visible (σ.calleeHf hf a) t := by
  unfold Visible
  simp only [RunState.resume_sum]
  rfl

theorem RunState.Laid.resume_iff {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} (t : RunState) :
    (σ.resume a t).Laid A hf ↔ t.Laid A (σ.calleeHf hf a) := by
  unfold RunState.Laid
  rw [Visible.resume]
  rfl

/-- What a frame retains a bigger frame retains. -/
theorem Retained.mono {hf hf' : Nat → Nat} {g : GState} (hle : ∀ q, hf q ≤ hf' q) {x : Nat}
    (h : Retained hf g x) : Retained hf' g x :=
  h.trans_roots fun r hr => .root (Nat.le_trans hr (hle r))

/-- Another thread's step relative to a bigger frame and more protected
objects is one relative to a smaller frame and fewer: only a marking and
a slot operation read them, and they may not act on what is protected or
what the frame retains. -/
theorem EnvStep.frame_mono {Q Q' : Nat → Prop} {hf hf' c p : Nat → Nat} {s s' : GState}
    (hQ : ∀ x, Q x → Q' x) (hle : ∀ q, hf q ≤ hf' q) (h : EnvStep A Q' hf' c p s s') :
    EnvStep A Q hf c p s s' := by
  cases h with
  | prim h => exact .prim h
  | mark h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .mark h1 h2 h3 (fun x hx hq => h4 x hx (hQ x hq)) h5 h6 h7 h8
  | assumed h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
    exact .assumed h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  | write h1 h2 h3 h4 h5 =>
    apply EnvStep.write h1 h2 h3 (fun hq => h4 (hQ _ hq)) (fun hr => h5 (hr.mono hle)) <;>
      assumption
  | del h1 h2 h3 => exact .del h1 h2 h3
  | alloc h => exact .alloc h
  | slot h1 h2 h3 h4 h5 =>
    apply EnvStep.slot h1 h2 h3 (fun hq => h4 (hQ _ hq)) (fun hr => h5 (hr.mono hle)) <;>
      assumption

/-! ## Each step of the callee is one of the caller -/

/-- **A callee's own step is its caller's own step.** From a callee state
of the discipline (its tokens partitioned: a caller's token, among its
frame's, is a token and not the callee's), a step of the callee, with
the callee's frame, is one of the caller's, seen through `resume`: it
consumes only the callee's references (so the caller's), reaches what
the caller reaches, and keeps every token but the callee's, the
caller's kept ones included. -/
theorem OwnStep.resume {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t t' : RunState} (hQ : ∀ x, Q x → Q' x) (h : OwnStep A Q' (σ.calleeHf hf a) c p t t')
    (hd : Discipline Q' (σ.calleeHf hf a) t) (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OwnStep A Q hf c p (σ.resume a t) (σ.resume a t') := by
  cases h with
  | prim step stQ consumed mine access mineTok hfTok =>
    refine .prim step (fun x o hq => stQ x o (hQ x hq)) (fun q => Nat.le_trans (consumed q) (Nat.le_add_right _ _)) ?_
      (fun x hx => by rw [CallAccessible.resume]; exact access x hx) ?_ rfl
    · funext q; simp only [RunState.resume, mine]; have := consumed q; omega
    · simp only [RunState.resume, mineTok]
  | alloc step consumed mine others mineTok hfTok reads stQ =>
    have hkeep : ∀ b, σ.mineTok b → b ∈ t'.g.raw ++ t'.g.resv := fun b hm => by
      have hb : b ∈ t.g.raw ++ t.g.resv := hd.tokens.2 b (.inr (by rw [hht]; exact .inr hm))
      have hn : ¬ t.mineTok b := fun h => hd.tokens.1 b h (by rw [hht]; exact .inr hm)
      have := (others b hb hn).1
      exact List.count_pos_iff.mp (by rw [this]; exact List.count_pos_iff.mpr hb)
    refine .alloc step (fun q => Nat.le_trans (consumed q) (Nat.le_add_right _ _)) ?_
      (fun b hb hn => others b hb fun h => hn (.inl h)) ?_ rfl reads
      (fun x o hq => stQ x o (hQ x hq))
    · funext q; simp only [RunState.resume, mine]; have := consumed q; omega
    · funext b
      simp only [RunState.resume, mineTok]
      apply propext
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨h1.elim (fun h => .inl (.inl h)) .inr, h2⟩
        · exact ⟨.inl (.inr h), hkeep b h⟩
      · rintro ⟨(h1 | h1) | h1, h2⟩
        · exact .inl ⟨.inl h1, h2⟩
        · exact .inr h1
        · exact .inl ⟨.inr h1, h2⟩

/-- **Another thread's step relative to the callee's frame is one
relative to the caller's**, seen through `resume`: the sums it reads are
the same, the caller's frame retains less than the callee's, and the
tokens it keeps (the callee's and its frame's) are the caller's and its
frame's. -/
theorem OtherStep.resume {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t t' : RunState} (hQ : ∀ x, Q x → Q' x) (h : OtherStep A Q' (σ.calleeHf hf a) c p t t')
    (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OtherStep A Q hf c p (σ.resume a t) (σ.resume a t') where
  step := h.step.frame_mono hQ fun q => Nat.le_add_right _ _
  notCall q := by
    have := h.notCall q; have := RunState.resume_sum hf σ a t q
    show c q + (σ.resume a t).mine q + hf q ≤ t.g.held q; omega
  notPending q hq hpos := by
    have := h.notPending q (hQ q hq) (by simp only [RunState.calleeHf]; omega)
    have := RunState.resume_sum hf σ a t q
    show c q + (σ.resume a t).mine q + hf q + t.g.L.count (.incPending q) ≤ t.g.held q; omega
  mine_eq := by simp only [RunState.resume, h.mine_eq]
  access x hx := by
    rw [Accessible.resume]; exact h.access x hx
  stores x o' y hx hlt := by
    rw [Accessible.resume]; exact h.stores x o' y hx hlt
  notHeld x o hx hrc hne := by
    have := h.notHeld x o hx hrc hne; have := RunState.resume_sum hf σ a t x; omega
  visibleGain x o o' y hx hx' hlt hu hv := by
    rw [Visible.resume] at hv ⊢; exact h.visibleGain x o o' y hx hx' hlt hu hv
  mineTok_eq := by simp only [RunState.resume, h.mineTok_eq]
  hfTok_eq := rfl
  tokens b hb := h.tokens b (by
    rw [hht]; simp only [RunState.resume] at hb
    rcases hb with (hb | hb) | hb
    · exact .inl hb
    · exact .inr (.inr hb)
    · exact .inr (.inl hb))
  staleRule y z hyD hy hne := by
    rw [Accessible.resume, Visible.resume]; exact h.staleRule y z hyD hy hne

/-! ## The callee's run is the caller's -/

/-- A callee's run, from a callee state of the discipline whose frame's
tokens are the caller's frame's and the caller's, is a run of the
caller's, seen through `resume` at every state. The callee may protect
more than the caller (`Q ⊆ Q'`): its steps then change fewer objects,
and the other threads' steps in its run act on fewer. -/
theorem GRun.resume {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t t' : RunState} (hQ : ∀ x, Q x → Q' x)
    (h : GRun (OwnStep A Q' (σ.calleeHf hf a)) (OtherStep A Q' (σ.calleeHf hf a)) c p t t')
    (hd : Discipline Q' (σ.calleeHf hf a) t) (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    GRun (OwnStep A Q hf) (OtherStep A Q hf) c p (σ.resume a t) (σ.resume a t') := by
  induction h with
  | done => exact .done _
  | own hs _ ih =>
    exact .own (hs.resume hQ hd hht) (ih (hs.discipline hd).2.1
      (by rw [(hs.facts hd.inv).hfTok]; exact hht))
  | env hs _ ih =>
    exact .env (hs.resume hQ hht) (ih (hs.discipline hd).2.1 (by rw [hs.hfTok_eq]; exact hht))

/-- **The callee's discipline at its entry**, from the caller's: the
callee's frame holds what the caller's does and what the caller keeps,
whose references to the protected objects are committed (`hcom`, which
the callee's `Discipline.committed` asks of its frame and the caller's
asks only of the caller's frame); the callee holds no token, and the
caller's are its frame's. -/
theorem Discipline.callee {Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hcom : ∀ q, Q q → 0 < σ.mine q - a q →
      σ.mine q + hf q + σ.g.L.count (.incPending q) ≤ σ.g.held q) :
    Discipline Q (σ.calleeHf hf a) (σ.callee a) := by
  have hacc : Accessible (σ.calleeHf hf a) (σ.callee a) = Accessible hf σ := by
    rw [← Accessible.resume, RunState.resume_callee ha]
  have hvis : Visible (σ.calleeHf hf a) (σ.callee a) = Visible hf σ := by
    rw [← Visible.resume, RunState.resume_callee ha]
  have hsum : ∀ q, (σ.callee a).mine q + σ.calleeHf hf a q = σ.mine q + hf q := fun q => by
    have := RunState.resume_sum hf σ a (σ.callee a) q
    rw [RunState.resume_callee ha] at this; omega
  exact {
    inv := hd.inv
    held_ge := fun q => by rw [hsum]; exact hd.held_ge q
    committed := fun q hq hpos => by
      rw [hsum]
      by_cases h0 : 0 < hf q
      · exact hd.committed q hq h0
      · exact hcom q hq (by simp only [RunState.calleeHf] at hpos; omega)
    present := hd.present
    notDeleting := hd.notDeleting
    skipped := hd.skipped
    undercount := hd.undercount
    retained := fun x o hq hx hrc =>
      (hd.retained x o hq hx hrc).mono fun q => Nat.le_add_right _ _
    owned := fun x o hq hx hrc => by rw [hacc]; exact hd.owned x o hq hx hrc
    staleSource := fun y x hpos => by rw [hvis]; exact hd.staleSource y x hpos
    deletions := hd.deletions
    tokens := ⟨fun _ h => h.elim, fun b hb => hd.tokens.2 b (by
      simp only [RunState.callee] at hb
      rcases hb with hb | hb | hb
      · exact hb.elim
      · exact .inr hb
      · exact .inl hb)⟩ }

/-- **A callee's run nested in its caller's.** From a state `σ` of the
caller's discipline, a call passing the references `a` (at most the
caller's) whose kept references to the protected objects are committed:
every run of the callee from its entry (`σ.callee a`), with its frame
(`σ.calleeHf hf a`: the caller's and what the caller keeps), consuming
`c` and producing `p`, is a run of the caller's from `σ` to the
callee's end seen from the caller (`σ.resume a t`), consuming and
producing the same. The other threads' steps inside the callee's run are
other threads' steps of the caller's. -/
theorem GRun.nest {Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t : RunState} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hcom : ∀ q, Q q → 0 < σ.mine q - a q →
      σ.mine q + hf q + σ.g.L.count (.incPending q) ≤ σ.g.held q)
    (h : GRun (OwnStep A Q (σ.calleeHf hf a)) (OtherStep A Q (σ.calleeHf hf a)) c p
      (σ.callee a) t) :
    GRun (OwnStep A Q hf) (OtherStep A Q hf) c p σ (σ.resume a t) := by
  have := h.resume (fun _ h => h) (hd.callee ha hcom) rfl
  rwa [RunState.resume_callee ha] at this

end LeanObjectModel
