/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnRuns
public import LeanObjectModel.RelyAccess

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
(`OwnStepM.resume`, `OtherStep.resume`), so the callee's whole run is a
run of the caller's (`GRun.nest`), from any caller state of the
discipline (the callee's `Discipline.committed` asks of its frame what
the caller's asks of every object, `Discipline.callee`).

Nothing here is trusted but the relabelling definitions (`RunState.callee`,
`RunState.calleeHf`, `RunState.resume`, `RunStep.resume`) and `LoanTrace`, which
are statement-level (docs/TRUST.md).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The relabelling -/

/-- The frame references of a callee called from `σ` with `a`: its
caller's frame `hf` and what the caller keeps over the call. -/
def RunState.calleeHf (hf : Nat → Nat) (σ : RunState) (a : Nat → Nat) : Nat → Nat :=
  fun q => hf q + (σ.mine q - a q)

/-- **A nested call's levels are below its frame**: the callee's frame
holds its caller's (`RunState.calleeHf`), so pushing the caller's level
keeps every level's frame below the active one (`RetPolicy.FramesBelow`,
under which an update's `UpdateKeeps` is retention kept at every level,
`UpdateKeeps.iff_keeps`). -/
theorem RetPolicy.FramesBelow.callee {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} (hF : RetPolicy.FramesBelow hf Ψ) :
    RetPolicy.FramesBelow (σ.calleeHf hf a) ((Q, hf) :: Ψ) := fun P R hm q => by
  have hle : hf q ≤ σ.calleeHf hf a q := Nat.le_add_right _ _
  rcases List.mem_cons.mp hm with e | hm
  · cases e; exact hle
  · exact Nat.le_trans (hF P R hm q) hle

/-- The empty policy's levels are below any frame. -/
theorem RetPolicy.FramesBelow.nil (hf : Nat → Nat) : RetPolicy.FramesBelow hf [] :=
  fun _ _ h => nomatch h

/-- The entry state of a callee called from `σ` with the references `a`:
the same global state; the callee holds `a` and no storage token; the
caller's tokens are among its frame's; the callee has no get window open
(a call is made outside the caller's window: the caller's thread is
between `lean_st_ref_get`'s exchanges only inside that function, which
calls nothing, src/runtime/io.cpp:1531-1547 at the pin 4b0b4e96). -/
def RunState.callee (σ : RunState) (a : Nat → Nat) : RunState :=
  ⟨σ.g, a, fun _ => False, fun b => σ.hfTok b ∨ σ.mineTok b, none⟩

/-- A state `t` of a callee called from `σ` with `a`, seen from the
caller: the same global state; the caller holds the callee's references
and what it kept over the call, the callee's tokens and its own; its
frame's tokens are its caller's; the thread's get window is the callee's
while one is open (`t.callWin`), and the caller's otherwise. The caller
calls outside its own window (`RunState.callee`), so while the callee runs
the window seen from the caller is the callee's, and once the callee's is
closed (at its return, which `lean_st_ref_get` makes only after its
restore, io.cpp:1542-1545 at the pin 4b0b4e96) the caller's value comes
back. -/
def RunState.resume (σ : RunState) (a : Nat → Nat) (t : RunState) : RunState :=
  ⟨t.g, fun q => t.mine q + (σ.mine q - a q), fun b => t.mineTok b ∨ σ.mineTok b, σ.hfTok,
    t.callWin.or σ.callWin⟩

/-- Resuming at the callee's entry is the caller's state. -/
theorem RunState.resume_callee {σ : RunState} {a : Nat → Nat} (ha : ∀ q, a q ≤ σ.mine q) :
    σ.resume a (σ.callee a) = σ := by
  obtain ⟨g, mine, mt, ht, cw⟩ := σ
  simp only [RunState.resume, RunState.callee, RunState.mk.injEq, true_and, and_true, Option.none_or]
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

theorem OtherAccessible.resume {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} (t : RunState) :
    OtherAccessible hf (σ.resume a t) = OtherAccessible (σ.calleeHf hf a) t := by
  unfold OtherAccessible
  simp only [RunState.resume_sum]
  rfl

theorem DelAccess.resume {σ : RunState} {a : Nat → Nat} (t : RunState) :
    DelAccess (σ.resume a t) = DelAccess t := rfl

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

/-- More of the caller's references retain more, reading open get windows
as their slots. -/
theorem LRetained.mono {hf hf' : Nat → Nat} {g : GState} (hle : ∀ q, hf q ≤ hf' q) {x : Nat}
    (h : LRetained hf g x) : LRetained hf' g x :=
  h.trans_roots fun r hr => .root (Nat.le_trans hr (hle r))

/-- Another thread's step relative to a bigger frame and more protected
objects is one relative to a smaller frame and fewer, when the smaller
one's level and policy are among the bigger one's: only a marking, a
slot operation and an update read the frame and the protected objects,
the first two not acting on what is protected or what the frame
retains; a ref's
exchange keeps what each level of the policy retains (`RefSwapOK`), and
an update what each level its frame guard checks retains
(`EnvStepP.update`'s `UpdateKeeps`: a level of the smaller policy
holding the updated object no more than the smaller frame holds it no
more than the bigger one, `UpdateKeeps.mono`; every level, when the
policy is `RetPolicy.FramesBelow` its frame, `UpdateKeeps.iff_keeps`). -/
theorem EnvStepP.frame_mono {P : Nat → Prop} {Ψ' : RetPolicy} {Q Q' : Nat → Prop} {hf hf' c p : Nat → Nat}
    {s s' : GState} (hQ : ∀ x, Q x → Q' x) (hle : ∀ q, hf q ≤ hf' q)
    (hs : RetPolicy.Below ((Q, hf) :: Ψ) ((Q', hf') :: Ψ')) (h : EnvStepP A Ψ' Q' P hf' c p s s') :
    EnvStepP A Ψ Q P hf c p s s' := by
  cases h with
  | prim h => exact .prim h
  | stale h => exact .stale h
  | pending h hq => exact .pending h fun x w b l hc hx => hq x w b l hc (hQ x hx)
  | mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .mark h1 h2 h3 (fun x hx hq => h4 x hx (hQ x hq)) h5 h6 h7 h8 h9 h10 h11
  | assumed h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
    exact .assumed h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  | write h1 h2 h3 h4 h5 =>
    apply EnvStepP.write h1 h2 h3 (fun hq => h4 (hQ _ hq)) (h5.imp (fun h hr => h (LRetained.mono hle hr)) (Or.imp_right (RefSwapOK.mono hs))) <;>
      assumption
  | del h1 h2 h3 h4 h5 => exact .del h1 h2 h3 h4 h5
  | alloc h h' h'' => exact .alloc h h' h''
  | slot h1 h2 h3 h4 h5 =>
    apply EnvStepP.slot h1 h2 h3 (fun hq => h4 (hQ _ hq)) (fun hr => h5 (LRetained.mono hle hr)) <;>
      assumption
  | walk h =>
    -- a split marking's step names `Q` in what it reserves: fewer protected objects, fewer
    -- constraints
    exact .walk (h.mono hQ)
  | update h hk =>
    -- an update keeps what each level its guard checks retains (`UpdateKeeps`): a level of the
    -- smaller policy (`hs`) holding no more of `y` than the smaller frame holds no more than the
    -- bigger one (`hle`); and it asks less of fewer protected objects
    exact .update (h.mono hQ) (hk.mono (hle _) hs)
  | cleanup h => exact .cleanup h

/-- `EnvStep.frame_mono` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.frame_mono {Ψ' : RetPolicy} {Q Q' : Nat → Prop} {hf hf' c p : Nat → Nat}
    {s s' : GState} (hQ : ∀ x, Q x → Q' x) (hle : ∀ q, hf q ≤ hf' q)
    (hs : RetPolicy.Below ((Q, hf) :: Ψ) ((Q', hf') :: Ψ')) (h : EnvStep A Ψ' Q' hf' c p s s') :
    EnvStep A Ψ Q hf c p s s' :=
  EnvStepP.frame_mono (P := fun _ => False) hQ hle hs h

/-! ## Each step of the callee is one of the caller -/

/-- **A callee's own step is its caller's own step.** From a callee state
of the discipline (its tokens partitioned: a caller's token, among its
frame's, is a token and not the callee's), a step of the callee, with
the callee's frame, is one of the caller's, seen through `resume`: it
consumes only the callee's references (so the caller's), reaches what
the caller reaches, and keeps every token but the callee's, the
caller's kept ones included. The discipline is asked only of the
tokens, so for any protected objects (`Q''`: a run whose own steps
protect fewer than its discipline, `GRun.callMut`'s, resumes too). The
callee's marking parks at most its references and its frame's
(`RunState.calleeHf`), which are the caller's and its frame's seen
through `resume`; what it reserves is checked against the own steps'
first index, fewer protected objects in the caller (`Q ⊆ Q'`, `hQ`;
`Qm ⊆ Qm'` is no longer read, the walk checking `Q₀`).
At a general run index `Pw`; `OwnStepM.resume` is its instance at `Pw = ⊥`. -/
theorem OwnStepM.resumeP {Pw : Nat → Prop} {Q Q' Q'' Qm Qm' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t t' : RunState} (hQ : ∀ x, Q x → Q' x) (_hQm : ∀ x, Qm x → Qm' x)
    (h : OwnStepM A ((Qm, hf) :: Ψ) Q' Qm' (σ.calleeHf hf a) c p t t') (hd : DisciplineP Q'' Pw (σ.calleeHf hf a) t) (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OwnStepM A Ψ Q Qm hf c p (σ.resume a t) (σ.resume a t') := by
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    refine .prim step (fun x o hq => stQ x o (hQ x hq)) (fun q => Nat.le_trans (consumed q) (Nat.le_add_right _ _)) ?_
      (fun x hx => by rw [CallAccessible.resume]; exact access x hx) ?_ rfl idle
    · funext q; simp only [RunState.resume, mine]; have := consumed q; omega
    · simp only [RunState.resume, mineTok]
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    have hkeep : ∀ b, σ.mineTok b → b ∈ t'.g.raw ++ t'.g.resv := fun b hm => by
      have hb : b ∈ t.g.raw ++ t.g.resv := hd.tokens.2 b (.inr (by rw [hht]; exact .inr hm))
      have hn : ¬ t.mineTok b := fun h => hd.tokens.1 b h (by rw [hht]; exact .inr hm)
      have := (others b hb hn).1
      exact List.count_pos_iff.mp (by rw [this]; exact List.count_pos_iff.mpr hb)
    refine .alloc step (fun q => Nat.le_trans (consumed q) (Nat.le_add_right _ _)) ?_
      (fun b hb hn => others b hb fun h => hn (.inl h)) ?_ rfl reads
      (fun x o hq => stQ x o (hQ x hq)) marks idle pend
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
  | @update y _ _ step own priv consumed mine mineTok hfTok idle keeps =>
    -- the callee's update keeps what the caller's policy asks: the caller's level and the
    -- levels below it are the callee's policy's tail, and what the caller's frame holds of the
    -- object the callee's does (`RunState.calleeHf`)
    refine .update (step.mono hQ) ?_ ?_ (fun q => Nat.le_trans (consumed q) (Nat.le_add_right _ _))
      ?_ ?_ rfl idle (keeps.mono (show hf y ≤ σ.calleeHf hf a y from Nat.le_add_right _ _) fun P R hm => ⟨P, List.mem_cons_of_mem _ hm, fun _ h => h⟩)
    · have := consumed y
      rcases own with own | own | ⟨hr, z, hzy, hz, he⟩
      rotate_left 2
      · refine .inr (.inr ⟨hr, z, hzy, ?_, he⟩)
        rw [CallAccessible.resume]; exact hz
      all_goals simp only [RunState.resume, RunState.calleeHf] at own ⊢
      · exact .inl (by omega)
      · obtain ⟨size, w, hb, hpos⟩ := own
        by_cases h0 : 0 < hf y
        · exact .inr (.inl ⟨size, w, hb, h0⟩)
        · exact .inl (by omega)
    · rw [Accessible.resume, DelAccess.resume]; exact priv
    · funext q; simp only [RunState.resume, mine]; have := consumed q; omega
    · simp only [RunState.resume, mineTok]
  | thunk obj write isThunk shared notQ notD noStale reach view hc hp consumed consumedHeld mine held
      publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok idle pend =>
    refine .thunk obj write isThunk shared (fun hq => notQ (hQ _ hq)) notD noStale
      (by rw [CallAccessible.resume]; exact reach) view hc hp
      (fun q => Nat.le_trans (consumed q) (Nat.le_add_right _ _)) consumedHeld ?_ held
      (fun z x hz hr => ?_) ledger D dels raw resv marks writes objAt stutter ?_ rfl idle pend
    · funext q; simp only [RunState.resume, mine]; have := consumed q; omega
    · exact publish z x hz hr
    · simp only [RunState.resume, mineTok]
  | refx hrefx =>
    obtain ⟨obj, write, ok, notQ, notD, noStale, reach, view, hc, hp, consumed, consumedHeld, mine,
        held, ledger, D, dels, raw, resv, marks, writes, objAt, stutter, mineTok, hfTok, idle,
        pend, words, noWin⟩ := hrefx
    -- the callee's exchange keeps what the caller's policy asks: the caller's level and the
    -- levels below it are the callee's policy's tail
    refine .refx ⟨obj, write, ok.mono fun P R hm => ⟨P, List.mem_cons_of_mem _ hm, fun _ h => h⟩,
      fun hq => notQ (hQ _ hq), notD, noStale,
      (by rw [CallAccessible.resume]; exact reach), view, hc, hp,
      fun q => Nat.le_trans (consumed q) (Nat.le_add_right _ _), consumedHeld, ?_, held,
      ledger, D, dels, raw, resv, marks, writes, objAt, stutter, ?_, rfl, idle, pend, words, noWin⟩
    · funext q; simp only [RunState.resume, mine]; have := consumed q; omega
    · simp only [RunState.resume, mineTok]
  | walk step others calls one mine mineTok _ c0 p0 =>
    -- the callee's marking parks the callee's references and its frame's, which the caller
    -- holds: its own and its frame's
    refine .walk (step.mono hQ) others (fun r hr hb => ?_) one ?_ ?_ rfl c0 p0
    · obtain ⟨h1, h2⟩ := calls r hr hb
      refine ⟨h1, fun q => ?_⟩
      have := h2 q; simp only [RunState.calleeHf] at this; simp only [RunState.resume]; omega
    · simp only [RunState.resume, mine]
    · simp only [RunState.resume, mineTok]

/-- **A callee's own step is its caller's own step.** From a callee state
of the discipline (its tokens partitioned: a caller's token, among its
frame's, is a token and not the callee's), a step of the callee, with
the callee's frame, is one of the caller's, seen through `resume`: it
consumes only the callee's references (so the caller's), reaches what
the caller reaches, and keeps every token but the callee's, the
caller's kept ones included. The discipline is asked only of the
tokens, so for any protected objects (`Q''`: a run whose own steps
protect fewer than its discipline, `GRun.callMut`'s, resumes too). The
callee's marking parks at most its references and its frame's
(`RunState.calleeHf`), which are the caller's and its frame's seen
through `resume`; what it reserves is checked against the own steps'
first index, fewer protected objects in the caller (`Q ⊆ Q'`, `hQ`;
`Qm ⊆ Qm'` is no longer read, the walk checking `Q₀`). -/
theorem OwnStepM.resume {Q Q' Q'' Qm Qm' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t t' : RunState} (hQ : ∀ x, Q x → Q' x) (_hQm : ∀ x, Qm x → Qm' x)
    (h : OwnStepM A ((Qm, hf) :: Ψ) Q' Qm' (σ.calleeHf hf a) c p t t') (hd : Discipline Q'' (σ.calleeHf hf a) t) (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OwnStepM A Ψ Q Qm hf c p (σ.resume a t) (σ.resume a t') :=
  OwnStepM.resumeP hQ _hQm h hd hht

/-- **Another thread's step relative to the callee's frame is one
relative to the caller's**, seen through `resume`: the sums it reads are
the same, the caller's frame retains less than the callee's, and the
tokens it keeps (the callee's and its frame's) are the caller's and its
frame's. The callee's policy is the caller's level on the caller's
policy: a ref's exchange in the callee's run keeps what the caller's
frame retains.
At a general run index `Pw`; `OtherStep.resume` is its instance at `Pw = ⊥`. -/
theorem OtherStepP.resume {Pw : Nat → Prop} {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t t' : RunState} (hQ : ∀ x, Q x → Q' x)
    (h : OtherStepP A ((Q, hf) :: Ψ) Q' Pw (σ.calleeHf hf a) c p t t')
    (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OtherStepP A Ψ Q Pw hf c p (σ.resume a t) (σ.resume a t') where
  step := h.step.frame_mono hQ (fun q => Nat.le_add_right _ _) fun P R hm => ⟨P, .tail _ hm, fun _ h => h⟩
  notCall q := by
    have := h.notCall q; have := RunState.resume_sum hf σ a t q
    show c q + (σ.resume a t).mine q + hf q + t'.g.markHeld q ≤ t.g.held q
    omega
  notPending q := by
    have := h.notPending q
    have := RunState.resume_sum hf σ a t q
    show c q + (σ.resume a t).mine q + hf q + t'.g.markHeld q + t'.g.pendHeld q +
      t.g.L.count (.incPending q) ≤ t.g.held q +
        min (p q + (t.g.L.count (.incPending q) - t'.g.L.count (.incPending q)))
          (t'.g.winHeld q - t.g.winHeld q)
    omega
  mine_eq := by simp only [RunState.resume, h.mine_eq]
  access x hx := by
    rw [OtherAccessible.resume]
    rcases h.access x hx with h0 | h0 | h0 | ⟨hw, hr⟩ | h0
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr (.inl h0))
    · exact .inr (.inr (.inr (.inl ⟨hw.mono hQ, hr⟩)))
    · exact .inr (.inr (.inr (.inr h0)))
  stores x o' y hx hlt := by
    rw [OtherAccessible.resume]; exact h.stores x o' y hx hlt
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
    rw [OtherAccessible.resume, Visible.resume]; exact h.staleRule y z hyD hy hne
  reserved x hx hch := (h.reserved x hx hch).imp (fun hw => hw.mono hQ) id
  newReserved x hx hn := by rw [Visible.resume]; exact h.newReserved x hx hn
  writerFrame := h.writerFrame
  callMarks := h.callMarks
  pend_eq := h.pend_eq
  pendFrame := h.pendFrame
  noCallLoan := h.noCallLoan

/-- **Another thread's step relative to the callee's frame is one
relative to the caller's**, seen through `resume`: the sums it reads are
the same, the caller's frame retains less than the callee's, and the
tokens it keeps (the callee's and its frame's) are the caller's and its
frame's. The callee's policy is the caller's level on the caller's
policy: a ref's exchange in the callee's run keeps what the caller's
frame retains. -/
theorem OtherStep.resume {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t t' : RunState} (hQ : ∀ x, Q x → Q' x)
    (h : OtherStep A ((Q, hf) :: Ψ) Q' (σ.calleeHf hf a) c p t t')
    (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    OtherStep A Ψ Q hf c p (σ.resume a t) (σ.resume a t') where
  step := (OtherStepP.resume hQ h hht).step
  notCall := (OtherStepP.resume hQ h hht).notCall
  notPending := (OtherStepP.resume hQ h hht).notPending
  mine_eq := (OtherStepP.resume hQ h hht).mine_eq
  access := (OtherStepP.resume hQ h hht).access
  stores := (OtherStepP.resume hQ h hht).stores
  notHeld := (OtherStepP.resume hQ h hht).notHeld
  visibleGain := (OtherStepP.resume hQ h hht).visibleGain
  mineTok_eq := (OtherStepP.resume hQ h hht).mineTok_eq
  hfTok_eq := (OtherStepP.resume hQ h hht).hfTok_eq
  tokens := (OtherStepP.resume hQ h hht).tokens
  staleRule := (OtherStepP.resume hQ h hht).staleRule
  reserved := (OtherStepP.resume hQ h hht).reserved
  newReserved := (OtherStepP.resume hQ h hht).newReserved
  writerFrame := (OtherStepP.resume hQ h hht).writerFrame
  callMarks := (OtherStepP.resume hQ h hht).callMarks
  pend_eq := (OtherStepP.resume hQ h hht).pend_eq
  pendFrame := (OtherStepP.resume hQ h hht).pendFrame
  noCallLoan := (OtherStepP.resume hQ h hht).noCallLoan

/-! ## The callee's run is the caller's -/

/-- A callee's run, from a callee state of the discipline whose frame's
tokens are the caller's frame's and the caller's, is a run of the
caller's, seen through `resume` at every state. The callee may protect
more than the caller (`Q ⊆ Q'`): its steps then change fewer objects,
and the other threads' steps in its run act on fewer. -/
theorem GRun.resume {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t t' : RunState} (hQ : ∀ x, Q x → Q' x)
    (h : GRun (OwnStep A ((Q, hf) :: Ψ) Q' (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q' (σ.calleeHf hf a)) c p t t')
    (hd : Discipline Q' (σ.calleeHf hf a) t) (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p (σ.resume a t) (σ.resume a t') := by
  induction h with
  | done => exact .done _
  | own hs _ ih =>
    exact .own (hs.resume hQ hQ hd hht) (ih (hs.discipline hd).2.1
      (by rw [hs.hfTok_eq hd.inv]; exact hht))
  | env hs _ ih =>
    exact .env (hs.resume hQ hht) (ih (hs.discipline hd).2.1 (by rw [hs.hfTok_eq]; exact hht))

/-- **The callee's discipline at its entry**, from the caller's: the
callee's frame holds what the caller's does and what the caller keeps,
so the callee's and its frame's references together are the caller's
and its frame's, which `Discipline.committed` asks to be committed
either way; the callee holds no token, and the caller's are its
frame's.
At a general run index `Pw`; `Discipline.callee` is its instance at `Pw = ⊥`. -/
theorem DisciplineP.callee {Pw : Nat → Prop} {Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    (hd : DisciplineP Q Pw hf σ) (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle) :
    DisciplineP Q Pw (σ.calleeHf hf a) (σ.callee a) := by
  have hacc : Accessible (σ.calleeHf hf a) (σ.callee a) = Accessible hf σ := by
    rw [← Accessible.resume, RunState.resume_callee ha]
  have hvis : Visible (σ.calleeHf hf a) (σ.callee a) = Visible hf σ := by
    rw [← Visible.resume, RunState.resume_callee ha]
  have hsum : ∀ q, (σ.callee a).mine q + σ.calleeHf hf a q = σ.mine q + hf q := fun q => by
    have := RunState.resume_sum hf σ a (σ.callee a) q
    rw [RunState.resume_callee ha] at this; omega
  exact {
    inv := hd.inv
    markHeld_le := fun q => by rw [hsum]; exact hd.markHeld_le q
    committed := fun q => by rw [hsum]; exact hd.committed q
    present := hd.present
    notDeleting := hd.notDeleting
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
      · exact .inl hb)⟩
    reserved := fun x hx => by rw [hvis]; exact hd.reserved x hx
    marked := hd.marked
    reservedLive := hd.reservedLive
    disjoint := hd.disjoint
    reservedPrivate := fun x hx => by
      rw [← OtherAccessible.resume (σ := σ) (a := a), RunState.resume_callee ha]
      exact hd.reservedPrivate x hx
    markedShared := hd.markedShared
    pendingEdge := ⟨hd.pendingEdge.ledger, hd.pendingEdge.dsts, hd.pendingEdge.wf,
      fun w hw => by rw [hvis]; exact hd.pendingEdge.hidden w hw⟩
    markedHidden := fun x hx => by
      rw [← OtherAccessible.resume (σ := σ) (a := a), ← CallAccessible.resume (σ := σ) (a := a),
        RunState.resume_callee ha]
      exact hd.markedHidden x hx
    callParked := fun q => by
      show σ.g.callParked q ≤ _; rw [GState.callParked_of_idle hidle]; exact Nat.zero_le _
    callMark := fun r hr hb => by rw [hidle r hr] at hb; cases hb
    callOne := hidle.callOne
    pendWF := hd.pendWF
    pendPublic := hd.pendPublic
    ledgerWF := hd.ledgerWF
    winNotQ := hd.winNotQ
    sharedClosed := hd.sharedClosed
    threadLocal := fun x o hca ho hu => by
      rw [← CallAccessible.resume (σ := σ) (a := a) (σ.callee a), RunState.resume_callee ha] at hca
      rw [← Accessible.resume (σ := σ) (a := a) (σ.callee a),
        ← DelAccess.resume (σ := σ) (a := a) (σ.callee a), RunState.resume_callee ha]
      exact hd.threadLocal x o hca ho hu
    noCallLoan := hd.noCallLoan }

/-- **The callee's discipline at its entry**, from the caller's: the
callee's frame holds what the caller's does and what the caller keeps,
so the callee's and its frame's references together are the caller's
and its frame's, which `Discipline.committed` asks to be committed
either way; the callee holds no token, and the caller's are its
frame's. -/
theorem Discipline.callee {Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle) :
    Discipline Q (σ.calleeHf hf a) (σ.callee a) :=
  DisciplineP.callee hd ha hidle

/-- **A callee's run nested in its caller's.** From a state `σ` of the
caller's discipline, a call passing the references `a` (at most the
caller's): every run of the callee from its entry (`σ.callee a`), with its frame
(`σ.calleeHf hf a`: the caller's and what the caller keeps), consuming
`c` and producing `p`, is a run of the caller's from `σ` to the
callee's end seen from the caller (`σ.resume a t`), consuming and
producing the same. The other threads' steps inside the callee's run are
other threads' steps of the caller's. -/
theorem GRun.nest {Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {t : RunState} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle)
    (h : GRun (OwnStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) c p
      (σ.callee a) t) :
    GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ (σ.resume a t) := by
  have := h.resume (fun _ h => h) (hd.callee ha hidle) rfl
  rwa [RunState.resume_callee ha] at this

/-- A loan the caller passes to its callee (`0 < a x`) is a loan of the
callee's at its entry. -/
theorem LoanLive.callee {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} {x : Nat} {o : Obj}
    (ha : ∀ q, a q ≤ σ.mine q) (hl : LoanLive hf σ x o) (hx : 0 < a x) :
    LoanLive (σ.calleeHf hf a) (σ.callee a) x o := by
  obtain ⟨ho, -, hna, hnd, hnr⟩ := hl
  refine ⟨ho, hx, fun h => hna ?_, fun h => hnd ?_, hnr⟩
  · rw [← RunState.resume_callee ha, Accessible.resume]; exact h
  · rw [← RunState.resume_callee ha, DelAccess.resume]; exact h

/-- A loan of the callee's is the caller's, seen through `resume`. -/
theorem LoanLive.resume {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} {t : RunState} {x : Nat}
    {o : Obj} (hl : LoanLive (σ.calleeHf hf a) t x o) : LoanLive hf (σ.resume a t) x o := by
  obtain ⟨ho, hm, hna, hnd, hnr⟩ := hl
  exact ⟨ho, by simp only [RunState.resume]; omega, by rw [Accessible.resume]; exact hna,
    by rw [DelAccess.resume]; exact hnd, hnr⟩

/-- **A loan along a run's trace** (trusted: docs/TRUST.md;
`TRun.loan`), from a state where it is live with the object `o` at
`a`: at each step of the trace `tr` (each entry's state the one after
it), either the loan is still live, the object there related to the one
before by an `InPlaceStep` (with no references of a caller's to floor
it) and, at another thread's step, the same, and the rest of the trace
is so too; or the step is the call's own (`own`) and the loan ends at
it, nothing being claimed of the rest. Only a trace that reaches `done`
without a `stop` shows the loan live throughout: after a `stop` the
call may take a reference back, live again at the end, which the trace
does not follow. A loan that ends is ended by the call. -/
inductive LoanTrace (hf : Nat → Nat) (a : Nat) : Obj → List RunStep → Prop
  | done (o : Obj) : LoanTrace hf a o []
  | live {o o₁ : Obj} {st : RunStep} {tr : List RunStep} : LoanLive hf st.post a o₁ →
      InPlaceStep 0 o o₁ → (st.own = false → o₁ = o) → LoanTrace hf a o₁ tr →
      LoanTrace hf a o (st :: tr)
  | stop {o : Obj} {st : RunStep} {tr : List RunStep} : st.own = true →
      (∀ o₁, ¬ LoanLive hf st.post a o₁) → LoanTrace hf a o (st :: tr)

/-- **The frame of an object the caller moves into the call** (an owned
argument: an exclusive constructor, array, scalar array or string, or a
ref, whose reference the call holds, `mine`, and the caller need not).
Along a traced run of the call among other threads, from a state of the
discipline, a live loan (`LoanLive`) is followed by `LoanTrace`: it
stays live, the object changed only by `InPlaceStep`s (its body only
by the call's in-place updates, its count only by the call's moves of
its references, unshared while single-threaded), until, if ever, one of
the call's own steps ends it (the call drops its last reference, the
object possibly freed or retired, or moves it into a slot); the other
threads' steps keep it (`OtherStep.loanLive`). After the loan ends the
trace claims nothing of the address, even if the call takes a
reference to the object back. -/
theorem TRun.loan {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {tr : List RunStep} {s s' : RunState}
    (h : TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p s s') (hd : Discipline Q hf s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) {a : Nat} {o : Obj}
    (hl : LoanLive hf s a o) : LoanTrace hf a o tr := by
  induction h generalizing o with
  | done => exact .done o
  | @own tr c₀ p₀ c' p' s s₁ s₂ hs _ ih =>
    have hd₁ := (hs.discipline_mut hQ₀ hM hd).2.1
    by_cases hlive : ∃ o₁, LoanLive hf s₁ a o₁
    · obtain ⟨o₁, hl₁⟩ := hlive
      exact .live hl₁ (hs.loanStep hd.inv hl.2.2.2.2 hl.1 hl₁.1) (fun h => nomatch h) (ih hd₁ hl₁)
    · exact .stop rfl fun o₁ h₁ => hlive ⟨o₁, h₁⟩
  | env hs _ ih =>
    have hl₁ := hs.loanLive hd hl
    exact .live hl₁ (InPlaceStep.refl _ _) (fun _ => rfl) (ih (hs.discipline hd).2.1 hl₁)

section MixedRuns

variable {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s₀ s' : RunState}

/-- The discipline for fewer protected objects: each of its conditions
on `Q` is asked of each object of `Q`, or (`reserved`, `markedHidden`)
says a reserved or marked object is none of `Q`.
At a general run index `P`; `Discipline.mono` is its instance at `P = ⊥`. -/
theorem DisciplineP.mono {Pw : Nat → Prop} {s : RunState} (hd : DisciplineP Q Pw hf s) (hQ₀ : ∀ a, Q₀ a → Q a) :
    DisciplineP Q₀ Pw hf s :=
  { hd with
    present := fun a hq => hd.present a (hQ₀ a hq)
    notDeleting := fun a hq => hd.notDeleting a (hQ₀ a hq)
    winNotQ := fun x w b l hm hq => hd.winNotQ x w b l hm (hQ₀ x hq)
    retained := fun a o hq => hd.retained a o (hQ₀ a hq)
    owned := fun a o hq => hd.owned a o (hQ₀ a hq)
    reserved := fun x hx => let ⟨h1, h2, h3⟩ := hd.reserved x hx
      ⟨h1, fun hc h => h2 hc (hQ₀ x h), h3⟩
    markedHidden := fun x hx => let ⟨h1, h2, h3, h4⟩ := hd.markedHidden x hx
      ⟨h1, fun hc h => h2 hc (hQ₀ x h), h3, h4⟩ }

/-- The discipline for fewer protected objects: each of its conditions
on `Q` is asked of each object of `Q`, or (`reserved`, `markedHidden`)
says a reserved or marked object is none of `Q`. -/
theorem Discipline.mono {s : RunState} (hd : Discipline Q hf s) (hQ₀ : ∀ a, Q₀ a → Q a) :
    Discipline Q₀ hf s :=
  DisciplineP.mono hd hQ₀

/-- **The layout survives a run whose own steps protect fewer objects**
(`GRun.callMut`'s runs: the call may update in place what the caller
lends it, outside `Q₀`): `GRun.laid` for them.
At a general run index `P`; `GRun.laidMut` is its instance at `P = ⊥`. -/
theorem GRun.laidMutP {Pw : Nat → Prop} (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p s₀ s')
    (hd : DisciplineP Q Pw hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hV : s₀.Laid A hf) : s'.Laid A hf := by
  induction h with
  | done => exact hV
  | own hs _ ih => exact ih (hs.discipline_mut hQ₀ hM hd).2.1 (hs.laidP (hd.mono hQ₀) hV)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.laid hd hV)

/-- **The layout survives a run whose own steps protect fewer objects**
(`GRun.callMut`'s runs: the call may update in place what the caller
lends it, outside `Q₀`): `GRun.laid` for them. -/
theorem GRun.laidMut (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hV : s₀.Laid A hf) : s'.Laid A hf :=
  GRun.laidMutP h hd hQ₀ hM hV

/-- **The storage tokens stay well formed along a run whose own steps
protect fewer objects** (`GRun.callMut`'s): `GRun.tokens` for them.
At a general run index `P`; `GRun.tokensMut` is its instance at `P = ⊥`. -/
theorem GRun.tokensMutP {Pw : Nat → Prop} (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p s₀ s')
    (hd : DisciplineP Q Pw hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hV : s₀.Laid A hf) (ht : s₀.g.TokensOK) : s'.g.TokensOK := by
  induction h with
  | done => exact ht
  | own hs _ ih =>
    exact ih (hs.discipline_mut hQ₀ hM hd).2.1 (hs.laidP (hd.mono hQ₀) hV) (hs.tokens hV ht)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.laid hd hV) (hs.1.tokens hV ht)

/-- **The storage tokens stay well formed along a run whose own steps
protect fewer objects** (`GRun.callMut`'s): `GRun.tokens` for them. -/
theorem GRun.tokensMut (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s₀ s')
    (hd : Discipline Q hf s₀) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    (hV : s₀.Laid A hf) (ht : s₀.g.TokensOK) : s'.g.TokensOK :=
  GRun.tokensMutP h hd hQ₀ hM hV ht

end MixedRuns

/-- Along a run of the discipline (`GRun.callMut`'s), the discipline
holds at every state of its trace. -/
theorem TRun.discipline_posts {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {tr : List RunStep}
    {s s' : RunState} (h : TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p s s')
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) :
    ∀ st ∈ tr, Discipline Q hf st.post := by
  induction h with
  | done => exact fun _ h => nomatch h
  | own hs _ ih =>
    have hd₁ := (hs.discipline_mut hQ₀ hM hd).2.1
    exact fun st hst => (List.mem_cons.mp hst).elim (fun e => e ▸ hd₁) (ih hd₁ st)
  | env hs _ ih =>
    have hd₁ := (hs.discipline hd).2.1
    exact fun st hst => (List.mem_cons.mp hst).elim (fun e => e ▸ hd₁) (ih hd₁ st)

/-- **No state of a run reserves an object its own steps protect**, from
a state of the discipline at which none of the call's records does (an
idle one): the call's own walks reserve none of `Q₀` (`OwnStepM.walk`'s
`MarkSplit A Q₀`, `MarkSplit.reserved_back`), and every other record's
reservation is outside `Q` (`Discipline.reserved`), so outside `Q₀`. An
object of `Q \ Q₀` the call's own marking may reserve (SC-2,
`LentMark`). -/
theorem TRun.reserved_notQ₀ {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {tr : List RunStep}
    {s s' : RunState} (h : TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p s s')
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hJ : ∀ x, s.g.CallReserved x → ¬ Q₀ x) :
    ∀ st ∈ tr, ∀ x, st.post.g.Reserved x → ¬ Q₀ x := by
  have hres : ∀ {u : RunState}, Discipline Q hf u → (∀ x, u.g.CallReserved x → ¬ Q₀ x) →
      ∀ x, u.g.Reserved x → ¬ Q₀ x := @fun u hu hJu x hx => by
    by_cases hc : u.g.CallReserved x
    · exact hJu x hc
    · exact fun hq => (hu.reserved x hx).2.1 hc (hQ₀ x hq)
  induction h with
  | done => exact fun _ h => nomatch h
  | @own _ _ _ _ _ s₀ s₁ _ hs _ ih =>
    have hd₁ := (hs.discipline_mut hQ₀ hM hd).2.1
    have hJ₁ : ∀ x, s₁.g.CallReserved x → ¬ Q₀ x := by
      intro x ⟨r, hr, hb, hx⟩
      rcases hs.facts_or hd.inv with hF | hw
      · exact hJ x ⟨r, by rw [← hF.marks]; exact hr, hb, hx⟩
      · rcases hw.step.reserved_back ⟨r, hr, hx⟩ with h0 | ⟨-, hq, -⟩
        · exact hres hd hJ x h0
        · exact hq
    exact fun st hst => (List.mem_cons.mp hst).elim (fun e => e ▸ hres hd₁ hJ₁) (ih hd₁ hJ₁ st)
  | env hs _ ih =>
    have hd₁ := (hs.discipline hd).2.1
    have hJ₁ := fun x hx => hJ x ((GState.callReserved_congr hs.callMarks x).mp hx)
    exact fun st hst => (List.mem_cons.mp hst).elim (fun e => e ▸ hres hd₁ hJ₁) (ih hd₁ hJ₁ st)

/-! ## Traced and mixed nesting, and the caller's loans

A callee's traced run is its caller's, step for step, each state seen
through `resume` (`RunStep.resume`, `TRun.resume`, `TRun.nest`), and so
is a run whose own steps protect fewer objects than its discipline
(`GRun.callMut`'s: the objects the caller lets the call update in
place, held by the caller's frame). The caller's own frame theorems then
apply to the nested run as a whole: `GRun.nestInPlace` (each object the
caller lends for in-place updates, across the nested call) and
`TRun.nestMut` (an object the caller moves into the callee, followed
along the nested trace at the caller's frame, `TRun.loan`). -/

/-- **A step of a callee's trace seen from its caller** (`TRun.resume`):
the same step, its state after it resumed (`RunState.resume`). -/
def RunStep.resume (σ : RunState) (a : Nat → Nat) (st : RunStep) : RunStep :=
  { st with post := σ.resume a st.post }

@[simp] theorem RunStep.resume_own (σ : RunState) (a : Nat → Nat) (st : RunStep) :
    (st.resume σ a).own = st.own := rfl

@[simp] theorem RunStep.resume_post (σ : RunState) (a : Nat → Nat) (st : RunStep) :
    (st.resume σ a).post = σ.resume a st.post := rfl

/-- **A callee's traced run is its caller's**, step for step, seen
through `resume`. The callee's run may be a mixed one (`GRun.callMut`'s:
own steps protecting `P₀`, other threads' steps and the discipline `P`,
the rest of `P` held by the callee's frame); seen from the caller its
own steps protect any `Q₀ ⊆ P₀` and the other threads' any `Q ⊆ P`
(fewer protected objects, fewer constraints). With `Q₀ = Q = P₀ = P` it
is `GRun.resume`, traced.
At a general run index `Pw`; `TRun.resume` is its instance at `Pw = ⊥`. -/
theorem TRun.resumeP {Pw : Nat → Prop} {P₀ P Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {tr : List RunStep} {t t' : RunState} (hP₀ : ∀ x, P₀ x → P x)
    (hM : ∀ x, P x → ¬ P₀ x → 0 < σ.calleeHf hf a x)
    (hQ₀ : ∀ x, Q₀ x → P₀ x) (hQ : ∀ x, Q x → P x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) P₀ P (σ.calleeHf hf a)) (OtherStepP A ((Q, hf) :: Ψ) P Pw (σ.calleeHf hf a)) tr c p t t')
    (hd : DisciplineP P Pw (σ.calleeHf hf a) t) (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) (tr.map (RunStep.resume σ a)) c p
      (σ.resume a t) (σ.resume a t') := by
  induction h with
  | done => exact .done _
  | own hs _ ih =>
    exact .own (hs.resumeP hQ₀ hQ hd hht) (ih (hs.discipline_mut hP₀ hM hd).2.1
      (by rw [hs.hfTok_eq hd.inv]; exact hht))
  | env hs _ ih =>
    exact .env (hs.resume hQ hht) (ih (hs.discipline hd).2.1
      (by rw [hs.hfTok_eq]; exact hht))

/-- **A callee's traced run is its caller's**, step for step, seen
through `resume`. The callee's run may be a mixed one (`GRun.callMut`'s:
own steps protecting `P₀`, other threads' steps and the discipline `P`,
the rest of `P` held by the callee's frame); seen from the caller its
own steps protect any `Q₀ ⊆ P₀` and the other threads' any `Q ⊆ P`
(fewer protected objects, fewer constraints). With `Q₀ = Q = P₀ = P` it
is `GRun.resume`, traced. -/
theorem TRun.resume {P₀ P Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {tr : List RunStep} {t t' : RunState} (hP₀ : ∀ x, P₀ x → P x)
    (hM : ∀ x, P x → ¬ P₀ x → 0 < σ.calleeHf hf a x)
    (hQ₀ : ∀ x, Q₀ x → P₀ x) (hQ : ∀ x, Q x → P x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) P₀ P (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) P (σ.calleeHf hf a)) tr c p t t')
    (hd : Discipline P (σ.calleeHf hf a) t) (hht : t.hfTok = fun b => σ.hfTok b ∨ σ.mineTok b) :
    TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) (tr.map (RunStep.resume σ a)) c p
      (σ.resume a t) (σ.resume a t') :=
  TRun.resumeP hP₀ hM hQ₀ hQ h hd hht

/-- **A callee's traced run from its entry is its caller's**, from any
discipline at the callee's entry (`P`, which may protect what the caller
keeps over the call but does not protect itself); `TRun.nest` derives it
from the caller's (`Discipline.callee`).
At a general run index `Pw`; `TRun.nestFrom` is its instance at `Pw = ⊥`. -/
theorem TRun.nestFromP {Pw : Nat → Prop} {P₀ P Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {tr : List RunStep} {t : RunState} (ha : ∀ q, a q ≤ σ.mine q)
    (hd : DisciplineP P Pw (σ.calleeHf hf a) (σ.callee a)) (hP₀ : ∀ x, P₀ x → P x)
    (hM : ∀ x, P x → ¬ P₀ x → 0 < σ.calleeHf hf a x)
    (hQ₀ : ∀ x, Q₀ x → P₀ x) (hQ : ∀ x, Q x → P x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) P₀ P (σ.calleeHf hf a)) (OtherStepP A ((Q, hf) :: Ψ) P Pw (σ.calleeHf hf a)) tr c p
      (σ.callee a) t) :
    TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) (tr.map (RunStep.resume σ a)) c p σ
      (σ.resume a t) := by
  have := h.resumeP hP₀ hM hQ₀ hQ hd rfl
  rwa [RunState.resume_callee ha] at this

/-- **A callee's traced run from its entry is its caller's**, from any
discipline at the callee's entry (`P`, which may protect what the caller
keeps over the call but does not protect itself); `TRun.nest` derives it
from the caller's (`Discipline.callee`). -/
theorem TRun.nestFrom {P₀ P Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {tr : List RunStep} {t : RunState} (ha : ∀ q, a q ≤ σ.mine q)
    (hd : Discipline P (σ.calleeHf hf a) (σ.callee a)) (hP₀ : ∀ x, P₀ x → P x)
    (hM : ∀ x, P x → ¬ P₀ x → 0 < σ.calleeHf hf a x)
    (hQ₀ : ∀ x, Q₀ x → P₀ x) (hQ : ∀ x, Q x → P x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) P₀ P (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) P (σ.calleeHf hf a)) tr c p
      (σ.callee a) t) :
    TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) (tr.map (RunStep.resume σ a)) c p σ
      (σ.resume a t) :=
  TRun.nestFromP ha hd hP₀ hM hQ₀ hQ h

/-- **A callee's traced run nested in its caller's** (`GRun.nest`,
traced, for `GRun.callMut`'s runs): from a state `σ` of the caller's
discipline, a call passing `a` (at most the caller's references), the callee's
traced run from its entry is the caller's from `σ`, its trace's states
resumed. Each object the callee updates in place (`Q` outside `Q₀`)
must have a reference in the caller's frame (`hM`, at `hf`, asked of
every object of `Q \ Q₀`, whether the trace updates it or not): one lent
only through a reference the caller keeps over the call (`0 <
σ.calleeHf hf a x`, `hf x = 0`) needs `TRun.nestFromP`, from a
separately established callee discipline.
At a general run index `Pw`; `TRun.nest` is its instance at `Pw = ⊥`. -/
theorem TRun.nestP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {tr : List RunStep} {t : RunState} (hd : DisciplineP Q Pw hf σ) (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStepP A ((Q, hf) :: Ψ) Q Pw (σ.calleeHf hf a)) tr c p
      (σ.callee a) t) :
    TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) (tr.map (RunStep.resume σ a)) c p σ
      (σ.resume a t) :=
  h.nestFromP ha (hd.callee ha hidle) hQ₀ (fun x hq hq₀ => by
    have := hM x hq hq₀; simp only [RunState.calleeHf]; omega) (fun _ h => h) (fun _ h => h)

/-- **A callee's traced run nested in its caller's** (`GRun.nest`,
traced, for `GRun.callMut`'s runs): from a state `σ` of the caller's
discipline, a call passing `a` (at most the caller's references), the callee's
traced run from its entry is the caller's from `σ`, its trace's states
resumed. Each object the callee updates in place (`Q` outside `Q₀`)
must have a reference in the caller's frame (`hM`, at `hf`): one lent
only through a reference the caller keeps over the call (`0 <
σ.calleeHf hf a x`, `hf x = 0`) needs `TRun.nestFrom`, from a
separately established callee discipline. -/
theorem TRun.nest {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {tr : List RunStep} {t : RunState} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) tr c p
      (σ.callee a) t) :
    TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) (tr.map (RunStep.resume σ a)) c p σ
      (σ.resume a t) :=
  TRun.nestP hd ha hidle hQ₀ hM h

/-- **A nested callee's run keeps what its caller kept**: `GRun.nestInPlace`'s
run, each own step's state above the caller's references less those
passed (`σ.mine - a`, the part `resume` adds back).
At a general run index `Pw`; `GRun.nestAbove` is its instance at `Pw = ⊥`. -/
theorem GRun.nestAboveP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t : RunState} (hd : DisciplineP Q Pw hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hidle : σ.g.CallIdle) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStepP A ((Q, hf) :: Ψ) Q Pw (σ.calleeHf hf a)) c p
      (σ.callee a) t) :
    GRun (fun c p s s' => OwnStepM A Ψ Q₀ Q hf c p s s' ∧ ∀ q, σ.mine q - a q ≤ s'.mine q)
      (OtherStepP A Ψ Q Pw hf) c p σ (σ.resume a t) := by
  obtain ⟨tr, htr⟩ := GRun.iff_trace.mp h
  refine (htr.nestP hd ha hidle hQ₀ hM).toAbove fun st hst _ q => ?_
  obtain ⟨st₀, -, rfl⟩ := List.mem_map.mp hst
  simp only [RunStep.resume_post, RunState.resume]; omega

/-- **A nested callee's run keeps what its caller kept**: `GRun.nestInPlace`'s
run, each own step's state above the caller's references less those
passed (`σ.mine - a`, the part `resume` adds back). -/
theorem GRun.nestAbove {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t : RunState} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hidle : σ.g.CallIdle) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) c p
      (σ.callee a) t) :
    GRun (fun c p s s' => OwnStepM A Ψ Q₀ Q hf c p s s' ∧ ∀ q, σ.mine q - a q ≤ s'.mine q)
      (OtherStep A Ψ Q hf) c p σ (σ.resume a t) :=
  GRun.nestAboveP hd ha hidle hQ₀ hM h

/-- `GRun.nestAbove` for an idle callee's run: the caller's run is an
idle call's (the resumed states are the callee's global states).
At a general run index `Pw`; `GRun.nestAboveIdle` is its instance at `Pw = ⊥`. -/
theorem GRun.nestAboveIdleP {Pw : Nat → Prop} {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t : RunState} (hd : DisciplineP Q Pw hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hidle : σ.g.CallIdle) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : GRun (fun c p u u' => OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a) c p u u' ∧
        u.g.CallIdle ∧ u'.g.CallIdle)
      (OtherStepP A ((Q, hf) :: Ψ) Q Pw (σ.calleeHf hf a)) c p (σ.callee a) t) :
    GRun (fun c p s s' => (OwnStepM A Ψ Q₀ Q hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) ∧
        ∀ q, σ.mine q - a q ≤ s'.mine q)
      (OtherStepP A Ψ Q Pw hf) c p σ (σ.resume a t) := by
  obtain ⟨tr, htr⟩ := GRun.iff_trace.mp h
  obtain ⟨htr', hip⟩ := htr.idle_posts
  refine ((htr'.nestP hd ha hidle hQ₀ hM).toIdle (fun _ _ _ _ h hi => GState.callIdle_of_filter (by
      rw [h.callMarks]; exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hi r hr])) hidle
    fun st hst ho => ?_).toAbove fun st hst _ q => ?_
  · obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
    exact hip st₀ hst₀ (by simpa using ho)
  · obtain ⟨st₀, -, rfl⟩ := List.mem_map.mp hst
    simp only [RunStep.resume_post, RunState.resume]; omega

/-- `GRun.nestAbove` for an idle callee's run: the caller's run is an
idle call's (the resumed states are the callee's global states). -/
theorem GRun.nestAboveIdle {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t : RunState} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hidle : σ.g.CallIdle) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : GRun (fun c p u u' => OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a) c p u u' ∧
        u.g.CallIdle ∧ u'.g.CallIdle)
      (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) c p (σ.callee a) t) :
    GRun (fun c p s s' => (OwnStepM A Ψ Q₀ Q hf c p s s' ∧ s.g.CallIdle ∧ s'.g.CallIdle) ∧
        ∀ q, σ.mine q - a q ≤ s'.mine q)
      (OtherStep A Ψ Q hf) c p σ (σ.resume a t) :=
  GRun.nestAboveIdleP hd ha hidle hQ₀ hM h

/-- **What a caller lends a callee to update in place, across the nested
call** (`TRun.nest` with `GRun.callMut` at the caller): each object of
`Q` outside `Q₀` (held by the caller's frame) is allocated at the call's
entry and at the callee's end, related by a `LentRun` at the caller's
frame's references to it (an `InPlaceRun`, but that the callee's own
marking may mark it, `LentMark`); the nested run is the caller's, and on
`Q₀` a `Rely` step. -/
theorem GRun.nestInPlace {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t : RunState} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) c p
      (σ.callee a) t) :
    GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p σ (σ.resume a t) ∧
      Rely Q₀ hf σ.g.V.heap t.g.V.heap ∧
      ∀ x, Q x → ¬ Q₀ x → ∃ o o', σ.g.V.heap x = some o ∧ t.g.V.heap x = some o' ∧
        LentRun (hf x) o o' := by
  obtain ⟨tr, htr⟩ := GRun.iff_trace.mp h
  have hrun := (htr.nest hd ha hidle hQ₀ hM).grun
  obtain ⟨-, -, -, -, hr, hip⟩ := hrun.callMut hd hQ₀ hM
  exact ⟨hrun, hr, hip⟩

/-- **What a caller lends a callee, across the nested call, at a run index
`P`** (SC-2P (3); `TRun.nestP` with `GRun.callMutP_lent` at the caller):
the callee's run at the caller's `P`, its other threads' steps
`OtherStepP` at `P` under the callee's policy (the caller's level on the
caller's), is the caller's, and on it, at the caller's frame `hf`: the
discipline at `P` holds at the callee's end seen from the caller, the
objects of `Q₀` outside `P` are related by a `Rely` step, each object of
`Q \ Q₀` by a `LentRun`, in `P` or not (an object-level relation,
`SharedRun.lentRun`), and each object of `Q₀ ∩ P` by a `SharedRun`, the
other threads' writes of it admitted. Each object of `Q \ Q₀` must have
a reference in the caller's frame (`hM`, at `hf`, as for
`GRun.nestInPlace`): one lent only through a reference the caller keeps
over the call (`0 < σ.calleeHf hf a x`, `hf x = 0`) needs
`TRun.nestFromP`, from a separately established callee discipline, which
gives the run but not this frame. `GRun.nestInPlace` is the frame at
`Pw = ⊥` without the discipline at the end. -/
theorem GRun.nestInPlaceP {Pw Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {t : RunState} (hd : DisciplineP Q Pw hf σ) (ha : ∀ q, a q ≤ σ.mine q)
    (hidle : σ.g.CallIdle) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a))
      (OtherStepP A ((Q, hf) :: Ψ) Q Pw (σ.calleeHf hf a)) c p (σ.callee a) t) :
    GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStepP A Ψ Q Pw hf) c p σ (σ.resume a t) ∧
      DisciplineP Q Pw hf (σ.resume a t) ∧
      Rely (fun x => Q₀ x ∧ ¬ Pw x) hf σ.g.V.heap t.g.V.heap ∧
      (∀ x, Q x → ¬ Q₀ x → ∃ o o', σ.g.V.heap x = some o ∧ t.g.V.heap x = some o' ∧
        LentRun (hf x) o o') ∧
      (∀ x, Q₀ x → Pw x → ∃ o o', σ.g.V.heap x = some o ∧ t.g.V.heap x = some o' ∧
        SharedRun false (hf x) o o') := by
  obtain ⟨tr, htr⟩ := GRun.iff_trace.mp h
  have hrun := (htr.nestP hd ha hidle hQ₀ hM).grun
  obtain ⟨h1, -, -, -, h5, h6, h8⟩ := hrun.callMutP_lent hd hQ₀ hM
  exact ⟨hrun, h1, h5, h6, h8⟩

/-- With the caller keeping none of `x`'s references over the call, a
loan of `x` is the caller's exactly when it is the callee's: the
references either holds to `x` are the callee's. -/
theorem LoanLive.resume_iff {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} {t : RunState}
    {x : Nat} {o : Obj} (hk : σ.mine x ≤ a x) :
    LoanLive hf (σ.resume a t) x o ↔ LoanLive (σ.calleeHf hf a) t x o := by
  refine ⟨fun ⟨ho, hm, hna, hnd⟩ => ⟨ho, ?_, ?_, ?_⟩, LoanLive.resume⟩
  · simp only [RunState.resume] at hm; omega
  · rw [← Accessible.resume]; exact hna
  · rw [← DelAccess.resume]; exact hnd

/-- With the caller keeping none of `x`'s references over the call, the
callee's loan of `x` along its trace is the caller's along the resumed
trace, and conversely. -/
theorem LoanTrace.resume_iff {hf : Nat → Nat} {σ : RunState} {a : Nat → Nat} {x : Nat}
    (hk : σ.mine x ≤ a x) {tr : List RunStep} {o : Obj} :
    LoanTrace hf x o (tr.map (RunStep.resume σ a)) ↔ LoanTrace (σ.calleeHf hf a) x o tr := by
  induction tr generalizing o with
  | nil => exact ⟨fun _ => .done o, fun _ => .done o⟩
  | cons st tr ih =>
    constructor
    · intro h
      cases h with
      | live hl hs he ht =>
        exact .live ((LoanLive.resume_iff hk).mp hl) hs he (ih.mp ht)
      | stop hown hno =>
        exact .stop hown fun o₁ h₁ => hno o₁ ((LoanLive.resume_iff hk).mpr h₁)
    · intro h
      cases h with
      | live hl hs he ht =>
        exact .live ((LoanLive.resume_iff hk).mpr hl) hs he (ih.mpr ht)
      | stop hown hno =>
        exact .stop hown fun o₁ h₁ => hno o₁ ((LoanLive.resume_iff hk).mp h₁)

/-- **A loan carried through a nested call, at the caller's frame**
(`TRun.loan` of `TRun.nest`). The caller, from a state of the
discipline, passes the references `a` to a callee, whose traced run
(its own steps protecting `Q₀`, its discipline `Q`, as `GRun.callMut`'s)
is the caller's along the resumed trace. A loan live at the call's
entry (`LoanLive hf σ x o`, an object the caller moved into its own
call) is followed along that trace at the caller's frame (`LoanTrace
hf`): the references the caller keeps over the call count as its own,
so the loan stays live, changed only by `InPlaceStep`s, until one of the
nested run's own steps ends it at the caller, by giving up the last of
the caller's and callee's references (dropped or stored,
`TRun.loanOutcome`; or, the object shared, publishing it as a shared
thunk's value: the call's own steps make an object it holds reachable
to other threads only so, `OwnStepM.unreached`). A loan passed to the callee (`0 < a
x`) is also the callee's, along the callee's own trace (`LoanTrace` at
its frame), which may end earlier, at the callee's last reference, while
the caller keeps one; when the caller keeps none (`σ.mine x ≤ a x`)
the two coincide (`LoanTrace.resume_iff`). -/
theorem TRun.nestMut {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState} {a : Nat → Nat}
    {tr : List RunStep} {t : RunState} (hd : Discipline Q hf σ) (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) tr c p
      (σ.callee a) t) :
    TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) (tr.map (RunStep.resume σ a)) c p σ
        (σ.resume a t) ∧
      ∀ x o, LoanLive hf σ x o → LoanTrace hf x o (tr.map (RunStep.resume σ a)) ∧
        (0 < a x → LoanTrace (σ.calleeHf hf a) x o tr) := by
  have hrun := h.nest hd ha hidle hQ₀ hM
  have hM' : ∀ x, Q x → ¬ Q₀ x → 0 < σ.calleeHf hf a x := fun x hq hq₀ => by
    have := hM x hq hq₀; simp only [RunState.calleeHf]; omega
  exact ⟨hrun, fun x o hl => ⟨hrun.loan hd hQ₀ hM hl,
    fun hx => h.loan (hd.callee ha hidle) hQ₀ hM' (hl.callee ha hx)⟩⟩

/-- **What a loan's trace tells at the run's end.** Along a traced run
from a state where a loan is live, its `LoanTrace` either keeps it live
at every state of the trace and at the end, the object there related to
the one at the start by an `InPlaceRun` (with no references of a
caller's to floor it); or it splits the trace at its first stop: a
prefix along which the loan is live, reaching a state `u` where it is
live with an `InPlaceRun`-related object, then one of the call's own
steps from `u` after which no loan of the address is live, and the rest
of the trace, of which nothing is claimed. -/
theorem LoanTrace.outcome {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
    {hf c p : Nat → Nat} {tr : List RunStep} {s s' : RunState} {a : Nat} {o : Obj}
    (h : TRun own env tr c p s s') (hl : LoanLive hf s a o) (ht : LoanTrace hf a o tr) :
    ((∀ st ∈ tr, ∃ ob, LoanLive hf st.post a ob) ∧
        ∃ o', LoanLive hf s' a o' ∧ InPlaceRun 0 o o') ∨
      ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (u : RunState) (om : Obj),
        tr = pre ++ st :: tail ∧ TRun own env pre cp pp s u ∧ own st.c st.p u st.post ∧
        (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post a ob) ∧ LoanLive hf u a om ∧
        InPlaceRun 0 o om ∧ st.own = true ∧ ∀ ob, ¬ LoanLive hf st.post a ob := by
  induction h generalizing o with
  | done => exact .inl ⟨(fun _ h => nomatch h), o, hl, .refl o⟩
  | @own tr c₀ p₀ c' p' s s₁ s₂ hs _ ih =>
    cases ht with
    | live hl₁ hst _ ht₁ =>
      rcases ih hl₁ ht₁ with ⟨hall, o', hl', hr⟩ |
          ⟨pre, tail, st, cp, pp, u, om, e, hpre, hown, hall, hlu, hr, ho, hno⟩
      · refine .inl ⟨fun st hst' => ?_, o', hl', .step hst hr⟩
        rcases List.mem_cons.mp hst' with rfl | hm
        · exact ⟨_, hl₁⟩
        · exact hall st hm
      · refine .inr ⟨_ :: pre, tail, st, _, _, u, om, by rw [e]; rfl, .own hs hpre, hown,
          fun st' hst' => ?_, hlu, .step hst hr, ho, hno⟩
        rcases List.mem_cons.mp hst' with rfl | hm
        · exact ⟨_, hl₁⟩
        · exact hall st' hm
    | stop hown hno =>
      exact .inr ⟨[], tr, _, fun _ => 0, fun _ => 0, s, o, rfl, .done s, hs,
        (fun _ h => nomatch h), hl, .refl o, hown, hno⟩
  | @env tr c₀ p₀ c' p' s s₁ s₂ hs _ ih =>
    cases ht with
    | live hl₁ hst he ht₁ =>
      have e₁ := he rfl; subst e₁
      rcases ih hl₁ ht₁ with ⟨hall, o', hl', hr⟩ |
          ⟨pre, tail, st, cp, pp, u, om, e, hpre, hown, hall, hlu, hr, ho, hno⟩
      · refine .inl ⟨fun st hst' => ?_, o', hl', hr⟩
        rcases List.mem_cons.mp hst' with rfl | hm
        · exact ⟨_, hl₁⟩
        · exact hall st hm
      · refine .inr ⟨_ :: pre, tail, st, _, _, u, om, by rw [e]; rfl, .env hs hpre, hown,
          fun st' hst' => ?_, hlu, hr, ho, hno⟩
        rcases List.mem_cons.mp hst' with rfl | hm
        · exact ⟨_, hl₁⟩
        · exact hall st' hm
    | stop hown => cases hown

/-- The call's own step keeps a live loan while the call holds a
reference to the object after it, no marking reserves it (the call's
own marking, `OwnStepM.walk`, may) and the step does not publish it (a
shared thunk's or ref's value may, `OwnStepPublishes`, when the object is shared):
the object is allocated (a reference the call holds is to one), and
the call's own steps give the other threads and the deletions no other
new access (`OwnStepM.unreached`). -/
theorem OwnStepM.loanLive_of_mine {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) (hd' : Discipline Q hf s') {a : Nat}
    {o : Obj} (hl : LoanLive hf s a o) (hm : 0 < s'.mine a) (hr : ¬ s'.g.Reserved a)
    (hpub : ¬ OwnStepPublishes Q₀ hf c s s' a) :
    ∃ o', LoanLive hf s' a o' := by
  have hge := hd'.held_ge a
  obtain ⟨-, o', ho'⟩ := hd'.inv.1.held_live (a := a) (by omega)
  obtain ⟨hna, hnd⟩ := h.unreached hinv hl.2.2.1 hl.2.2.2.1 hpub
  exact ⟨o', ho', hm, hna, hnd, hr⟩

/-- A count a run of in-place steps moves stays unshared: an unshared
count moves only to an unshared one (`RelyCount` leaves it, an update
keeps it, a slot write keeps the header: a stuck single-threaded ref's
exchange, which `SlotWriteGuard` admits, leaves its count stuck). -/
theorem InPlaceRun.unshared {held : Nat} {o o' : Obj} (h : InPlaceRun held o o')
    (hu : isUnshared o.1.rc = true) : isUnshared o'.1.rc = true := by
  induction h with
  | refl => exact hu
  | @step o o₁ o₂ hs _ ih =>
    refine ih ?_
    rcases hs with ⟨-, -, -, -, h⟩ | ⟨-, -, c, p, hact⟩ | ⟨e, -, -, -⟩
    · simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hu ⊢
      rcases h with ⟨-, -, h | h⟩ | h
      · exact .inl h.1
      · exact .inr h
      · unfold RelyCount at h; split at h <;> omega
    · rw [hact.rc]; exact hu
    · rw [e]; exact hu

/-- A count a run of in-place steps moves stays shared: from a shared
count (not `isUnshared`: multi-threaded or persistent) `RelyCount` keeps
it in the multi-threaded band or unchanged, no update is guarded
(`Obj.UpdateGuard.unshared`), and a slot write keeps the header. -/
theorem InPlaceRun.shared {held : Nat} {o o' : Obj} (h : InPlaceRun held o o')
    (hs : isUnshared o.1.rc = false) : isUnshared o'.1.rc = false := by
  induction h with
  | refl => exact hs
  | @step o o₁ o₂ hst _ ih =>
    refine ih ?_
    rcases hst with ⟨-, -, -, -, h⟩ | ⟨hg, -⟩ | ⟨e, -, -, -⟩
    · simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs ⊢
      rcases h with ⟨h, -⟩ | h
      · exact absurd h hs.1
      · unfold RelyCount at h; split at h <;> omega
    · rw [hg.unshared] at hs; cases hs
    · rw [e]; exact hs

/-- A live loan of an object unshared at the loan's start, moved by
in-place steps since, is not published: only a shared object is. -/
theorem LoanLive.not_published {hf : Nat → Nat} {u : RunState} {a : Nat} {o om : Obj}
    (hl : LoanLive hf u a om) (hr : InPlaceRun 0 o om) (hu : isUnshared o.1.rc = true) :
    ¬ OwnPublished hf u a := fun ⟨_, ⟨ox, hox, hsh⟩, _⟩ => by
  rw [hl.1] at hox; cases hox
  rw [hr.unshared hu] at hsh; cases hsh

/-- **A loan along a run of the discipline, at the run's end**
(`LoanTrace.outcome` of `TRun.loan`): live throughout and at the end, or
ended at the first of the call's own steps after which the call holds no
reference to the object, a marking reserves it, or which publishes it
(`st.post.mine a = 0`, `st.post.g.Reserved a` or `OwnStepPublishes`:
the call's own steps end a loan only by giving up its last reference,
dropped or stored, by the call's own marking reserving the object,
`OwnStepM.walk`, or, the object shared, by storing a reference reaching
it as a shared thunk's value, `OwnStepM.thunk`, or a shared ref's,
`OwnStepM.refx`). -/
theorem TRun.loanOutcome {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {tr : List RunStep}
    {s s' : RunState} (h : TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p s s')
    (hd : Discipline Q hf s) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {a : Nat} {o : Obj} (hl : LoanLive hf s a o) :
    ((∀ st ∈ tr, ∃ ob, LoanLive hf st.post a ob) ∧
        ∃ o', LoanLive hf s' a o' ∧ InPlaceRun 0 o o') ∨
      ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (u : RunState) (om : Obj),
        tr = pre ++ st :: tail ∧ TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) pre cp pp s u ∧
        OwnStepM A Ψ Q₀ Q hf st.c st.p u st.post ∧
        (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post a ob) ∧ LoanLive hf u a om ∧
        InPlaceRun 0 o om ∧ st.own = true ∧
        (st.post.mine a = 0 ∨ st.post.g.Reserved a ∨ OwnStepPublishes Q₀ hf st.c u st.post a) ∧
        ∀ ob, ¬ LoanLive hf st.post a ob := by
  rcases LoanTrace.outcome h hl (h.loan hd hQ₀ hM hl) with h1 |
      ⟨pre, tail, st, cp, pp, u, om, e, hpre, hown, hall, hlu, hr, ho, hno⟩
  · exact .inl h1
  refine .inr ⟨pre, tail, st, cp, pp, u, om, e, hpre, hown, hall, hlu, hr, ho, ?_, hno⟩
  have hdu := (hpre.grun.callMut hd hQ₀ hM).1
  have hd' := (hown.discipline_mut hQ₀ hM hdu).2.1
  refine Classical.byContradiction fun hn => ?_
  have hm : 0 < st.post.mine a := Nat.pos_of_ne_zero fun h0 => hn (.inl h0)
  obtain ⟨o', hl'⟩ := hown.loanLive_of_mine hdu.inv hd' hlu hm (fun hr => hn (.inr (.inl hr)))
    fun hp => hn (.inr (.inr hp))
  exact hno o' hl'

/-- **A loan the call keeps a reference to stays live**: along a run of
the discipline, a loan of an unshared object (a shared one may be
published, `OwnStepPublishes`: `TRun.loan_kept_or_published` takes
it) whose reference the call holds after each
of its own steps, no marking reserving it there, is live at every state
and at the end, the object related by an `InPlaceRun`. -/
theorem TRun.loan_kept {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {tr : List RunStep}
    {s s' : RunState} (h : TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p s s')
    (hd : Discipline Q hf s) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {a : Nat} {o : Obj} (hl : LoanLive hf s a o) (hu : isUnshared o.1.rc = true)
    (hk : ∀ st ∈ tr, st.own = true → 0 < st.post.mine a ∧ ¬ st.post.g.Reserved a) :
    (∀ st ∈ tr, ∃ ob, LoanLive hf st.post a ob) ∧
      ∃ o', LoanLive hf s' a o' ∧ InPlaceRun 0 o o' := by
  rcases h.loanOutcome hd hQ₀ hM hl with h1 |
      ⟨pre, tail, st, -, -, u, om, e, -, hown, -, hlu, hr, ho, hm, -⟩
  · exact h1
  · have := hk st (by rw [e]; exact List.mem_append_right _ List.mem_cons_self) ho
    rcases hm with hm | hm | hp
    · omega
    · exact absurd hm this.2
    · exact (hlu.not_published hr hu (hp.published hown.consumed)).elim

/-- **A loan the call keeps a reference to stays live, or the call
publishes it**, for an object shared or not: along a run of the
discipline, a loan whose reference the call holds after each of its own
steps, no marking reserving it there, is live at every state and at the
end, the object related by an `InPlaceRun`; or the loan is live up to
one of the call's own steps, which publishes it (`OwnStepPublishes`: a
shared thunk's or ref's write whose consumed reference reaches it,
`OwnStepM.thunk` or `OwnStepM.refx`, the object shared). A run with no
such write keeps the loan. -/
theorem TRun.loan_kept_or_published {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {tr : List RunStep}
    {s s' : RunState} (h : TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p s s')
    (hd : Discipline Q hf s) (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {a : Nat} {o : Obj} (hl : LoanLive hf s a o)
    (hk : ∀ st ∈ tr, st.own = true → 0 < st.post.mine a ∧ ¬ st.post.g.Reserved a) :
    ((∀ st ∈ tr, ∃ ob, LoanLive hf st.post a ob) ∧
        ∃ o', LoanLive hf s' a o' ∧ InPlaceRun 0 o o') ∨
      ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (u : RunState) (om : Obj),
        tr = pre ++ st :: tail ∧ TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) pre cp pp s u ∧
        OwnStepM A Ψ Q₀ Q hf st.c st.p u st.post ∧ st.own = true ∧
        (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post a ob) ∧ LoanLive hf u a om ∧
        InPlaceRun 0 o om ∧ OwnStepPublishes Q₀ hf st.c u st.post a ∧
        isUnshared om.1.rc = false := by
  rcases h.loanOutcome hd hQ₀ hM hl with h1 |
      ⟨pre, tail, st, cp, pp, u, om, e, hpre, hown, hall, hlu, hr, ho, hm, -⟩
  · exact .inl h1
  · have := hk st (by rw [e]; exact List.mem_append_right _ List.mem_cons_self) ho
    rcases hm with hm | hm | hp
    · omega
    · exact absurd hm this.2
    · refine .inr ⟨pre, tail, st, cp, pp, u, om, e, hpre, hown, ho, hall, hlu, hr, hp, ?_⟩
      obtain ⟨-, ⟨ox, hox, hsh⟩, -⟩ := hp.published hown.consumed
      rw [hlu.1] at hox; cases hox; exact hsh

/-- **A caller that keeps a reference over a nested call keeps its
loan**: with the caller keeping one of `x`'s references (`a x <
σ.mine x`), a loan live at the call's entry is live at every state of
the nested run, seen from the caller, and at the callee's end, the
object related by an `InPlaceRun`, whatever the callee does with the
references it was passed (its own loan, `TRun.nestMut`, may end),
unless the callee's own marking reserves the object (`hres`: no own
step of the callee's leaves it reserved), for an unshared object (a
shared one the callee may publish: `TRun.nestKept_or_published`). -/
theorem TRun.nestKept {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {tr : List RunStep} {t : RunState} (hd : Discipline Q hf σ)
    (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) tr c p
      (σ.callee a) t) {x : Nat} {o : Obj} (hl : LoanLive hf σ x o) (hu : isUnshared o.1.rc = true)
    (hk : a x < σ.mine x)
    (hres : ∀ st ∈ tr, st.own = true → ¬ st.post.g.Reserved x) :
    (∀ st ∈ tr, ∃ ob, LoanLive hf (σ.resume a st.post) x ob) ∧
      ∃ o', LoanLive hf (σ.resume a t) x o' ∧ InPlaceRun 0 o o' := by
  obtain ⟨hall, hend⟩ := (h.nest hd ha hidle hQ₀ hM).loan_kept hd hQ₀ hM hl hu fun st hst _ => by
    obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
    refine ⟨by simp only [RunStep.resume_post, RunState.resume]; omega, ?_⟩
    exact hres st₀ hst₀ (by assumption)
  exact ⟨fun st hst => hall _ (List.mem_map_of_mem hst), hend⟩

/-- **A caller that keeps a reference over a nested call keeps its
loan, or the callee publishes it**, for an object shared or not:
`TRun.nestKept`'s loan, live at every state of the nested run seen from
the caller and at the callee's end; or live up to one of the callee's
own steps, seen from the caller, which publishes it (`OwnStepPublishes`,
`TRun.loan_kept_or_published`). -/
theorem TRun.nestKept_or_published {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {σ : RunState}
    {a : Nat → Nat} {tr : List RunStep} {t : RunState} (hd : Discipline Q hf σ)
    (ha : ∀ q, a q ≤ σ.mine q) (hidle : σ.g.CallIdle)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (h : TRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (σ.calleeHf hf a)) (OtherStep A ((Q, hf) :: Ψ) Q (σ.calleeHf hf a)) tr c p
      (σ.callee a) t) {x : Nat} {o : Obj} (hl : LoanLive hf σ x o) (hk : a x < σ.mine x)
    (hres : ∀ st ∈ tr, st.own = true → ¬ st.post.g.Reserved x) :
    ((∀ st ∈ tr, ∃ ob, LoanLive hf (σ.resume a st.post) x ob) ∧
        ∃ o', LoanLive hf (σ.resume a t) x o' ∧ InPlaceRun 0 o o') ∨
      ∃ (pre tail : List RunStep) (st : RunStep) (cp pp : Nat → Nat) (u : RunState) (om : Obj),
        tr.map (RunStep.resume σ a) = pre ++ st :: tail ∧
        TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) pre cp pp σ u ∧
        OwnStepM A Ψ Q₀ Q hf st.c st.p u st.post ∧ st.own = true ∧
        (∀ st' ∈ pre, ∃ ob, LoanLive hf st'.post x ob) ∧ LoanLive hf u x om ∧
        InPlaceRun 0 o om ∧ OwnStepPublishes Q₀ hf st.c u st.post x ∧
        isUnshared om.1.rc = false := by
  rcases (h.nest hd ha hidle hQ₀ hM).loan_kept_or_published hd hQ₀ hM hl (fun st hst _ => by
      obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
      refine ⟨by simp only [RunStep.resume_post, RunState.resume]; omega, ?_⟩
      exact hres st₀ hst₀ (by assumption)) with ⟨hall, hend⟩ | h2
  · exact .inl ⟨fun st hst => hall _ (List.mem_map_of_mem hst), hend⟩
  · exact .inr h2

/-- **Every run follows the caller's loans** (`TRun.loan` of its trace,
`GRun.iff_trace`): a run of the call among other threads from a state of
the discipline (`GRun.callMut`'s, or `GRun.call`'s with `Q₀ = Q`) has a
trace along which every loan live at its start is a `LoanTrace`. -/
theorem GRun.loan {Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    ∃ tr, TRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) tr c p s s' ∧
      ∀ a o, LoanLive hf s a o → LoanTrace hf a o tr := by
  obtain ⟨tr, htr⟩ := GRun.iff_trace.mp h
  exact ⟨tr, htr, fun _ _ hl => htr.loan hd hQ₀ hM hl⟩

/-! ## Applications through a closure

The calls that run a closure's code, as one run of the caller's: the
contract's own run up to the code call (`ReleaseClosure.ownRun`,
`OverCall.ownRun`), the code's run nested (`GRun.nest`), and for an
over-application `OverReturn`'s run from the resumed state
(`OverReturn.ownRun`). No `CodeSpec` gives a `GRun`, so the code's run
is a hypothesis, from the state the contract's run reaches, which the
lemmas expose (its view and bytes the contract's, the discipline and
the layout there). They are the phases of an application composed, for
any split of the arguments (`k`) and either over-application arm
(`rf`): `ApplyAux` takes them at its dispatch (`applyCase`, the code
taking `ar - fixed.length` arguments), as the tests do. The code's run
is not tied to the code's outcome (`spec.Post`: its result and the
references it returns), so the rest of an over-application, the result
applied to the remaining arguments, is not composed here (STATUS,
Missing). -/

/-- Along a run of the call's own steps, from a state of the discipline,
no pending increment begins or ends, and what the threads hold beyond
the call moves by nothing. -/
theorem GRun.ownPending {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (fun _ _ _ _ => False) c p s s') (hd : Discipline Q hf s) (q : Nat) :
    s'.g.L.count (.incPending q) = s.g.L.count (.incPending q) ∧
      s'.g.held q + s.mine q = s.g.held q + s'.mine q := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | own hs _ ih =>
    obtain ⟨h1, h2⟩ := ih (hs.discipline hd).2.1
    have hc := hs.consumed q
    have hge := hd.held_ge q
    refine ⟨by rw [h1, hs.incPending_eq hd.inv hd.deletions], ?_⟩
    rw [hs.held_eq hd.inv, hs.mine_eq] at h2; simp only at h2; omega
  | env hs => exact hs.elim

/-- A run of the call's own steps keeps what the markings park of the other
threads' references: the call's own marking parks the call's. -/
theorem GRun.ownMarkHeld {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (fun _ _ _ _ => False) c p s s') (hd : Discipline Q hf s) (q : Nat) :
    s'.g.markHeld q = s.g.markHeld q := by
  induction h with
  | done => rfl
  | own hs _ ih => rw [ih (hs.discipline hd).2.1, hs.markHeld_eq hd.inv]
  | env hs => exact hs.elim

/-- A run of the call's own steps keeps the call's references to the
protected objects committed. -/
theorem GRun.ownCommitted {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (fun _ _ _ _ => False) c p s s') (hd : Discipline Q hf s) {q : Nat}
    (hq : s.mine q + hf q + s.g.markHeld q + s.g.L.count (.incPending q) ≤ s.g.held q) :
    s'.mine q + hf q + s'.g.markHeld q + s'.g.L.count (.incPending q) ≤ s'.g.held q := by
  obtain ⟨h1, h2⟩ := h.ownPending hd q
  rw [h1, h.ownMarkHeld hd q]
  omega

/-! ## The states the closure applications pass through

What a closure application's run passes through, named exactly, so
that a domain can be asked at those states alone (`ApplyDom`,
`OwnApply.lean`) rather than at every state a run reaches with the same
view and bytes. -/

/-- The state at which a saturated application of `f` calls its code,
from `σ`: the state the release's own steps reach (`ReleaseClosure.ownRun`,
no other thread's step), for the closure at `f` in `σ` capturing
`fixed`, at the view `V₁` and bytes `rd₁` its release leaves
(`ReleaseClosure`), the call holding the fixed arguments' references
instead of `f`'s, the rest of the state `σ`'s but the ledger, which
gains exactly the release's skips (`ReleaseSkips`: none for an
exclusive closure; for a shared one the increments' in order, then the
drop's). That the release's domains held at `σ` is the run lemma's
premise (`ReleaseClosure.nestRun`), not stated here. -/
def ReleaseEntry (σ : RunState) (f : Nat) (fixed : List Nat) (V₁ : AllocView) (rd₁ : ByteReader)
    (s₁ : RunState) : Prop :=
  (∃ hdr fn ar, σ.g.V.heap f = some (hdr, .closure fn ar fixed)) ∧
  ReleaseClosure f σ.g.V σ.g.rd V₁ rd₁ ∧
  ∃ K, ReleaseSkips σ.g.V.heap V₁.heap f K ∧
    s₁ = ⟨⟨V₁, rd₁, fun q => σ.g.held q + argRefs fixed q - single f q, σ.g.L ++ K, σ.g.D, σ.g.dels,
      σ.g.raw, σ.g.resv, σ.g.marks, σ.g.pend⟩, fun q => σ.mine q + argRefs fixed q - single f q, σ.mineTok,
      σ.hfTok, σ.callWin⟩

/-- The state at which an over-application of `f` calls its code, from
`σ` (the state `OverCall.ownRun`'s own steps reach), for the closure at
`f` in `σ` of header `hdr` capturing `fixed`: at the view `V₀` and bytes
`rd₀` its `OverCall` leaves, the call holding the fixed arguments' references
and, but through `lean_apply_m` or for an exclusive `f`, `f`'s; an
exclusive `f`'s block, through `apply_oversat`, the call's token; the
ledger gaining exactly `OverCall`'s skips (`OverSkips`: through
`lean_apply_m` the release's, through `apply_oversat` none for an
exclusive `f`, the increments' in order for a shared one). That
`OverCall`'s domains held at `σ` is the run lemma's premise
(`OverCall.nestRun`), not stated here. -/
def OverEntry (σ : RunState) (rf : Bool) (f : Nat) (hdr : ObjHdr) (fixed : List Nat) (n : Nat)
    (V₀ : AllocView) (rd₀ : ByteReader) (s₁ : RunState) : Prop :=
  (∃ fn ar, σ.g.V.heap f = some (hdr, .closure fn ar fixed) ∧
    OverCall rf f hdr fn ar fixed n σ.g.V σ.g.rd V₀ rd₀) ∧
  ∃ (K : List InFlight) (raw' : List (Nat × Nat)) (mt : Nat × Nat → Prop),
    OverSkips rf σ.g.V.heap V₀.heap f K ∧
    ((¬ (rf = false ∧ hdr.rc = 1) ∧ raw' = σ.g.raw ∧ mt = σ.mineTok) ∨
      (rf = false ∧ hdr.rc = 1 ∧ raw' = (f, n) :: σ.g.raw ∧
        mt = fun b => (σ.mineTok b ∨ b ∉ σ.g.raw ++ σ.g.resv) ∧ b ∈ (f, n) :: σ.g.raw ++ σ.g.resv)) ∧
    s₁ = ⟨⟨V₀, rd₀, fun q => σ.g.held q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0), σ.g.L ++ K, σ.g.D, σ.g.dels, raw',
        σ.g.resv, σ.g.marks, σ.g.pend⟩,
      fun q => σ.mine q + argRefs fixed q - (if rf = true ∨ hdr.rc = 1 then single f q else 0), mt,
      σ.hfTok, σ.callWin⟩

/-- The state an over-application's `OverReturn` leaves from `s` (the
caller's state at the code's end), its view `V₃` and bytes `rd₃`
(`OverReturn.ownRun`'s): through `apply_oversat`, a shared `f`'s
reference dropped, the ledger gaining that drop's skips (`DropSkips`),
an exclusive `f`'s block freed, its token spent; through `lean_apply_m`,
`s` itself at that view. -/
def OverExit (rf : Bool) (f : Nat) (hdr : ObjHdr) (n : Nat) (s : RunState) (V₃ : AllocView)
    (rd₃ : ByteReader) (σ₃ : RunState) : Prop :=
  ∃ (L' : List InFlight) (raw' resv' : List (Nat × Nat)) (mt : Nat × Nat → Prop),
    ((¬ (rf = false ∧ hdr.rc = 1) ∧ raw' = s.g.raw ∧ resv' = s.g.resv ∧ mt = s.mineTok) ∨
      (rf = false ∧ hdr.rc = 1 ∧ raw' = s.g.raw.erase (f, n) ∧ resv' = s.g.resv.erase (f, n) ∧
        mt = fun b => (s.mineTok b ∨ b ∉ s.g.raw ++ s.g.resv) ∧ b ∈ raw' ++ resv')) ∧
    (rf = false ∧ hdr.rc ≠ 1 → ∃ L₂, L' = s.g.L ++ L₂ ∧ DropSkips s.g.V.heap V₃.heap f L₂) ∧
    (¬ (rf = false ∧ hdr.rc ≠ 1) → L' = s.g.L) ∧
    σ₃ = ⟨⟨V₃, rd₃, fun q => s.g.held q - (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0), L',
      s.g.D, s.g.dels, raw', resv', s.g.marks, s.g.pend⟩,
      fun q => s.mine q - (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0), mt, s.hfTok, s.callWin⟩

/-- **The saturated application as one run of the caller's**
(`lean_apply_*`'s saturated arm, `ApplyAux`'s `.exact`): the closure `f`
released (`ReleaseClosure.ownRun`, with its domains derived where they
run, but what it asks at the start), then the code called with the fixed
arguments followed by the arguments. From a laid-out state of the
discipline in which the call holds `f` and the arguments: the
release's run reaches the state `s₁` at which the code is called (view
`V₁` and bytes `rd₁`, the contract's; the call holding the fixed
arguments' references instead of `f`'s), of the discipline and laid
out; and every run of the code from its entry there
(`s₁.callee (argRefs (fixed ++ args))`, with its frame,
`s₁.calleeHf hf _`) is, after the release's, a run of the caller's to
the code's end seen from the caller, where the caller holds the code's
references and those it kept (`f`'s and the arguments' gone). Its release's run is an idle call's, and so is the caller's run from an idle callee's run (the last conjunct). -/
theorem ReleaseClosure.nestRunIdle {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) {f fn ar : Nat}
    {hdr : ObjHdr} {fixed args : List Nat} {V₁ : AllocView} {rd₁ : ByteReader}
    (h : ReleaseClosure f s.g.V s.g.rd V₁ rd₁) (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hl : s.Laid A hf) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧ AllocBacked s.g.V f (hdr, .closure fn ar fixed) ∧ ¬ Q₀ f)
    (hsh : hdr.rc ≠ 1 →
      (∀ w ∈ (ObjBody.closure fn ar fixed).refs, Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
      (Q₀ f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed))) :
    ∃ s₁ : RunState, ReleaseEntry s f fixed V₁ rd₁ s₁ ∧ s₁.g.V = V₁ ∧ s₁.g.rd = rd₁ ∧
      s₁.mine = (fun q => s.mine q + argRefs fixed q - single f q) ∧
      s₁.mineTok = s.mineTok ∧ s₁.hfTok = s.hfTok ∧ s₁.g.CallIdle ∧ Discipline Q hf s₁ ∧
      s₁.Laid A hf ∧ GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
        (OtherStep A Ψ Q hf) (single f) (argRefs fixed) s s₁ ∧
      Discipline Q (s₁.calleeHf hf (argRefs (fixed ++ args))) (s₁.callee (argRefs (fixed ++ args))) ∧
      (s₁.callee (argRefs (fixed ++ args))).Laid A (s₁.calleeHf hf (argRefs (fixed ++ args))) ∧
      (∀ {c p : Nat → Nat} {t : RunState},
        GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args))))
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args)))) c p
          (s₁.callee (argRefs (fixed ++ args))) t →
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, s.mine q - single f q - argRefs args q ≤ u₁.mine q)
          (OtherStep A Ψ Q hf) (fun q => single f q + c q)
          (fun q => argRefs fixed q + p q) s (s₁.resume (argRefs (fixed ++ args)) t) ∧
        (s₁.resume (argRefs (fixed ++ args)) t).mine =
          fun q => t.mine q + (s.mine q - single f q - argRefs args q)) ∧
      ∀ {c p : Nat → Nat} {t : RunState},
        GRun (fun c p u u' => OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args)))
            c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args)))) c p
          (s₁.callee (argRefs (fixed ++ args))) t →
        GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧ u₁.g.CallIdle) ∧
            ∀ q, s.mine q - single f q - argRefs args q ≤ u₁.mine q)
          (OtherStep A Ψ Q hf) (fun q => single f q + c q)
          (fun q => argRefs fixed q + p q) s (s₁.resume (argRefs (fixed ++ args)) t) := by
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  obtain ⟨o, ho', -, K, hK, hrun⟩ := ReleaseClosure.ownRunIdle (Ψ := Ψ) (env := fun _ _ _ _ => False) s h
    (hd.mono hQ₀) hl hidle hf1
    (fun o ho' h1 => by rw [ho] at ho'; cases ho'; exact hex h1)
    (fun o ho' h1 => by rw [ho] at ho'; cases ho'; exact hsh h1)
  rw [ho] at ho'; cases ho'
  have hR : ∀ q, (ObjBody.closure fn ar fixed).refs.count q = argRefs fixed q :=
    closure_refs_argRefs fn ar fixed
  have hrI := (hrun.anyMIdle (Ψ := Ψ) (Qm := Q)).ofOwn (env := OtherStep A Ψ Q hf)
  have hr' := hrI.ofIdle
  have hd₁ := (hr'.callMut hd hQ₀ hM).1
  have hl₁ := hr'.laidMut hd hQ₀ hM hl
  have ha : ∀ q, argRefs (fixed ++ args) q ≤ s.mine q + (ObjBody.closure fn ar fixed).refs.count q -
      single f q := fun q => by
    rw [argRefs_append, hR]; have := hargs q; omega
  refine ⟨⟨⟨V₁, rd₁, fun q => s.g.held q + (ObjBody.closure fn ar fixed).refs.count q - single f q,
    s.g.L ++ K, s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩,
    fun q => s.mine q + (ObjBody.closure fn ar fixed).refs.count q - single f q, s.mineTok, s.hfTok, s.callWin⟩,
    ⟨⟨hdr, fn, ar, ho⟩, h, K, hK, by simp only [hR]⟩, rfl, rfl, funext fun q => by simp only [hR], rfl, rfl,
    hidle, hd₁, hl₁,
    hrI.cast (fun _ => rfl) hR, hd₁.callee ha hidle,
    (RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl₁),
    ⟨fun {c p t} hcal => ?_, fun {c p t} hcal => ?_⟩⟩
  have hnest := (GRun.nestAbove hd₁ ha hidle hQ₀ hM hcal).above_mono
    (B' := fun q => s.mine q - single f q - argRefs args q) fun q => by
      show _ ≤ s.mine q + _ - single f q - argRefs (fixed ++ args) q
      rw [argRefs_append, hR]; have := hargs q; omega
  have hr'' := (hr'.aboveM (B := fun q => s.mine q - single f q - argRefs args q) fun q => by
    omega)
  refine ⟨(hr''.append hnest).cast (fun _ => rfl) (fun q => by rw [hR]), ?_⟩
  funext q
  simp only [RunState.resume]
  rw [argRefs_append, hR]; have := hargs q; omega
  have hnest := (GRun.nestAboveIdle hd₁ ha hidle hQ₀ hM hcal).above_mono
    (B' := fun q => s.mine q - single f q - argRefs args q) fun q => by
      show _ ≤ s.mine q + _ - single f q - argRefs (fixed ++ args) q
      rw [argRefs_append, hR]; have := hargs q; omega
  have hr'' := (hrI.aboveMIdle (B := fun q => s.mine q - single f q - argRefs args q) fun q => by
    omega)
  exact (hr''.append hnest).cast (fun _ => rfl) (fun q => by rw [hR])

/-- `ReleaseClosure.nestRunIdle` without the idle states. -/
theorem ReleaseClosure.nestRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) {f fn ar : Nat}
    {hdr : ObjHdr} {fixed args : List Nat} {V₁ : AllocView} {rd₁ : ByteReader}
    (h : ReleaseClosure f s.g.V s.g.rd V₁ rd₁) (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hl : s.Laid A hf) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧ AllocBacked s.g.V f (hdr, .closure fn ar fixed) ∧ ¬ Q₀ f)
    (hsh : hdr.rc ≠ 1 →
      (∀ w ∈ (ObjBody.closure fn ar fixed).refs, Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0) ∧
      (Q₀ f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed))) :
    ∃ s₁ : RunState, ReleaseEntry s f fixed V₁ rd₁ s₁ ∧ s₁.g.V = V₁ ∧ s₁.g.rd = rd₁ ∧
      s₁.mine = (fun q => s.mine q + argRefs fixed q - single f q) ∧
      s₁.mineTok = s.mineTok ∧ s₁.hfTok = s.hfTok ∧ s₁.g.CallIdle ∧ Discipline Q hf s₁ ∧
      s₁.Laid A hf ∧ GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf) (single f) (argRefs fixed) s s₁ ∧
      Discipline Q (s₁.calleeHf hf (argRefs (fixed ++ args))) (s₁.callee (argRefs (fixed ++ args))) ∧
      (s₁.callee (argRefs (fixed ++ args))).Laid A (s₁.calleeHf hf (argRefs (fixed ++ args))) ∧
      ∀ {c p : Nat → Nat} {t : RunState},
        GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args))))
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args)))) c p
          (s₁.callee (argRefs (fixed ++ args))) t →
        GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
            ∀ q, s.mine q - single f q - argRefs args q ≤ u₁.mine q)
          (OtherStep A Ψ Q hf) (fun q => single f q + c q)
          (fun q => argRefs fixed q + p q) s (s₁.resume (argRefs (fixed ++ args)) t) ∧
        (s₁.resume (argRefs (fixed ++ args)) t).mine =
          fun q => t.mine q + (s.mine q - single f q - argRefs args q) :=
  let ⟨s₁, hRE, hV, hrd, hm, hmt, hht, hi, hd₁, hl₁, hr, hdc, hlc, hk, _⟩ :=
    ReleaseClosure.nestRunIdle (Ψ := Ψ) (A := A) s h ho hd hQ₀ hM hl hidle hargs hex hsh
  ⟨s₁, hRE, hV, hrd, hm, hmt, hht, hi, hd₁, hl₁, hr.ofIdle, hdc, hlc, hk⟩

theorem argRefs_take_le (l : List Nat) (k q : Nat) : argRefs (l.take k) q ≤ argRefs l q := by
  have := argRefs_append (l.take k) (l.drop k) q
  rw [List.take_append_drop] at this; omega

/-- **An over-application as one run of the caller's** (`ApplyAux`'s
`.over`: `lean_apply_m`'s release first, `releaseFirst`, or
`apply_oversat`'s retirement or increments): `OverCall`'s run
(`OverCall.ownRun`), the code called with the fixed arguments followed
by the `k` arguments it takes, and `OverReturn`'s run from the state the
code returns to, seen from the caller. From a laid-out state of the
discipline with well-formed tokens, in which the call holds `f` and the
arguments: `OverCall`'s run reaches the state
`s₁` at which the code is called, of the discipline, laid out, with
well-formed tokens, holding the retired block's token for an exclusive
`f` through `apply_oversat`; and for every run of the code from its
entry there to a state `t`, and `OverReturn` from `t`'s view and bytes
to `V₃` and `rd₃`, the whole is a run of the caller's to a state at
`V₃` and `rd₃`. `OverReturn`'s domain is derived at the state it runs
in (the code's end seen from the caller): the layout, the tokens and the
discipline there (`GRun.laid`, `GRun.tokens`, `GRun.call` of the
caller's run so far), the retired block's token (the caller's, kept by
`resume`), the caller's reference to a shared `f` (kept over the code
call, so not the code's to spend) and the drop's domain
(`Discipline.dropPreGlobal`), but for what neither the discipline nor
the layout says, which the code's run decides and so is asked at its
end (`hret`): what the drop can free is allocator-backed, packable
unless it is `f` and not a task, and the drop touches no single-threaded
protected object (what it does not touch it leaves as it was,
`DecRef.heap_eq_of_not_touches`). Its ledger half is not asked: it
holds at the code's end whatever interference did, `GRun.call` giving
the final discipline and `Discipline.src_of_exhausts` the check there.
These are not kept by a run from the contract's start as stated: what the
drop can exhaust at the code's end grows as other threads release their
references to `f` and what it reaches, so a check at the start of what
was then exhaustible covers less than it needs, and `GRun`'s
conclusions bound neither allocator backing, nor the objects' kinds,
nor which protected objects the drop touches. The code's entry state is given in the callee's discipline and
laid out. The rest of an over-application (the result applied to
`args.drop k`) is not composed: the code's run is not tied to its
outcome. Its `OverCall` run is an idle call's, and so is the caller's run from an idle callee's run (the last conjunct). -/
theorem OverCall.nestRunIdle {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) {rf : Bool} {f : Nat}
    {hdr : ObjHdr} {fn ar : Nat} {fixed args : List Nat} {k n : Nat} {V₀ : AllocView}
    {rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hQf : hdr.rc = 1 → ¬ Q₀ f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧
      (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed))) :
    ∃ s₁ : RunState, OverEntry s rf f hdr fixed n V₀ rd₀ s₁ ∧ s₁.g.V = V₀ ∧ s₁.g.rd = rd₀ ∧
      s₁.mine = (fun q => s.mine q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      s₁.g.held = (fun q => s.g.held q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      (rf = false → ∃ K, s₁.g.L = s.g.L ++ K ∧ UntrackedSkips V₀.heap K) ∧
      s₁.g.marks = s.g.marks ∧
      s₁.hfTok = s.hfTok ∧ (rf = false → hdr.rc = 1 → s₁.mineTok (f, n)) ∧
      Discipline Q hf s₁ ∧ s₁.Laid A hf ∧ s₁.g.TokensOK ∧
      GRun (fun c p u u' => OwnStepM A Ψ Q₀ Q hf c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle) (OtherStep A Ψ Q hf)
        (fun q => if rf = true ∨ hdr.rc = 1 then single f q else 0) (argRefs fixed) s s₁ ∧
      Discipline Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))
        (s₁.callee (argRefs (fixed ++ args.take k))) ∧
      (s₁.callee (argRefs (fixed ++ args.take k))).Laid A
        (s₁.calleeHf hf (argRefs (fixed ++ args.take k))) ∧
      (∀ {c p : Nat → Nat} {t : RunState} {V₃ : AllocView} {rd₃ : ByteReader},
        GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k))))
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
          (s₁.callee (argRefs (fixed ++ args.take k))) t → t.g.CallIdle →
        OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
        (rf = false → hdr.rc ≠ 1 →
          (∀ c, DropExhausts t.g.V.heap f c → ∀ oc, t.g.V.heap c = some oc →
            AllocBacked t.g.V c oc ∧ (c ≠ f → Packable c) ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs) ∧
          ∀ x ox, Q₀ x → t.g.V.heap x = some ox → 0 < ox.1.rc → ¬ DropTouches t.g.V.heap f x) →
        ∃ σ₃ : RunState, OverExit rf f hdr n (s₁.resume (argRefs (fixed ++ args.take k)) t) V₃ rd₃ σ₃ ∧
          σ₃.g.V = V₃ ∧ σ₃.g.rd = rd₃ ∧ σ₃.hfTok = s.hfTok ∧ σ₃.g.CallIdle ∧
          σ₃.mine = (fun q => (s₁.resume (argRefs (fixed ++ args.take k)) t).mine q -
            (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0)) ∧
          GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
              ∀ q, s.mine q - single f q - argRefs (args.take k) q ≤ u₁.mine q)
            (OtherStep A Ψ Q hf)
            (fun q => (if rf = true ∨ hdr.rc = 1 then single f q else 0) + c q +
              (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0))
            (fun q => argRefs fixed q + p q) s σ₃) ∧
      ∀ {c p : Nat → Nat} {t : RunState} {V₃ : AllocView} {rd₃ : ByteReader},
        GRun (fun c p u u' => OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))
            c p u u' ∧ u.g.CallIdle ∧ u'.g.CallIdle)
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
          (s₁.callee (argRefs (fixed ++ args.take k))) t → t.g.CallIdle →
        OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
        (rf = false → hdr.rc ≠ 1 →
          (∀ c, DropExhausts t.g.V.heap f c → ∀ oc, t.g.V.heap c = some oc →
            AllocBacked t.g.V c oc ∧ (c ≠ f → Packable c) ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs) ∧
          ∀ x ox, Q₀ x → t.g.V.heap x = some ox → 0 < ox.1.rc → ¬ DropTouches t.g.V.heap f x) →
        ∃ σ₃ : RunState, OverExit rf f hdr n (s₁.resume (argRefs (fixed ++ args.take k)) t) V₃ rd₃ σ₃ ∧
          σ₃.g.V = V₃ ∧ σ₃.g.rd = rd₃ ∧ σ₃.hfTok = s.hfTok ∧ σ₃.g.CallIdle ∧
          σ₃.mine = (fun q => (s₁.resume (argRefs (fixed ++ args.take k)) t).mine q -
            (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0)) ∧
          GRun (fun c₀ p₀ u₀ u₁ => (OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧ u₀.g.CallIdle ∧ u₁.g.CallIdle) ∧
              ∀ q, s.mine q - single f q - argRefs (args.take k) q ≤ u₁.mine q)
            (OtherStep A Ψ Q hf)
            (fun q => (if rf = true ∨ hdr.rc = 1 then single f q else 0) + c q +
              (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0))
            (fun q => argRefs fixed q + p q) s σ₃ := by
  have hf1 : 1 ≤ s.mine f := by have := hargs f; simp at this; omega
  obtain ⟨c₀, L', raw', mt, hc₀, ⟨K, rfl, hK, hKu⟩, hraw, hmt, hrun⟩ :=
    OverCall.ownRunIdle (Ψ := Ψ) (env := fun _ _ _ _ => False) s h ho (hd.mono hQ₀) hf1 hl ht hidle hQf hex hws
      hdrop
  have hR : ∀ q, (ObjBody.closure fn ar fixed).refs.count q = argRefs fixed q :=
    closure_refs_argRefs fn ar fixed
  have hc₀' : ∀ q, c₀ q = if rf = true ∨ hdr.rc = 1 then single f q else 0 := fun q => by
    rw [hc₀]; split <;> rfl
  have hrI := (hrun.anyMIdle (Ψ := Ψ) (Qm := Q)).ofOwn (env := OtherStep A Ψ Q hf)
  have hr' := hrI.ofIdle
  have hd₁ := (hr'.callMut hd hQ₀ hM).1
  have hl₁ := hr'.laidMut hd hQ₀ hM hl
  have ht₁ := hr'.tokensMut hd hQ₀ hM hl ht
  let a := argRefs (fixed ++ args.take k)
  have hc₀le : ∀ q, c₀ q ≤ single f q := fun q => by rw [hc₀']; split <;> omega
  let s₁ : RunState := ⟨⟨V₀, rd₀, fun q => s.g.held q + (ObjBody.closure fn ar fixed).refs.count q -
    c₀ q, s.g.L ++ K, s.g.D, s.g.dels, raw', s.g.resv, s.g.marks, s.g.pend⟩,
    fun q => s.mine q + (ObjBody.closure fn ar fixed).refs.count q - c₀ q, mt, s.hfTok, s.callWin⟩
  have ha : ∀ q, a q ≤ s.mine q + (ObjBody.closure fn ar fixed).refs.count q - c₀ q := fun q => by
    simp only [a]; rw [argRefs_append, hR]
    have := hargs q; have := argRefs_take_le args k q; have := hc₀le q; omega
  refine ⟨s₁, ⟨⟨fn, ar, ho, h⟩, K, raw', mt, hK, hraw, by simp only [s₁, hR, hc₀']⟩, rfl, rfl,
    funext fun q => by simp only [s₁, hR, hc₀'],
    funext fun q => by simp only [s₁, hR, hc₀'], fun h0 => ⟨K, rfl, hKu h0⟩, rfl, rfl, hmt, hd₁, hl₁,
    ht₁,
    hrI.cast hc₀' hR, hd₁.callee ha hidle,
    (RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl₁),
    ⟨fun {c p t V₃ rd₃} hcal hti hret hdom => ?_, fun {c p t V₃ rd₃} hcalI hti hret hdom => ?_⟩⟩
  have hnest := (GRun.nestInPlace hd₁ ha hidle hQ₀ hM hcal).1
  have hpre := hr'.append hnest
  obtain ⟨hd₂, -⟩ := hpre.callMut hd hQ₀ hM
  have hl₂ := hpre.laidMut hd hQ₀ hM hl
  have ht₂ := hpre.tokensMut hd hQ₀ hM hl ht
  have hmf : rf = false → hdr.rc ≠ 1 → 1 ≤ (s₁.resume a t).mine f := fun h0 h1 => by
    have e : c₀ f = 0 := by rw [hc₀']; simp [h0, h1]
    have := hargs f; have := argRefs_take_le args k f
    simp only [RunState.resume, s₁, a, e]; rw [argRefs_append, hR]
    simp only [single_self] at *; omega
  obtain ⟨c₃, L₃, raw₃, resv₃, mt₃, hc₃, hraw₃, hL₃, hL₃', hrun₃⟩ :=
    OverReturn.ownRun (Ψ := Ψ) (Q := Q₀) (hf := hf) (env := fun _ _ _ _ => False) (s₁.resume a t) hret hl₂ ht₂ hti
      (fun h0 h1 => .inr (hmt h0 h1))
      (fun h0 h1 => ⟨hmf h0 h1, hd₂.dropPreGlobal hl₂ (hmf h0 h1) (hdom h0 h1).1,
        fun x ox hq hx hpos => by
          have hdec : DecRef f t.g.V t.g.rd (.ok (V₃, rd₃)) := by
            simpa [OverReturn, h0, h1] using hret
          exact DecRef.heap_eq_of_not_touches hdec ((hdom h0 h1).2 x ox hq hx hpos)⟩)
  have hc₃' : ∀ q, c₃ q = if rf = false ∧ hdr.rc ≠ 1 then single f q else 0 := fun q => by
    rw [hc₃]; split <;> rfl
  -- the floor: what the call keeps beyond `f` and the arguments the code takes
  have hfl : ∀ q, c₀ q + c₃ q ≤ single f q := fun q => by
    rw [hc₀', hc₃']; cases rf <;> by_cases h1 : hdr.rc = 1 <;> simp [h1]
  let B : Nat → Nat := fun q => s.mine q - single f q - argRefs (args.take k) q
  have hA₁ := hr'.aboveM (B := B) fun q => by have := hfl q; simp only [B]; omega
  have hA₂ := (GRun.nestAbove hd₁ ha hidle hQ₀ hM hcal).above_mono (B' := B) fun q => by
    have := hfl q; have := hargs q; have := argRefs_take_le args k q
    show _ ≤ s.mine q + _ - c₀ q - a q
    simp only [B, a]; rw [argRefs_append, hR]; omega
  have hA₃ := ((hrun₃.anyM (Qm := Q)).ofOwn (env := OtherStep A Ψ Q hf)).aboveM (B := B) fun q => by
    have := hfl q; have := hargs q; have := argRefs_take_le args k q
    have := ha q
    show _ ≤ t.mine q + (s.mine q + _ - c₀ q - a q) - c₃ q
    simp only [B, a] at *; rw [argRefs_append, hR] at *; omega
  refine ⟨_, ⟨L₃, raw₃, resv₃, mt₃, hraw₃, hL₃, hL₃', by simp only [hc₃']; rfl⟩, ?_, ?_, ?_, ?_, ?_,
    ((hA₁.append hA₂).append hA₃).cast (fun q => by rw [hc₀', hc₃']) (fun q => by simp [hR])⟩
  · rfl
  · rfl
  · rfl
  · exact hti
  · funext q; simp only [hc₃']; rfl

  have hcal := hcalI.ofIdle
  have hnest := (GRun.nestInPlace hd₁ ha hidle hQ₀ hM hcal).1
  have hpre := hr'.append hnest
  obtain ⟨hd₂, -⟩ := hpre.callMut hd hQ₀ hM
  have hl₂ := hpre.laidMut hd hQ₀ hM hl
  have ht₂ := hpre.tokensMut hd hQ₀ hM hl ht
  have hmf : rf = false → hdr.rc ≠ 1 → 1 ≤ (s₁.resume a t).mine f := fun h0 h1 => by
    have e : c₀ f = 0 := by rw [hc₀']; simp [h0, h1]
    have := hargs f; have := argRefs_take_le args k f
    simp only [RunState.resume, s₁, a, e]; rw [argRefs_append, hR]
    simp only [single_self] at *; omega
  obtain ⟨c₃, L₃, raw₃, resv₃, mt₃, hc₃, hraw₃, hL₃, hL₃', hrun₃⟩ :=
    OverReturn.ownRunIdle (Ψ := Ψ) (Q := Q₀) (hf := hf) (env := fun _ _ _ _ => False) (s₁.resume a t) hret hl₂ ht₂ hti
      (fun h0 h1 => .inr (hmt h0 h1))
      (fun h0 h1 => ⟨hmf h0 h1, hd₂.dropPreGlobal hl₂ (hmf h0 h1) (hdom h0 h1).1,
        fun x ox hq hx hpos => by
          have hdec : DecRef f t.g.V t.g.rd (.ok (V₃, rd₃)) := by
            simpa [OverReturn, h0, h1] using hret
          exact DecRef.heap_eq_of_not_touches hdec ((hdom h0 h1).2 x ox hq hx hpos)⟩)
  have hc₃' : ∀ q, c₃ q = if rf = false ∧ hdr.rc ≠ 1 then single f q else 0 := fun q => by
    rw [hc₃]; split <;> rfl
  -- the floor: what the call keeps beyond `f` and the arguments the code takes
  have hfl : ∀ q, c₀ q + c₃ q ≤ single f q := fun q => by
    rw [hc₀', hc₃']; cases rf <;> by_cases h1 : hdr.rc = 1 <;> simp [h1]
  let B : Nat → Nat := fun q => s.mine q - single f q - argRefs (args.take k) q
  have hA₁ := hrI.aboveMIdle (B := B) fun q => by have := hfl q; simp only [B]; omega
  have hA₂ := (GRun.nestAboveIdle hd₁ ha hidle hQ₀ hM hcalI).above_mono (B' := B) fun q => by
    have := hfl q; have := hargs q; have := argRefs_take_le args k q
    show _ ≤ s.mine q + _ - c₀ q - a q
    simp only [B, a]; rw [argRefs_append, hR]; omega
  have hA₃ := ((hrun₃.anyMIdle (Qm := Q)).ofOwn (env := OtherStep A Ψ Q hf)).aboveMIdle (B := B) fun q => by
    have := hfl q; have := hargs q; have := argRefs_take_le args k q
    have := ha q
    show _ ≤ t.mine q + (s.mine q + _ - c₀ q - a q) - c₃ q
    simp only [B, a] at *; rw [argRefs_append, hR] at *; omega
  refine ⟨_, ⟨L₃, raw₃, resv₃, mt₃, hraw₃, hL₃, hL₃', by simp only [hc₃']; rfl⟩, ?_, ?_, ?_, ?_, ?_,
    ((hA₁.append hA₂).append hA₃).cast (fun q => by rw [hc₀', hc₃']) (fun q => by simp [hR])⟩
  · rfl
  · rfl
  · rfl
  · exact hti
  · funext q; simp only [hc₃']; rfl

/-- `OverCall.nestRunIdle` without the idle states. -/
theorem OverCall.nestRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) {rf : Bool} {f : Nat}
    {hdr : ObjHdr} {fn ar : Nat} {fixed args : List Nat} {k n : Nat} {V₀ : AllocView}
    {rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) (hidle : s.g.CallIdle)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hQf : hdr.rc = 1 → ¬ Q₀ f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧
      (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q₀ w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q₀ f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        AllocBacked s.g.V f (hdr, .closure fn ar fixed))) :
    ∃ s₁ : RunState, OverEntry s rf f hdr fixed n V₀ rd₀ s₁ ∧ s₁.g.V = V₀ ∧ s₁.g.rd = rd₀ ∧
      s₁.mine = (fun q => s.mine q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      s₁.g.held = (fun q => s.g.held q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      (rf = false → ∃ K, s₁.g.L = s.g.L ++ K ∧ UntrackedSkips V₀.heap K) ∧
      s₁.g.marks = s.g.marks ∧
      s₁.hfTok = s.hfTok ∧ (rf = false → hdr.rc = 1 → s₁.mineTok (f, n)) ∧
      Discipline Q hf s₁ ∧ s₁.Laid A hf ∧ s₁.g.TokensOK ∧
      GRun (OwnStepM A Ψ Q₀ Q hf) (OtherStep A Ψ Q hf)
        (fun q => if rf = true ∨ hdr.rc = 1 then single f q else 0) (argRefs fixed) s s₁ ∧
      Discipline Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))
        (s₁.callee (argRefs (fixed ++ args.take k))) ∧
      (s₁.callee (argRefs (fixed ++ args.take k))).Laid A
        (s₁.calleeHf hf (argRefs (fixed ++ args.take k))) ∧
      ∀ {c p : Nat → Nat} {t : RunState} {V₃ : AllocView} {rd₃ : ByteReader},
        GRun (OwnStepM A ((Q, hf) :: Ψ) Q₀ Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k))))
          (OtherStep A ((Q, hf) :: Ψ) Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
          (s₁.callee (argRefs (fixed ++ args.take k))) t → t.g.CallIdle →
        OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
        (rf = false → hdr.rc ≠ 1 →
          (∀ c, DropExhausts t.g.V.heap f c → ∀ oc, t.g.V.heap c = some oc →
            AllocBacked t.g.V c oc ∧ (c ≠ f → Packable c) ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs) ∧
          ∀ x ox, Q₀ x → t.g.V.heap x = some ox → 0 < ox.1.rc → ¬ DropTouches t.g.V.heap f x) →
        ∃ σ₃ : RunState, OverExit rf f hdr n (s₁.resume (argRefs (fixed ++ args.take k)) t) V₃ rd₃ σ₃ ∧
          σ₃.g.V = V₃ ∧ σ₃.g.rd = rd₃ ∧ σ₃.hfTok = s.hfTok ∧ σ₃.g.CallIdle ∧
          σ₃.mine = (fun q => (s₁.resume (argRefs (fixed ++ args.take k)) t).mine q -
            (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0)) ∧
          GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A Ψ Q₀ Q hf c₀ p₀ u₀ u₁ ∧
              ∀ q, s.mine q - single f q - argRefs (args.take k) q ≤ u₁.mine q)
            (OtherStep A Ψ Q hf)
            (fun q => (if rf = true ∨ hdr.rc = 1 then single f q else 0) + c q +
              (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0))
            (fun q => argRefs fixed q + p q) s σ₃ :=
  let ⟨s₁, hOE, hV, hrd, hm, hmh, hL, hmk, hhf, hmt, hd₁, hl₁, ht₁, hr, hdc, hlc, hk, _⟩ :=
    OverCall.nestRunIdle (Ψ := Ψ) (A := A) (k := k) s h ho hd hQ₀ hM hl ht hidle hargs hQf hex hws hdrop
  ⟨s₁, hOE, hV, hrd, hm, hmh, hL, hmk, hhf, hmt, hd₁, hl₁, ht₁, hr.ofIdle, hdc, hlc, hk⟩

end LeanObjectModel
