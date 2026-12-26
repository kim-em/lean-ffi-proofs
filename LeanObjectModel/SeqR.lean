/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.SeqOn
public import LeanObjectModel.OwnRelDisc

/-!
# The call's sequenced release (OPSPLIT 3, OP3-5 S1b′)

The call's split drop (`OwnRel`, OP3-5 S1b) as a phase of its run, over
the generic sequencing spine `GRunS.SeqOn` (OP3-5 S1a):
- `PhaseR`, **the call's release phase**: no release of the call's open
  in this run (`idle`), or one open on `a` at the count `rcT` its test
  read (`rel a rcT temp`; `temp` is the label a later run attaches,
  whether the release is of a temporary: nothing here reads it); that no
  record of the call's is in flight at an `idle` cut is `OpenCert`'s
  (`ClosedEntry`), not the phase's;
- `OwnE_R`, **the call's own edge**: at `idle`, an ordinary own step of
  `GRunS.Seq`'s (`GRunS.seqOwn`) staying `idle`, or the release check
  (`OwnRel`'s `check a rcT`) opening `rel a rcT temp`; at `rel a rcT temp`,
  its landing (`commit a`, or `final a`) closing it to `idle`. While a
  release is open the call takes no other step;
- `EnvE_R`, **another thread's edge**: it keeps the phase and leaves the
  call's releases alone (`RelFrame`);
- `SeqR`, the spine at these edges (an abbreviation);
- `OpenCert`, **the opening certificate**: at `idle`, no release of the
  call's in flight (`ClosedEntry`); at `rel a rcT temp`, the state is the
  end of a stretch of the run that starts with no release of the call's in
  flight, opens with the check, and then has other threads' steps alone,
  `W` the writer index it reaches.

Proved (not trusted):
- what an open release's certificate gives at the cut
  (`OpenCert.slice`: the call's release records are the one on `a`;
  `OpenCert.rec`, `OpenCert.callRel`, `OpenCert.count_release`; no
  increment check of the call's, `OpenCert.noCheck`; no deletion's or
  cleanup's release for the call, `OpenCert.noDel`, `OpenCert.noMark`; the
  call marks nothing, `OpenCert.idle`; the writer index is empty,
  `OpenCert.idx_nil`);
- the embeddings: a `GRunS.Seq` run whose other threads' steps each keep
  `RelFrame` is a `SeqR` one at `idle` (`SeqR.of_seq`); a `SeqR` witness
  whose own edges are all of the `idle` arm is a `GRunS.Seq` one
  (`SeqR.old_seq`, `SeqR.of_old`);
- sequenced progress, each a one-step `SeqR` witness: the check
  (`SeqR.open_progress`), the nonfinal landing (`SeqR.land_progress`, and
  `SeqR.land_progress_disc` with its ownership premises from
  `DisciplineS`), the final landing (`SeqR.final_progress`);
- the discipline: `SeqR` keeps `DisciplineS` at the index it reaches
  (`SeqR.disc`), and at every state of the run at some writer index
  (`SeqR.disc_all`);
- along a discipline-seeded opening stretch the target stays shared
  (`SeqR.open_shared`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **The call's release phase** (trusted, docs/TRUST.md; OPSPLIT 3,
OP3-5): no release of the call's open in this run (`idle`), or one open
on `a` at the count `rcT` its test read, `temp` a later run's label. The
phase is the run's: that no record of the call's is in flight at an
`idle` cut is not the phase's but `OpenCert`'s (`ClosedEntry`). -/
inductive PhaseR where
  | idle
  | rel (a : Nat) (rcT : Int) (temp : Bool)
  deriving DecidableEq, Repr

/-- **The call's own edge of its sequenced release** (trusted,
docs/TRUST.md; OPSPLIT 3, OP3-5): at `idle`, an ordinary own step
(`GRunS.seqOwn`) staying `idle`, or the release check opening
`rel a rcT temp`; at `rel a rcT temp`, the landing (`commit` or `final`)
on `a` closing it. -/
def OwnE_R (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (φ : PhaseR) (c p : Nat → Nat) (s s₁ : RunState) (φ₁ : PhaseR) : Prop :=
  (φ = .idle ∧ φ₁ = .idle ∧ GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s₁ ()) ∨
  (∃ a rcT t, φ = .idle ∧ φ₁ = .rel a rcT t ∧ OwnRel A tid hf W (.check a rcT) c p s s₁) ∨
  (∃ a rcT t, φ = .rel a rcT t ∧ φ₁ = .idle ∧
    (OwnRel A tid hf W (.commit a) c p s s₁ ∨ OwnRel A tid hf W (.final a) c p s s₁))

/-- **Another thread's edge of the call's sequenced release** (trusted,
docs/TRUST.md; OPSPLIT 3, OP3-5): it keeps the phase and leaves the
call's releases alone (`RelFrame`). -/
def EnvE_R (tid : Nat) (_ : List Nat) (φ : PhaseR) (_ _ : Nat → Nat) (s s₁ : RunState)
    (φ₁ : PhaseR) : Prop :=
  φ₁ = φ ∧ RelFrame tid s s₁

/-- **The call's sequenced release** (trusted, docs/TRUST.md; OPSPLIT 3,
OP3-5): the spine `GRunS.SeqOn` at the phase `PhaseR`, the own edge
`OwnE_R` and the other threads' condition `EnvE_R`. -/
abbrev SeqR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) :
    List Nat → PhaseR → RunState → List RunStep → PhaseR → Prop :=
  GRunS.SeqOn A Ψ PhaseR (OwnE_R A Ψ Q₀ Q tid hf) (EnvE_R tid) Q P tid hf

/-- **The opening certificate** (trusted, docs/TRUST.md; OPSPLIT 3,
OP3-5): at `idle`, no release of the call's in flight; at
`rel a rcT temp`, `s` ends a `SeqR` stretch that starts with no release of
the call's in flight (`ClosedEntry`), opens with an own step to
`rel a rcT temp` and then has other threads' steps alone, `W` the index it
reaches. -/
def OpenCert (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (s : RunState) : PhaseR → Prop
  | .idle => ClosedEntry tid s.g
  | .rel a rcT t => ∃ (s₀ s₁ : RunState) (W₀ : List Nat) (trE : List RunStep),
      ClosedEntry tid s₀.g ∧
      SeqR A Ψ Q₀ Q P tid hf W₀ .idle s₀ (⟨true, fun _ => 0, fun _ => 0, s₁⟩ :: trE) (.rel a rcT t) ∧
      (∀ st ∈ trE, st.own = false) ∧ RunStep.last s₁ trE = s ∧
      GRunS.endW (s₀.g.callW W₀ s₁.g) s₁ trE = W

/-- Each of another thread's steps of the trace keeps `RelFrame` (not
trusted): `SeqR.of_seq`'s premise. -/
def RunStep.EnvFramed (tid : Nat) : RunState → List RunStep → Prop
  | _, [] => True
  | s, st :: tr => (st.own = false → RelFrame tid s st.post) ∧ RunStep.EnvFramed tid st.post tr

/-- The own edge of `GRunS.Seq` at the `idle` phase (not trusted):
`OwnE_R`'s first arm alone. -/
def OwnE_old (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat) :
    List Nat → PhaseR → (Nat → Nat) → (Nat → Nat) → RunState → RunState → PhaseR → Prop :=
  fun W φ c p s s₁ φ₁ => φ = .idle ∧ φ₁ = .idle ∧ GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s₁ ()

/-! ## Release steps: writers, `RelFrame` -/

/-- Every release step of the call's keeps the writers in flight. -/
theorem OwnRel.writers_eq {tid : Nat} {hf : Nat → Nat} {W : List Nat} {act : RelAct}
    {c p : Nat → Nat} {s s₁ : RunState} (h : OwnRel A tid hf W act c p s s₁) :
    s₁.g.writers = s.g.writers := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => unfold GState.writers; rw [pend]; rfl
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    unfold GState.writers; rw [pend]; exact GState.writers_erase_release s.g tid _
  | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    unfold GState.writers; rw [pend]; exact GState.writers_erase_release s.g tid _

/-- The check starts from a state with no writer whose destination is in
the live index. -/
theorem OwnRel.check_noWriter {tid : Nat} {hf : Nat → Nat} {W : List Nat} {a : Nat} {rcT : Int}
    {c p : Nat → Nat} {s s₁ : RunState} (h : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    ∀ w ∈ s.g.writers, w.dst ∉ W := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ noWriter => exact noWriter

theorem RelFrame.refl (tid : Nat) (s : RunState) : RelFrame tid s s := fun _ => ⟨rfl, rfl, rfl⟩

theorem RelFrame.trans {tid : Nat} {s s₁ s₂ : RunState} (h₁ : RelFrame tid s s₁)
    (h₂ : RelFrame tid s₁ s₂) : RelFrame tid s s₂ := fun a =>
  ⟨(h₂ a).1.trans (h₁ a).1, (h₂ a).2.1.trans (h₁ a).2.1, (h₂ a).2.2.trans (h₁ a).2.2⟩

/-- With no own step, the writer index stays empty. -/
theorem GRunS.endW_nil_env {s : RunState} {tr : List RunStep} (h : ∀ st ∈ tr, st.own = false) :
    GRunS.endW [] s tr = [] := by
  induction tr generalizing s with
  | nil => rfl
  | cons st tr ih =>
    obtain ⟨own, c, p, s'⟩ := st
    have ho : own = false := h _ (List.mem_cons_self ..)
    subst ho
    show GRunS.endW (s'.g.keepW []) s' tr = []
    rw [show s'.g.keepW [] = [] by simp [GState.keepW]]
    exact ih fun st hs => h st (List.mem_cons_of_mem _ hs)

/-- A release record of a thread's parks a reference to its target: under
the discipline, the target is held, allocated and off the deletion
list. -/
theorem DisciplineS.rec_live {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState}
    {t a : Nat} (hd : DisciplineS Q P hf W s) (hrec : .release t a ∈ s.g.pend) :
    1 ≤ s.g.held a ∧ a ∉ s.g.D ∧ ∃ o, s.g.V.heap a = some o := by
  have hpa : 1 ≤ s.g.pendHeld a := by
    have := GState.pendHeld_erase_release hrec a; simp [single] at this; omega
  have heldA : 1 ≤ s.g.held a := by have := hd.committed a; omega
  exact ⟨heldA, hd.inv.1.held_live heldA⟩

section Seq

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-! ## Env-only stretches -/

/-- **An env-only stretch of `SeqR` keeps the phase**, the call's
releases (`RelFrame`, chained), the call's increment checks and the call's
markings. -/
theorem SeqR.env_tail {W : List Nat} {φ φₑ : PhaseR} {s : RunState} {tr : List RunStep}
    (h : SeqR A Ψ Q₀ Q P tid hf W φ s tr φₑ) (henv : ∀ st ∈ tr, st.own = false) :
    φₑ = φ ∧ RelFrame tid s (RunStep.last s tr) ∧
      (∀ b, (RunStep.last s tr).g.pend.count (.staleCheck tid b) =
        s.g.pend.count (.staleCheck tid b)) ∧
      (RunStep.last s tr).g.marks.filter (·.byCall) = s.g.marks.filter (·.byCall) := by
  induction h with
  | done => exact ⟨rfl, RelFrame.refl _ _, fun _ => rfl, rfl⟩
  | own _ _ _ _ _ _ => exact absurd (henv _ (List.mem_cons_self ..)) (by simp)
  | env step frame _ ih =>
    obtain ⟨hφ, hfr⟩ := frame
    obtain ⟨h1, h2, h3, h4⟩ := ih fun st hs => henv st (List.mem_cons_of_mem _ hs)
    exact ⟨h1.trans hφ, hfr.trans h2, fun b => (h3 b).trans (step.callChecks b),
      h4.trans step.callMarks⟩

/-- **The head of an opening stretch is the check**: a `SeqR` witness from
`idle` to `rel a rcT t` whose steps after the first are the other
threads' opens with `OwnRel`'s check on `a` at `rcT`, from a state with no
increment check of the call's in flight. -/
theorem SeqR.head_check {W₀ : List Nat} {c p : Nat → Nat} {s₀ s₁ : RunState}
    {trE : List RunStep} {a : Nat} {rcT : Int} {t : Bool}
    (h : SeqR A Ψ Q₀ Q P tid hf W₀ .idle s₀ (⟨true, c, p, s₁⟩ :: trE) (.rel a rcT t))
    (henv : ∀ st ∈ trE, st.own = false) :
    OwnRel A tid hf W₀ (.check a rcT) c p s₀ s₁ ∧ (∀ b, s₀.g.pend.count (.staleCheck tid b) = 0) ∧
      SeqR A Ψ Q₀ Q P tid hf (s₀.g.callW W₀ s₁.g) (.rel a rcT t) s₁ trE (.rel a rcT t) := by
  cases h with
  | own step seqCheck _ _ rest =>
    obtain ⟨hφ, -⟩ := SeqR.env_tail rest henv
    subst hφ
    rcases step with ⟨-, h1, -⟩ | ⟨_, _, _, -, h1, hr⟩ | ⟨_, _, _, h0, -⟩
    · cases h1
    · cases h1
      refine ⟨hr, fun b => Nat.eq_zero_of_not_pos fun hpos => ?_, rest⟩
      have := seqCheck b hpos
      rw [hr.staleCheck_count] at this
      exact Nat.lt_irrefl _ this
    · cases h0

/-! ## The opening certificate at the cut -/

/-- An open release's certificate, unfolded: the opening check, from a
state with no release and no increment check of the call's in flight, and
the env-only stretch after it. -/
theorem OpenCert.head {W : List Nat} {s : RunState} {a : Nat} {rcT : Int} {t : Bool}
    (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) :
    ∃ (s₀ s₁ : RunState) (W₀ : List Nat) (trE : List RunStep), ClosedEntry tid s₀.g ∧
      OwnRel A tid hf W₀ (.check a rcT) (fun _ => 0) (fun _ => 0) s₀ s₁ ∧
      (∀ b, s₀.g.pend.count (.staleCheck tid b) = 0) ∧
      SeqR A Ψ Q₀ Q P tid hf (s₀.g.callW W₀ s₁.g) (.rel a rcT t) s₁ trE (.rel a rcT t) ∧
      (∀ st ∈ trE, st.own = false) ∧ RunStep.last s₁ trE = s ∧
      GRunS.endW (s₀.g.callW W₀ s₁.g) s₁ trE = W := by
  obtain ⟨s₀, s₁, W₀, trE, hc, hseq, henv, hlast, hW⟩ := h
  obtain ⟨hr, hnc, rest⟩ := SeqR.head_check hseq henv
  exact ⟨s₀, s₁, W₀, trE, hc, hr, hnc, rest, henv, hlast, hW⟩

/-- An env-only stretch of `SeqR` keeps the call's window
(`OtherStepT.callWin`). -/
theorem SeqR.env_callWin {W : List Nat} {φ φₑ : PhaseR} {s : RunState} {tr : List RunStep}
    (h : SeqR A Ψ Q₀ Q P tid hf W φ s tr φₑ) (henv : ∀ st ∈ tr, st.own = false) :
    (RunStep.last s tr).callWin = s.callWin := by
  induction h with
  | done => rfl
  | own _ _ _ _ _ _ => exact absurd (henv _ (List.mem_cons_self ..)) (by simp)
  | env step _ _ ih =>
    exact (ih fun st hs => henv st (List.mem_cons_of_mem _ hs)).trans step.callWin

/-- **No window of the call's at an open cut**: the opening check is a
release step, which runs with the call's window closed
(`OwnRel.callWin_none`), and the other threads' steps
after it keep the call's window (`SeqR.env_callWin`). -/
theorem OpenCert.callWin_none {W : List Nat} {s : RunState} {a : Nat} {rcT : Int} {t : Bool}
    (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) : s.callWin = none := by
  obtain ⟨s₀, s₁, W₀, trE, -, hseq, henv, hlast, -⟩ := h
  cases hseq with
  | own step _ _ _ rest =>
    obtain ⟨hφ, -⟩ := SeqR.env_tail rest henv
    subst hφ
    rcases step with ⟨-, h1, -⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, h0, -⟩
    · cases h1
    · rw [← hlast, SeqR.env_callWin rest henv]; exact hr.callWin_none.2
    · cases h0

variable {W : List Nat} {s : RunState} {a : Nat} {rcT : Int} {t : Bool}

/-- **The call's release records at an open cut, counted**: one on `a`,
none on any other target. -/
theorem OpenCert.count_release (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) (b : Nat) :
    s.g.pend.count (.release tid b) = if b = a then 1 else 0 := by
  obtain ⟨s₀, _, _, _, hc, hr, -, rest, henv, hlast, -⟩ := h.head
  obtain ⟨-, hfr, -⟩ := SeqR.env_tail rest henv
  rw [hlast] at hfr
  have e := hr.check_eq
  subst e
  rw [(hfr b).1]
  show (PendingOp.release tid a :: s₀.g.pend).count (.release tid b) = _
  rw [List.count_cons, List.count_eq_zero.mpr hc.not_rel]
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb, Ne.symm hb]

/-- The open release's record is in flight. -/
theorem OpenCert.rec (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) :
    .release tid a ∈ s.g.pend :=
  List.count_pos_iff.mp (by rw [h.count_release a]; simp)

/-- The operations in flight selected by a predicate that holds of the
call's release record on `a` and of none but the call's release records
are that record alone, at an open cut. -/
theorem OpenCert.filter_rel (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t))
    {p : PendingOp → Bool} (hx : p (.release tid a) = true)
    (hp : ∀ b, p b = true → ∃ x, b = .release tid x) :
    s.g.pend.filter p = [.release tid a] := by
  have hcnt := h.count_release
  have hall : ∀ b ∈ s.g.pend.filter p, b = .release tid a := by
    intro b hb
    obtain ⟨hm, hpb⟩ := List.mem_filter.mp hb
    obtain ⟨x, rfl⟩ := hp b hpb
    have hx' := hcnt x
    have hpos := List.count_pos_iff.mpr hm
    by_cases e : x = a
    · rw [e]
    · simp [e] at hx'; omega
  show _ = List.replicate 1 _
  refine List.eq_replicate_iff.mpr ⟨?_, hall⟩
  rw [← (List.count_eq_length.mpr fun b hb => (hall b hb).symm), List.count_filter hx, hcnt a]
  simp

/-- **The call's release records at an open cut are the one**
(`OpenCert`'s slice): in the order of the operations in flight, the
call's release records are exactly `.release tid a`. -/
theorem OpenCert.slice (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) :
    (s.g.pend.filter fun op => match op with
      | .release t' _ => t' == tid
      | _ => false) = [.release tid a] :=
  h.filter_rel (by simp) fun b hb => by cases b <;> simp_all

/-- The call's release records at an open cut park one reference, to
`a`. -/
theorem OpenCert.callRel (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) :
    callRel tid s.g = single a := by
  funext q
  unfold LeanObjectModel.callRel
  rw [h.filter_rel]
  all_goals first
    | (intro b hb; cases b <;> simp_all; done)
    | (simp; done)
    | (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; rfl)

/-- No increment check of the call's is in flight at an open cut. -/
theorem OpenCert.noCheck (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) (b : Nat) :
    s.g.pend.count (.staleCheck tid b) = 0 := by
  obtain ⟨_, _, _, _, -, hr, hnc, rest, henv, hlast, -⟩ := h.head
  obtain ⟨-, -, hck, -⟩ := SeqR.env_tail rest henv
  rw [← hlast, hck b, hr.staleCheck_count, hnc b]

/-- No deletion releases for the call at an open cut. -/
theorem OpenCert.noDel (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) (b : Nat) :
    s.g.dels.countP (fun r => decide (r.rel = some (tid, b))) = 0 := by
  obtain ⟨s₀, _, _, _, hc, hr, -, rest, henv, hlast, -⟩ := h.head
  obtain ⟨-, hfr, -⟩ := SeqR.env_tail rest henv
  rw [hlast] at hfr
  have e := hr.check_eq
  subst e
  rw [(hfr b).2.1]
  show s₀.g.dels.countP _ = 0
  rw [List.countP_eq_zero]
  intro r hr' hrel
  apply hc
  unfold GState.releasers
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨r, hr', ?_⟩))
  simp only [decide_eq_true_eq] at hrel
  simp [DelRun.releaser?, hrel]

/-- No failed marking's cleanup releases for the call at an open cut. -/
theorem OpenCert.noMark (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) (b : Nat) :
    s.g.marks.countP (fun r => decide (r.rel = some (tid, b))) = 0 := by
  obtain ⟨s₀, _, _, _, hc, hr, -, rest, henv, hlast, -⟩ := h.head
  obtain ⟨-, hfr, -⟩ := SeqR.env_tail rest henv
  rw [hlast] at hfr
  have e := hr.check_eq
  subst e
  rw [(hfr b).2.2]
  show s₀.g.marks.countP _ = 0
  rw [List.countP_eq_zero]
  intro r hr' hrel
  apply hc
  unfold GState.releasers
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨r, hr', ?_⟩)
  simp only [decide_eq_true_eq] at hrel
  simp [Marking.releaser?, hrel]

/-- **The call marks nothing at an open cut**: the check starts and ends
so, and the other threads leave the call's markings alone. -/
theorem OpenCert.idle (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) : s.g.CallIdle := by
  obtain ⟨_, _, _, _, -, hr, -, rest, henv, hlast, -⟩ := h.head
  obtain ⟨-, -, -, hmk⟩ := SeqR.env_tail rest henv
  rw [hlast] at hmk
  have hidle := hr.idle.2
  intro r hr'
  cases hb : r.byCall with
  | false => rfl
  | true =>
    have hm : r ∈ s.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr', hb⟩
    rw [hmk] at hm
    have := hidle r (List.mem_filter.mp hm).1
    rw [hb] at this
    cases this

/-- **The writer index at an open cut is empty**: the check starts no
writer and has none of the call's in flight, and the other threads' steps
keep the index within itself. -/
theorem OpenCert.idx_nil (h : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) : W = [] := by
  obtain ⟨s₀, s₁, W₀, _, -, hr, -, -, henv, -, hW⟩ := h.head
  rw [← hW]
  have h0 : s₀.g.callW W₀ s₁.g = [] := by
    have hnw := hr.check_noWriter
    have hwr := hr.writers_eq
    unfold GState.callW
    rw [List.filter_eq_nil_iff]
    intro d hd
    rw [hwr] at hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    simp only [decide_eq_true_eq, not_or, Decidable.not_not]
    exact ⟨hnw w hw, List.mem_map_of_mem hw⟩
  rw [h0]
  exact GRunS.endW_nil_env henv

/-! ## Embeddings -/

/-- **A `GRunS.Seq` run whose other threads' steps keep `RelFrame` is a
`SeqR` one at `idle`.** -/
theorem SeqR.of_seq {s : RunState} {tr : List RunStep} (h : GRunS.Seq A Ψ Q₀ Q P tid hf W s tr)
    (hfr : RunStep.EnvFramed tid s tr) : SeqR A Ψ Q₀ Q P tid hf W .idle s tr .idle := by
  induction h with
  | done W s => exact .done W PhaseR.idle s
  | own step h₁ h₂ h₃ _ ih =>
    obtain ⟨-, hf₂⟩ := hfr
    exact .own (Or.inl ⟨rfl, rfl, step⟩) h₁ h₂ h₃ (ih hf₂)
  | env step _ ih =>
    obtain ⟨hf₁, hf₂⟩ := hfr
    exact .env step (And.intro rfl (hf₁ rfl)) (ih hf₂)

/-- **A `SeqR`-shaped witness whose own edges are all ordinary own steps
at `idle` is a `GRunS.Seq` one.** -/
theorem SeqR.old_seq {φ φₑ : PhaseR} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ PhaseR (OwnE_old A Ψ Q₀ Q tid hf) (EnvE_R tid) Q P tid hf W φ s tr φₑ) :
    GRunS.Seq A Ψ Q₀ Q P tid hf W s tr := by
  induction h with
  | done W _ s => exact .done W s
  | own step h₁ h₂ h₃ _ ih =>
    obtain ⟨-, -, hs⟩ := step
    exact .own hs h₁ h₂ h₃ ih
  | env step _ _ ih => exact .env step ih

/-- ... and it is a `SeqR` one (`OwnE_R`'s first arm). -/
theorem SeqR.of_old {φ φₑ : PhaseR} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ PhaseR (OwnE_old A Ψ Q₀ Q tid hf) (EnvE_R tid) Q P tid hf W φ s tr φₑ) :
    SeqR A Ψ Q₀ Q P tid hf W φ s tr φₑ :=
  GRunS.SeqOn.imp (fun _ _ _ _ _ _ _ h => Or.inl h) (fun _ _ _ _ _ _ _ h => h) h

/-! ## Sequenced progress -/

/-- **The check is available as a step of `SeqR`** from `idle`: `OwnRel`'s
check premises, the call's reference to the target its root
(`CallAccessible`), no writer of the call's and no increment check of the
call's in flight; its endpoint the record pushed, the call's reference
moved into it. -/
theorem SeqR.open_progress {o : Obj} (t : Bool) (bound : tid < threadBound)
    (free : tid ∉ s.g.releasers) (notD : a ∉ s.g.D) (obj : s.g.V.heap a = some o)
    (obs : o.1.rc = rcT) (word : CountWordAt A s.g.V s.g.rd a) (lo : Layout.rcStickyDrop < rcT)
    (hi : rcT < 0) (owned : 1 ≤ s.mine a) (idle : s.g.CallIdle)
    (noWriter : ∀ w ∈ s.g.writers, w.dst ∉ W)
    (noCheck : ∀ b, s.g.pend.count (.staleCheck tid b) = 0) (noWin : s.callWin = none) :
    SeqR A Ψ Q₀ Q P tid hf W .idle s
      [⟨true, fun _ => 0, fun _ => 0, ⟨{ s.g with pend := .release tid a :: s.g.pend },
        fun q => s.mine q - single a q, s.mineTok, s.hfTok, s.callWin⟩⟩] (.rel a rcT t) := by
  subst obs
  have access : CallAccessible hf s a := .root (.inl (by omega))
  refine .own (Or.inr (Or.inl ⟨a, o.1.rc, t, rfl, rfl,
    OwnRel.check_avail bound free notD obj word lo hi owned access idle noWriter noWin⟩)) ?_ ?_ ?_
    (.done _ _ _)
  · intro b hb; rw [noCheck b] at hb; exact absurd hb (Nat.lt_irrefl 0)
  · rintro ⟨w, hw, hW⟩; exact absurd hW (noWriter w hw)
  · rintro ⟨w, hw, hW⟩; exact absurd hW (noWriter w hw)

/-- **The nonfinal landing is available as a step of `SeqR`** at an open
cut: the record's reference the threads' (`1 ≤ held a`), the target off
the deletion list, and `OwnRel`'s landing premises, the count update
supplied. No premise on the call's markings, increment checks or writers:
the certificate gives that the call marks nothing (`OpenCert.idle`) and has
no increment check in flight (`OpenCert.noCheck`), and the landing erases
the record, so it changes the operations in flight (`seqWriter`). -/
theorem SeqR.land_progress {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (cert : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) (heldA : 1 ≤ s.g.held a)
    (notD : a ∉ s.g.D) (obj : s.g.V.heap a = some o) (lo : Layout.rcStuckSt < o.1.rc)
    (hi : o.1.rc < -1) (word : CountWordAt A s.g.V s.g.rd a) (apart : s.g.V.CountApart a)
    (update : RcUpdate (fun rc => rc + 1) a s.g.V s.g.rd V' rd') :
    ∃ s₁ : RunState, s₁.g.V = V' ∧ s₁.g.rd = rd' ∧
      SeqR A Ψ Q₀ Q P tid hf W (.rel a rcT t) s [⟨true, single a, fun _ => 0, s₁⟩] .idle := by
  have hrec := cert.rec
  have hnc := cert.noCheck
  refine ⟨⟨{ s.g with V := V', rd := rd', held := (fun q => s.g.held q - single a q),
                      pend := s.g.pend.erase (.release tid a) }, s.mine, s.mineTok, s.hfTok, s.callWin⟩,
    rfl, rfl, ?_⟩
  refine .own (Or.inr (Or.inr ⟨a, rcT, t, rfl, rfl, Or.inl
    (OwnRel.commit_avail hrec heldA notD obj lo hi word apart update cert.idle
      cert.callWin_none)⟩)) ?_ ?_ ?_
    (.done _ _ _)
  · intro b hb; rw [hnc b] at hb; exact absurd hb (Nat.lt_irrefl 0)
  · intro _; exact pend_ne_of_erase hrec rfl
  · rintro _ ⟨b, hb⟩; rw [hnc b] at hb; exact absurd hb (Nat.lt_irrefl 0)

/-- **The nonfinal landing under the discipline**: `SeqR.land_progress`
with the record's reference held and the target off the deletion list
from `DisciplineS` (`DisciplineS.committed`, `GlobalCount.held_live`). -/
theorem SeqR.land_progress_disc {W' : List Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (cert : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) (hd : DisciplineS Q P hf W' s)
    (obj : s.g.V.heap a = some o) (lo : Layout.rcStuckSt < o.1.rc) (hi : o.1.rc < -1)
    (word : CountWordAt A s.g.V s.g.rd a) (apart : s.g.V.CountApart a)
    (update : RcUpdate (fun rc => rc + 1) a s.g.V s.g.rd V' rd') :
    ∃ s₁ : RunState, s₁.g.V = V' ∧ s₁.g.rd = rd' ∧
      SeqR A Ψ Q₀ Q P tid hf W (.rel a rcT t) s [⟨true, single a, fun _ => 0, s₁⟩] .idle :=
  have hl := hd.rec_live cert.rec
  SeqR.land_progress cert hl.1 hl.2.1 obj lo hi word apart update

/-- **The final landing is available as a step of `SeqR`** at an open cut
on a target at `-1`, in the atomic drop's domain with the record's unit as
its reference, the cold drop's outcome supplied; the ledger's new suffix
is the drop's skips. -/
theorem SeqR.final_progress {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (cert : OpenCert A Ψ Q₀ Q P tid hf W s (.rel a rcT t)) (obj : s.g.V.heap a = some o)
    (rc : o.1.rc = -1) (pre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    (cold : DecRefCold a s.g.V s.g.rd (.ok (V', rd'))) :
    ∃ (s₁ : RunState) (L₂ : List InFlight), s₁.g.V = V' ∧ s₁.g.rd = rd' ∧
      s₁.g.L = s.g.L ++ L₂ ∧ DropSkips s.g.V.heap V'.heap a L₂ ∧
      SeqR A Ψ Q₀ Q P tid hf W (.rel a rcT t) s [⟨true, single a, fun _ => 0, s₁⟩] .idle := by
  have hrec := cert.rec
  have hnc := cert.noCheck
  have hroot : ∀ o', s.g.V.heap a = some o' → o'.1.rc = 1 ∨ o'.1.rc < 0 :=
    fun o' ho' => by rw [obj] at ho'; cases ho'; exact .inr (by omega)
  obtain ⟨L₂, hsk, hat, hinv, -⟩ := pre.decRefCold_skips hroot cold
  refine ⟨⟨{ s.g with V := V', rd := rd', held := (fun q => s.g.held q - single a q),
                      L := s.g.L ++ L₂, pend := s.g.pend.erase (.release tid a) }, s.mine,
      s.mineTok, s.hfTok, s.callWin⟩,
    L₂, rfl, rfl, rfl, hsk, ?_⟩
  refine .own (Or.inr (Or.inr ⟨a, rcT, t, rfl, rfl, Or.inr
    (OwnRel.final hrec obj rc pre cold hat hsk rfl rfl hinv rfl rfl rfl rfl rfl rfl rfl cert.idle rfl
      rfl rfl cert.callWin_none)⟩)) ?_ ?_ ?_ (.done _ _ _)
  · intro b hb; rw [hnc b] at hb; exact absurd hb (Nat.lt_irrefl 0)
  · intro _; exact pend_ne_of_erase hrec rfl
  · rintro _ ⟨b, hb⟩; rw [hnc b] at hb; exact absurd hb (Nat.lt_irrefl 0)

end Seq

/-! ## The discipline -/

section Disc

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **An own edge of `SeqR` keeps `DisciplineS`** at the index after it:
an ordinary own step (`DisciplineS.ownStepS`), or a release step
(`OwnRel.check_disc`, `OwnRel.commit_disc`, `OwnRel.final_disc`), which
keeps the writers (`DisciplineS.callW_of_noStart`). -/
theorem SeqR.own_disc {W : List Nat} {φ φ₁ : PhaseR} {c p : Nat → Nat} {s s₁ : RunState}
    (step : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s₁ φ₁) (hd : DisciplineS Q P hf W s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    DisciplineS Q P hf (s.g.callW W s₁.g) s₁ := by
  have nost : ∀ {act : RelAct}, OwnRel A tid hf W act c p s s₁ →
      ∀ w ∈ s₁.g.writers, w.dst ∈ s.g.writers.map (·.dst) := fun hr w hw => by
    rw [hr.writers_eq] at hw
    exact List.mem_map_of_mem hw
  rcases step with ⟨-, -, hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, -, -, hr | hr⟩
  · exact hd.ownStepS hs hQ₀ hM
  · exact (hr.check_disc hd).callW_of_noStart (nost hr)
  · exact (hr.commit_disc hd).callW_of_noStart (nost hr)
  · exact (hr.final_disc hd).callW_of_noStart (nost hr)

/-- **`SeqR` keeps `DisciplineS`** at the index and state it reaches. -/
theorem SeqR.disc {W : List Nat} {φ φₑ : PhaseR} {s : RunState} {tr : List RunStep}
    (h : SeqR A Ψ Q₀ Q P tid hf W φ s tr φₑ) (hd : DisciplineS Q P hf W s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    DisciplineS Q P hf (GRunS.endW W s tr) (RunStep.last s tr) := by
  induction h with
  | done => exact hd
  | own step _ _ _ _ ih => exact ih (SeqR.own_disc step hd hQ₀ hM)
  | env step _ _ ih => exact ih (hd.otherStepT step)

/-- **`SeqR` keeps `DisciplineS` at every state**, at some writer index
(the proof carries the one the witness reaches there). -/
theorem SeqR.disc_all {W : List Nat} {φ φₑ : PhaseR} {s : RunState} {tr : List RunStep}
    (h : SeqR A Ψ Q₀ Q P tid hf W φ s tr φₑ) (hd : DisciplineS Q P hf W s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) :
    ∀ u ∈ tr.map RunStep.post, ∃ W', DisciplineS Q P hf W' u := by
  induction h with
  | done => intro u hu; cases hu
  | own step _ _ _ _ ih =>
    have hd' := SeqR.own_disc step hd hQ₀ hM
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, hd'⟩
    · exact ih hd' u hu
  | env step _ _ ih =>
    have hd' := hd.otherStepT step
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, hd'⟩
    · exact ih hd' u hu

/-! ## Sharedness along an opening stretch -/

/-- **Another thread's step keeps a parked target shared**: under the
discipline, with the call's record on `a` in flight after the step (so
`a` allocated there, `DisciplineS.rec_live`), the legacy image's one or
two `EnvStepP` steps keep it shared (`EnvStepP.shared_fwd`, the
intermediate state's discipline and record as `DisciplineS.otherStepT_or`
has them), and a writer's partial landing keeps its sharedness
(`WriterLand.heap_fwd`). -/
theorem OtherStepT.shared_rel {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {a : Nat}
    (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s)
    (hrec' : .release tid a ∈ s'.g.pend)
    (hsh : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false) :
    ∃ o, s'.g.V.heap a = some o ∧ isUnshared o.1.rc = false := by
  obtain ⟨o, ho, hu⟩ := hsh
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W →
      s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) := fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  obtain ⟨-, -, o', ho'⟩ := (hd.otherStepT h).rec_live hrec'
  rcases h.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', b', he⟩ | ⟨_, _, _, _, -, hl⟩
  · exact ⟨o', ho', EnvStepP.shared_fwd hP.step ho ho' hu⟩
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) :=
      fun w => by rw [he, List.count_erase]; simp
    have hg : ∀ y (op : PendingOp), op.getWord? y ≠ none →
        s'.g.pend.count op = s₂.g.pend.count op := fun y op hop => by
      rw [he, List.count_erase]
      have : (PendingOp.staleCheck t' b' == op) = false := by
        rw [beq_eq_false_iff_ne]; intro e; subst e; exact hop rfl
      simp [this]
    have hd₂ := (hd.otherStepP hP₁ (fun w hw => by rw [← hc w]; exact hkeep w hw)
      (hcw₂.trans h.callWin) fun y hy op hop => by
        rw [← hg y op hop]; exact h.callWinRec y hy op hop).2.1
    have hrec₂ : .release tid a ∈ s₂.g.pend := by
      rw [he] at hrec'; exact List.mem_of_mem_erase hrec'
    obtain ⟨-, -, o₂, ho₂⟩ := hd₂.rec_live hrec₂
    exact ⟨o', ho', EnvStepP.shared_fwd hP₂.step ho₂ ho' (EnvStepP.shared_fwd hP₁.step ho ho₂ hu)⟩
  · obtain ⟨o₁, ho₁, -, -, hu₁, -⟩ := hl.heap_fwd ho
    exact ⟨o₁, ho₁, hu₁.trans hu⟩

/-- An env-only stretch of `SeqR` keeps a target with the call's record in
flight shared, under the discipline. -/
theorem SeqR.env_shared {W : List Nat} {φ φₑ : PhaseR} {s : RunState} {tr : List RunStep}
    {a : Nat} (h : SeqR A Ψ Q₀ Q P tid hf W φ s tr φₑ) (henv : ∀ st ∈ tr, st.own = false)
    (hd : DisciplineS Q P hf W s) (hrec : .release tid a ∈ s.g.pend)
    (hsh : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false) :
    ∃ o, (RunStep.last s tr).g.V.heap a = some o ∧ isUnshared o.1.rc = false := by
  induction h with
  | done => exact hsh
  | own _ _ _ _ _ _ => exact absurd (henv _ (List.mem_cons_self ..)) (by simp)
  | @env _ _ _ _ _ _ _ s₁ _ step frame _ ih =>
    obtain ⟨-, hfr⟩ := frame
    have hrec' : .release tid a ∈ s₁.g.pend :=
      List.count_pos_iff.mp (by rw [(hfr a).1]; exact List.count_pos_iff.mpr hrec)
    exact ih (fun st hs => henv st (List.mem_cons_of_mem _ hs)) (hd.otherStepT step) hrec'
      (step.shared_rel hd hrec' hsh)

/-- **Along a discipline-seeded opening stretch the target stays shared**:
the check reads a count in `lean_dec_ref_cold`'s split band, and each
other thread's step after it keeps the target, held by the call's record,
shared (`OtherStepT.shared_rel`). So no such stretch ends with the target
at a positive count. -/
theorem SeqR.open_shared {W₀ : List Nat} {s₀ s₁ : RunState} {trE : List RunStep} {a : Nat}
    {rcT : Int} {t : Bool} (hd : DisciplineS Q P hf W₀ s₀)
    (h : SeqR A Ψ Q₀ Q P tid hf W₀ .idle s₀ (⟨true, fun _ => 0, fun _ => 0, s₁⟩ :: trE)
      (.rel a rcT t))
    (henv : ∀ st ∈ trE, st.own = false) :
    ∃ o, (RunStep.last s₁ trE).g.V.heap a = some o ∧ isUnshared o.1.rc = false := by
  obtain ⟨hr, -, rest⟩ := SeqR.head_check h henv
  have hd₁ := (hr.check_disc hd).callW_of_noStart fun w hw => by
    rw [hr.writers_eq] at hw
    exact List.mem_map_of_mem hw
  obtain ⟨o, obj, obs, lo, hi⟩ := hr.check_range
  have e := hr.check_eq
  have hrec : .release tid a ∈ s₁.g.pend := by rw [e]; exact List.mem_cons_self ..
  have hsh : ∃ o, s₁.g.V.heap a = some o ∧ isUnshared o.1.rc = false :=
    ⟨o, by rw [e]; exact obj, isUnshared_eq_false_iff.mpr
      ⟨by have : Layout.rcStuckSt < Layout.rcStickyDrop := by decide
          omega, by omega⟩⟩
  exact SeqR.env_shared rest henv hd₁ hrec hsh

end Disc

end LeanObjectModel
