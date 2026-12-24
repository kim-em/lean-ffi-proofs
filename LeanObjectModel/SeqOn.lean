/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.TempRunS

/-!
# A generic sequencing spine for the call's runs (OPSPLIT 3, OP3-5 S1a)

`GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s tr φₑ` is `GRunS.Seq`'s
sequencing witness with the call's own step and a per-edge condition on
the other threads' steps left as parameters, and with a phase `φ : Φ`
carried along the trace (`φₑ` the phase it ends at):
- an own edge is an `OwnE` one, which sees the live writer index `W`,
  the phase before and after, the references consumed and produced, and
  both states: one relation selects the step, its phase transition and
  anything a later run attaches to it;
- it obeys `GRunS.Seq`'s three guards verbatim: at each address `a`
  with a `.staleCheck tid a` record in flight it strictly lowers that
  record's multiplicity (`seqCheck`); while a writer whose destination is
  in `W` is in flight it changes the operations in flight (`seqWriter`),
  and, if a `.staleCheck tid a` record is in flight too for some `a`, the
  writer list (`seqSlot`; an inequality of the whole list, not that a
  particular writer of the call's advanced); its successor index is
  `GState.callW`;
- another thread's edge is an `OtherStepT` one at `W` satisfying `EnvE`,
  its successor index `GState.keepW`.

Its unrestricted instance is `GRunS.Seq` (`GRunS.seq_iff_seqOn`,
`GRunS.seq_eq_seqOn`): `Φ := Unit`, the own edge `OwnStepS` at the
writer predicate `GRunS.Seq` uses, and no condition on the other
threads' edges. The spine says nothing about drops: the call's split
drop (OP3-5's `OwnRel`, OP3-5-REL), its labelled run (OP3-5-TEMP), the
stale-read drop tests (RELAXRF-DROP) and the call's own deletion
(OP3-5-DEL) instantiate it in later work.

Proved: the spine splits at any cut through an intermediate phase
(`GRunS.SeqOn.append_iff`), is monotone in its edge relations
(`GRunS.SeqOn.imp`), and an env-only trace of it is a `GRunS.Seq` one
(`GRunS.SeqOn.seq_of_env`).

`GRunS.SeqOn` is trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **A generic sequencing spine** (trusted, docs/TRUST.md; OPSPLIT 3,
OP3-5): `GRunS.Seq` with the own edge a parameter `OwnE` (seeing the live
index `W`, the phases before and after, `c`, `p` and both states), a
condition `EnvE` on each other thread's edge, and a phase carried along
the trace, `φₑ` the phase at its end. `GRunS.Seq`'s guards (`seqCheck`,
`seqWriter`, `seqSlot`) and indices (`GState.callW`, `GState.keepW`) are
verbatim. Its unrestricted instance is `GRunS.Seq`
(`GRunS.seq_iff_seqOn`). -/
inductive GRunS.SeqOn (A : AddrProfile) (Ψ : RetPolicy) (Φ : Type)
    (OwnE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop)
    (EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop)
    (Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) :
    List Nat → Φ → RunState → List RunStep → Φ → Prop
  | done (W : List Nat) (φ : Φ) (s : RunState) : GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s [] φ
  | own {W : List Nat} {φ φ₁ φₑ : Φ} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep}
      (step : OwnE W φ c p s s₁ φ₁)
      (seqCheck : ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
        s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a))
      (seqWriter : (∃ w ∈ s.g.writers, w.dst ∈ W) → s₁.g.pend ≠ s.g.pend)
      (seqSlot : (∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck tid a)) →
        s₁.g.writers ≠ s.g.writers)
      (rest : GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf (s.g.callW W s₁.g) φ₁ s₁ tr φₑ) :
      GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s (⟨true, c, p, s₁⟩ :: tr) φₑ
  | env {W : List Nat} {φ φ₁ φₑ : Φ} {c p : Nat → Nat} {s s₁ : RunState} {tr : List RunStep}
      (step : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s₁)
      (frame : EnvE W φ c p s s₁ φ₁)
      (rest : GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf (s₁.g.keepW W) φ₁ s₁ tr φₑ) :
      GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s (⟨false, c, p, s₁⟩ :: tr) φₑ

/-- The own edge of `GRunS.Seq`, as a `GRunS.SeqOn` parameter (not
trusted): an `OwnStepS` step at the writer predicate `GRunS.Seq` uses, the
phase `Unit`. -/
def GRunS.seqOwn (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (W : List Nat) (_ : Unit) (c p : Nat → Nat) (s s₁ : RunState) (_ : Unit) : Prop :=
  OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s₁.g) hf c p s s₁

/-- No condition on another thread's edge (not trusted). -/
def GRunS.envAny (_ : List Nat) (_ : Unit) (_ _ : Nat → Nat) (_ _ : RunState) (_ : Unit) : Prop :=
  True

/-- **The unrestricted instance's witness is a `GRunS.Seq` one**, at any
`Unit` phases (stated with variable phases, so that induction on the
witness applies). -/
theorem GRunS.SeqOn.seq_of_unit {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat}
    {hf : Nat → Nat} {W : List Nat} {φ φₑ : Unit} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ Q₀ Q tid hf) GRunS.envAny Q P tid hf W φ s tr φₑ) :
    GRunS.Seq A Ψ Q₀ Q P tid hf W s tr := by
  induction h with
  | done W _ s => exact .done W s
  | own step h₁ h₂ h₃ _ ih => exact .own step h₁ h₂ h₃ ih
  | env step _ _ ih => exact .env step ih

/-- **`GRunS.Seq` is `GRunS.SeqOn`'s unrestricted instance**: its own edge
`GRunS.seqOwn`, no condition on the other threads' edges, the phase
`Unit`. -/
theorem GRunS.seq_iff_seqOn {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {W : List Nat} {s : RunState} {tr : List RunStep} :
    GRunS.Seq A Ψ Q₀ Q P tid hf W s tr ↔
      GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ Q₀ Q tid hf) GRunS.envAny Q P tid hf W () s tr () := by
  constructor
  · intro h
    induction h with
    | done W s => exact .done W () s
    | own step h₁ h₂ h₃ _ ih => exact .own step h₁ h₂ h₃ ih
    | env step _ ih => exact .env step trivial ih
  · exact GRunS.SeqOn.seq_of_unit

/-- **`GRunS.Seq` equals `GRunS.SeqOn`'s unrestricted instance**, as
relations. -/
theorem GRunS.seq_eq_seqOn {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} :
    GRunS.Seq A Ψ Q₀ Q P tid hf =
      fun W s tr => GRunS.SeqOn A Ψ Unit (GRunS.seqOwn A Ψ Q₀ Q tid hf) GRunS.envAny Q P tid hf
        W () s tr () := by
  funext W s tr
  exact propext GRunS.seq_iff_seqOn

/-- **`GRunS.SeqOn` splits at any cut**: a witness of `tr₁ ++ tr₂` is one
of `tr₁`, ending at some phase `φₘ`, and one of `tr₂` from `φₘ`, where
`tr₁` ends and at the index it reaches. -/
theorem GRunS.SeqOn.append_iff {Ψ : RetPolicy} {Φ : Type}
    {OwnE EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop}
    {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat} {φ φₑ : Φ} {s : RunState}
    {tr₁ tr₂ : List RunStep} :
    GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s (tr₁ ++ tr₂) φₑ ↔
      ∃ φₘ, GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s tr₁ φₘ ∧
        GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf (GRunS.endW W s tr₁) φₘ (RunStep.last s tr₁) tr₂ φₑ := by
  induction tr₁ generalizing W φ s with
  | nil =>
    constructor
    · intro h; exact ⟨φ, .done _ _ _, h⟩
    · rintro ⟨φₘ, h₁, h₂⟩
      cases h₁
      exact h₂
  | cons st tr ih =>
    obtain ⟨own, c, p, s₁⟩ := st
    cases own
    · constructor
      · intro h
        cases h with
        | env step frame rest =>
          obtain ⟨φₘ, h₁, h₂⟩ := ih.mp rest
          exact ⟨φₘ, .env step frame h₁, h₂⟩
      · rintro ⟨φₘ, h₁, h₂⟩
        cases h₁ with
        | env step frame rest => exact .env step frame (ih.mpr ⟨φₘ, rest, h₂⟩)
    · constructor
      · intro h
        cases h with
        | own step a₁ a₂ a₃ rest =>
          obtain ⟨φₘ, h₁, h₂⟩ := ih.mp rest
          exact ⟨φₘ, .own step a₁ a₂ a₃ h₁, h₂⟩
      · rintro ⟨φₘ, h₁, h₂⟩
        cases h₁ with
        | own step a₁ a₂ a₃ rest => exact .own step a₁ a₂ a₃ (ih.mpr ⟨φₘ, rest, h₂⟩)

/-- **`GRunS.SeqOn` is monotone in its edge relations**: a witness for
`OwnE` and `EnvE` is one for any relations they imply. -/
theorem GRunS.SeqOn.imp {Ψ : RetPolicy} {Φ : Type}
    {OwnE OwnE' EnvE EnvE' : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop}
    {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    (ho : ∀ W φ c p s s₁ φ₁, OwnE W φ c p s s₁ φ₁ → OwnE' W φ c p s s₁ φ₁)
    (he : ∀ W φ c p s s₁ φ₁, EnvE W φ c p s s₁ φ₁ → EnvE' W φ c p s s₁ φ₁)
    {W : List Nat} {φ φₑ : Φ} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s tr φₑ) :
    GRunS.SeqOn A Ψ Φ OwnE' EnvE' Q P tid hf W φ s tr φₑ := by
  induction h with
  | done W φ s => exact .done W φ s
  | own step h₁ h₂ h₃ _ ih => exact .own (ho _ _ _ _ _ _ _ step) h₁ h₂ h₃ ih
  | env step frame _ ih => exact .env step (he _ _ _ _ _ _ _ frame) ih

/-- **An env-only trace of `GRunS.SeqOn` is a `GRunS.Seq` one**: with no
own edge, the spine's witness forgets the phase and the env condition. -/
theorem GRunS.SeqOn.seq_of_env {Ψ : RetPolicy} {Φ : Type}
    {OwnE EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop}
    {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat} {φ φₑ : Φ} {s : RunState}
    {tr : List RunStep} (h : GRunS.SeqOn A Ψ Φ OwnE EnvE Q P tid hf W φ s tr φₑ)
    (henv : ∀ st ∈ tr, st.own = false) :
    GRunS.Seq A Ψ Q₀ Q P tid hf W s tr := by
  induction h with
  | done W _ s => exact .done W s
  | own _ _ _ _ _ _ => exact absurd (henv _ (List.mem_cons_self ..)) (by simp)
  | env step _ _ ih => exact .env step (ih fun st hs => henv st (List.mem_cons_of_mem _ hs))

end LeanObjectModel
