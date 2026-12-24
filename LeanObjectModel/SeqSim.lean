/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.TempRunOnProofs

/-!
# The simulation, generic in the cursor (OPSPLIT 3, OP3-5)

Not trusted (docs/TRUST.md, *Not trusted*): a lemma, no definition.
`SeqSim` is `DecSim` (DecEmbed.lean) with the cursor type `C`, the own
and other threads' edges at `PhaseR × C`, the step's events and the
writer family abstracted: an invariant on the spine's cuts, kept by its
own edges, each labelled at the accounting read off the cut, and by the
other threads' edges, the accounting kept, gives the labelled temporary
run and the log-carrying spine together, with the same log, and the
invariant at the end. The edges project to the release spine's
(`OwnE_R`, `EnvE_R`); the other threads' edges keep the cursor.
`DecSim`'s statement and proof are left as they are.
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-- **The simulation, generic in the cursor** (a proof device): `DecSim`
over a cursor `C`, own and other threads' edges `OwnE` and `EnvE` that
project to `OwnE_R` and `EnvE_R` (the latter keeping the cursor), the
step's events `Ev`, and the writer family `WrLab`. -/
theorem SeqSim {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
    {C Wr : Type} {WrLab : WrLabel PhaseR Wr}
    (OwnE EnvE : List Nat → PhaseR × C → (Nat → Nat) → (Nat → Nat) → RunState → RunState →
      PhaseR × C → Prop)
    (Ev : RunState → PhaseR → C → C → List TempEv)
    (hOwnR : ∀ {W : List Nat} {x x' : PhaseR × C} {c p : Nat → Nat} {s s' : RunState},
      OwnE W x c p s s' x' → OwnE_R A Ψ Q₀ Q tid hf W x.1 c p s s' x'.1)
    (hEnvR : ∀ {W : List Nat} {x x' : PhaseR × C} {c p : Nat → Nat} {s s' : RunState},
      EnvE W x c p s s' x' → EnvE_R tid W x.1 c p s s' x'.1)
    (I : List Nat → PhaseR × C → RunState → Prop) (T : C → RunState → TempPh Wr)
    (hown : ∀ {W : List Nat} {x x' : PhaseR × C} {c p : Nat → Nat} {s s' : RunState},
      I W x s → OwnE W x c p s s' x' → OwnGuards tid W s s' →
      I (s.g.callW W s'.g) x' s' ∧
      TempLabel A Ψ Q₀ Q tid hf a PhaseR Wr relOfR WrLab W x.1 c p s s' x'.1
        (T x.2 s) (T x'.2 s') (Ev s x'.1 x.2 x'.2))
    (henv : ∀ {W : List Nat} {x x' : PhaseR × C} {c p : Nat → Nat} {s s' : RunState},
      I W x s → OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s' →
      EnvE W x c p s s' x' → I (s'.g.keepW W) x' s' ∧ T x'.2 s' = T x.2 s)
    {W : List Nat} {x xₑ : PhaseR × C} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × C) OwnE EnvE Q (fun _ => False) tid hf W x s tr xₑ)
    (hI : I W x s) (log : List TempEv) :
    ∃ logR,
      TempRunOn A Ψ Q₀ Q (fun _ => False) tid hf a PhaseR (OwnE_R A Ψ Q₀ Q tid hf) (EnvE_R tid)
        relOfR Wr WrLab W (x.1, T x.2 s, log) s tr
        (xₑ.1, T xₑ.2 (RunStep.last s tr), log ++ logR) ∧
      GRunS.SeqOn A Ψ (PhaseR × C × List TempEv)
        (fun W x c p s s' x' => OwnE W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧
          x'.2.2 = x.2.2 ++ Ev s x'.1 x.2.1 x'.2.1)
        (fun W x c p s s' x' => EnvE W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧ x'.2.2 = x.2.2)
        Q (fun _ => False) tid hf W (x.1, x.2, log) s tr (xₑ.1, xₑ.2, log ++ logR) ∧
      I (GRunS.endW W s tr) xₑ (RunStep.last s tr) := by
  induction h generalizing log with
  | done W x s =>
    refine ⟨[], ?_, ?_, hI⟩ <;> rw [List.append_nil] <;> exact .done _ _ _
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨hI', hl⟩ := hown hI step ⟨seqCheck, seqWriter, seqSlot⟩
    obtain ⟨logR, ht, hp, hIe⟩ := ih hI' (log ++ Ev s x₁.1 x.2 x₁.2)
    refine ⟨Ev s x₁.1 x.2 x₁.2 ++ logR, ?_, ?_, hIe⟩
    · rw [← List.append_assoc]
      exact .own ⟨hOwnR step, _, hl, rfl⟩ seqCheck seqWriter seqSlot ht
    · rw [← List.append_assoc]
      exact .own ⟨step, rfl⟩ seqCheck seqWriter seqSlot hp
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    obtain ⟨hI', hT⟩ := henv hI step frame
    obtain ⟨logR, ht, hp, hIe⟩ := ih hI' log
    have hR := hEnvR frame
    refine ⟨logR, .env (φ₁ := (x₁.1, T x₁.2 s₁, log)) step
      ⟨hR, hT, rfl, by show relOfR x₁.1 = relOfR x.1; rw [hR.1], fun _ => hR.2⟩ ht,
      .env (φ₁ := (x₁.1, x₁.2, log)) step ⟨frame, rfl⟩ hp, hIe⟩

end LeanObjectModel
