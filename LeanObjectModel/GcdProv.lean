/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GcdEmbedArms2
public import LeanObjectModel.SeqSim

/-!
# The gcd call embedded: the labelled temporary run, the log and the sign

Not trusted (docs/TRUST.md, *Not trusted*): conclusion shapes and lemmas.
The decimal split path's embedding (`DecEmbed.lean`: `DecProv`,
`DecEmbedded`, `DecTraceOn.embed_disc`, `DecTraceOn.sign`) for the gcd
call, at its tracked heap operand `t` (`g.target = some t`): the cursor
invariant's core (`GcdInvCore`) carried along the spine by the generic
simulation (`SeqSim`), each own edge labelled at the accounting `gcdT`
with the matched action's events (`GcdStepEv`), the other threads' edges
keeping it; then `TempRunOn.boundary_sign` at the closed log. The sign
is `DecSign`'s, which is generic in the tracked object.
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## The log-carrying spine -/

/-- The log-carrying spine's own edge (not trusted): the gcd call's own
edge, the log extended by the matched action's events. -/
def GcdProvOwnE (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (g : GcdArgs) (t : Nat) (W : List Nat) (x : PhaseR × GcdCursor × List TempEv) (c p : Nat → Nat)
    (s s' : RunState) (x' : PhaseR × GcdCursor × List TempEv) : Prop :=
  GcdOwnE A Ψ Q₀ Q tid hf g W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧
    x'.2.2 = x.2.2 ++ GcdStepEv g t s x'.1 x.2.1 x'.2.1

/-- The log-carrying spine's other threads' edge (not trusted): the log
kept. -/
def GcdProvEnvE (tid : Nat) (W : List Nat) (x : PhaseR × GcdCursor × List TempEv) (c p : Nat → Nat)
    (s s' : RunState) (x' : PhaseR × GcdCursor × List TempEv) : Prop :=
  GcdEnvE tid W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧ x'.2.2 = x.2.2

/-- **The log is the matched actions' events, in order** (not trusted):
the gcd call's spine (`GcdOwnE`, `GcdEnvE`) with the log carried along,
from the word's start to its end with the reservation `ro`. -/
def GcdProv (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (g : GcdArgs) (t : Nat) (s₀ : RunState) (tr : List RunStep) (word : List GcdAct)
    (ro : Option Nat) (log : List TempEv) : Prop :=
  GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdProvOwnE A Ψ Q₀ Q tid hf g t)
    (GcdProvEnvE tid) Q (fun _ => False) tid hf [] (.idle, GcdCursor.start word, []) s₀ tr
    (.idle, GcdCursor.final ro, log)

/-- **The gcd call embedded** (not trusted; `DecEmbedded`'s shape): the
labelled temporary run, the log-carrying spine, the log's excess zero,
the index empty at the end, the call holding exactly the reserved
reference of `t` there, its releases and checks closed. -/
def GcdEmbedded (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (g : GcdArgs) (t : Nat) (s₀ : RunState) (tr : List RunStep) (word : List GcdAct)
    (ro : Option Nat) (log : List TempEv) : Prop :=
  TempRunOn A Ψ Q Q (fun _ => False) tid hf t PhaseR (OwnE_R A Ψ Q Q tid hf) (EnvE_R tid) relOfR
      Unit (ScalarFillLab A) [] (.idle, ⟨0, [], false, ()⟩, []) s₀ tr (.idle, ⟨0, [], false, ()⟩, log) ∧
    GcdProv A Ψ Q Q tid hf g t s₀ tr word ro log ∧ tempExcess (log.map TempEv.kind) = 0 ∧
    GRunS.endW [] s₀ tr = [] ∧ (RunStep.last s₀ tr).mine t = (if ro = some t then 1 else 0) ∧
    ClosedEntry tid (RunStep.last s₀ tr).g ∧ ∀ b, .staleCheck tid b ∉ (RunStep.last s₀ tr).g.pend

/-! ## The embedding, discipline alone -/

/-- **The gcd call embeds, under the discipline alone**: the labelled
temporary run, the log-carrying spine, the log's excess zero and the end
closed (`GcdEmbedded`), with the result (`GcdReturn`) at the same
reservation. The invariant is the cursor's core (`GcdInvCore`), carried
by `SeqSim`. -/
theorem GcdTraceOn.embed_disc {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {g : GcdArgs} {r t : Nat} {s₀ : RunState} {tr : List RunStep} {fin : List GcdFin}
    {word : List GcdAct}
    (hg : GcdTraceOn A Ψ Q Q tid hf g r s₀ tr fin word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ht : g.target = some t) (hQ : Q t)
    (hmine : s₀.mine t = 0) :
    ∃ ro log, GcdEmbedded A Ψ Q tid hf g t s₀ tr word ro log ∧ GcdReturn g s₀ tr ro r := by
  obtain ⟨he, hx, ro, hs, hr⟩ := hg
  obtain ⟨hI₀, hT₀⟩ := GcdInvCore.start (Q := Q) (hf := hf) he hx hd ht hmine
  obtain ⟨log, htr, hp, hIe⟩ := SeqSim (A := A) (Ψ := Ψ) (Q₀ := Q) (Q := Q) (tid := tid) (hf := hf)
    (a := t) (WrLab := ScalarFillLab A) (GcdOwnE A Ψ Q Q tid hf g) (GcdEnvE tid) (GcdStepEv g t)
    (fun h => h.1) (fun h => h.1) (GcdInvCore Q hf tid g t) (gcdT g t)
    (fun hI h _ => GcdInvCore.own he ht hQ hI h) (fun hI h hf' => GcdInvCore.env hI h hf')
    hs hI₀ []
  obtain ⟨hW, hTe, hm, hc, hk⟩ := GcdInvCore.finish hIe
  simp only [List.nil_append, hT₀, hTe] at htr hp
  refine ⟨ro, log, ⟨htr, hp, ?_, hW, hm, hc, hk⟩, hr⟩
  have hG := htr.prefix (scalarFill_ok (A := A)) (fun _ h => h) (fun _ h hn => absurd h hn) hQ
    (TempRunOn.Good.start hd ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := tid) (Φ := PhaseR)
      (relOf := relOfR)).init hd))
  have := hG.stock
  simp only [WrInv.stock, scalarInv_mass, edgesFrom_nil] at this
  rw [← this]; rfl

/-! ## The sign -/

/-- **The embedded gcd call's sign** (`DecEmbedded.sign`'s counterpart):
`TempRunOn.boundary_sign` at the closed log, the index empty at the end. -/
theorem GcdEmbedded.sign {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {g : GcdArgs} {t : Nat} {s₀ : RunState} {tr : List RunStep} {word : List GcdAct}
    {ro : Option Nat} {log : List TempEv}
    (he : GcdEmbedded A Ψ Q tid hf g t s₀ tr word ro log)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hQ : Q t) : DecSign t s₀ tr log := by
  obtain ⟨htr, -, h0, hW, -⟩ := he
  have := TempRunOn.boundary_sign (scalarFill_ok (A := A)) (fun _ h => h)
    (fun _ h hn => absurd h hn) hQ htr hd h0
  simp only [hW, callWriterEntries_nil, List.append_nil] at this
  exact this

/-- **The gcd call's sign, under the discipline alone**: its embedding
(`GcdTraceOn.embed_disc`) and `GcdEmbedded.sign`. -/
theorem GcdTraceOn.sign {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {g : GcdArgs} {r t : Nat} {s₀ : RunState} {tr : List RunStep} {fin : List GcdFin}
    {word : List GcdAct}
    (hg : GcdTraceOn A Ψ Q Q tid hf g r s₀ tr fin word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ht : g.target = some t) (hQ : Q t)
    (hmine : s₀.mine t = 0) :
    ∃ ro log, GcdEmbedded A Ψ Q tid hf g t s₀ tr word ro log ∧ GcdReturn g s₀ tr ro r ∧
      DecSign t s₀ tr log := by
  obtain ⟨ro, log, he, hr⟩ := GcdTraceOn.embed_disc hg hd ht hQ hmine
  exact ⟨ro, log, he, hr, he.sign hd hQ⟩

end LeanObjectModel
