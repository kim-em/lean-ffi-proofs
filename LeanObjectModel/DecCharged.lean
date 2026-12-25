/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DecEmbed

/-!
# The decimal split path's holders charged (DEC-PROVENANCE)

Not trusted (docs/TRUST.md, *Not trusted*): conclusion shapes and lemmas.
`GcdProv.lean`'s holders charged for the decimal split path, at the
accounting `decTemp` the embedding labels with (`DecTraceOn.embed_disc`):
every reference of the call's to `a`, direct or in the tracked holder (the
cursor's live pair, `decPairS`), is charged to an unspent logged retain at
every cut (`DecTraceOn.holders_charged`, `DecCharged`, `DecChargedCuts`).
Every direct reference is a temporary (`decTemp`'s count is `mine a`), so
there is no spare clause. The call's fills put writers on the index, so
the holders are stated off it rather than the index empty; the fills are
scalar fills (`ScalarFillLab`: no outstanding slot, destination neither
`a` nor a holder) and carry no reference to `a`. Stated at `Q₀ = Q`:
the labelled run the provenance constrains exists only for a tracked
argument that is not lent (`TempRunOn.prefix`'s `Q₀ a`).
`DecChargedCuts.of_inv` returns the labelled run's invariant at the
segment's end beside the cursor's, which `GcdChargedCuts.of_inv` does not.
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-- **The provenance at one cut** (not trusted): the call's references to
`a`, direct and in the tracked holder (`edgesFrom`: each slot, with
multiplicity), are the log's excess, the retains logged less the drops
logged; no prefix of the log spends more than it took; the holders
distinct holders, none of them `a`, none on the writer index. -/
def DecCharged (a : Nat) (W : List Nat) (x : PhaseR × DecCursor × List TempEv) (s : RunState) :
    Prop :=
  ((s.mine a : Int) + edgesFrom s.g.V.heap (decPairS x.2.1) a) =
      tempExcess (x.2.2.map TempEv.kind) ∧
  PrefixNonneg (x.2.2.map TempEv.kind) ∧
  (decPairS x.2.1).Nodup ∧ ∀ q ∈ decPairS x.2.1, Holder s q ∧ q ≠ a ∧ q ∉ W

/-- The charged spine's own edge (not trusted): the provenance before,
the log-carrying own edge, its label at the accounting `decTemp` with the
matched action's events (the embedding's), the provenance after. -/
def DecChargedOwnE (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a : Nat) (W : List Nat) (x : PhaseR × DecCursor × List TempEv)
    (c p : Nat → Nat) (s s' : RunState) (x' : PhaseR × DecCursor × List TempEv) : Prop :=
  DecCharged a W x s ∧
    (DecOwnE A Ψ Q Q tid a hf W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧
      x'.2.2 = x.2.2 ++ DecStepEv a s x'.1 x.2.1 x'.2.1) ∧
    TempLabel A Ψ Q Q tid hf a PhaseR Unit relOfR (ScalarFillLab A) W x.1 c p s s' x'.1
      (decTemp a x.2.1 s) (decTemp a x'.2.1 s') (DecStepEv a s x'.1 x.2.1 x'.2.1) ∧
    DecCharged a (s.g.callW W s'.g) x' s'

/-- The charged spine's other threads' edge (not trusted): the provenance
before, the log-carrying edge, the accounting kept, the provenance after. -/
def DecChargedEnvE (tid a : Nat) (W : List Nat) (x : PhaseR × DecCursor × List TempEv)
    (c p : Nat → Nat) (s s' : RunState) (x' : PhaseR × DecCursor × List TempEv) : Prop :=
  DecCharged a W x s ∧
    (DecEnvE tid W (x.1, x.2.1) c p s s' (x'.1, x'.2.1) ∧ x'.2.2 = x.2.2) ∧
    decTemp a x'.2.1 s' = decTemp a x.2.1 s ∧ DecCharged a (s'.g.keepW W) x' s'

/-- **The log-carrying spine with the provenance at both ends of every
edge** (not trusted). -/
def DecChargedCuts (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a : Nat) (s₀ : RunState) (tr : List RunStep) (word : List DecAct)
    (log : List TempEv) : Prop :=
  GRunS.SeqOn A Ψ (PhaseR × DecCursor × List TempEv) (DecChargedOwnE A Ψ Q tid hf a)
    (DecChargedEnvE tid a) Q (fun _ => False) tid hf [] (.idle, DecCursor.start word, []) s₀ tr
    (.idle, DecCursor.start [], log)

/-- **A live pair holding `a` beside a mate that is not `a` charges one
unspent logged retain beyond the call's direct references** (non-vacuity
of the provenance): its one slot naming `a` is in the stock. -/
theorem DecCharged.holder_pos {a q m : Nat} {W : List Nat} {site : DecPairSite}
    {x : PhaseR × DecCursor × List TempEv} {s : RunState} {h : ObjHdr} {sc : List UInt8}
    (hc : DecCharged a W x s) (ha : ¬ IsScalar a) (hp : x.2.1.pair = some (.live site q m))
    (hm : m ≠ a) (hq : s.g.V.heap q = some (h, .ctor (DecPairSite.fields a m site) sc)) :
    tempExcess (x.2.2.map TempEv.kind) = (s.mine a : Int) + 1 := by
  obtain ⟨hst, -⟩ := hc
  have hone : (ObjBody.ctor (DecPairSite.fields a m site) sc).refs.count a = 1 := by
    rw [ctor_refs_count ha]
    cases site <;> simp [DecPairSite.fields, hm]
  rw [decPairS_of_live hp, edgesFrom_cons, hq] at hst
  simp only [Option.map_some, Option.getD_some, hone, edgesFrom_nil] at hst
  omega

section Charged

variable {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}

/-- **The provenance from the labelled run's invariant** at the accounting
`decTemp`: the stock (`Good.stock`, the scalar fill's inventory empty),
the prefixes (`Good.prefixNonneg`), the holders (`Good.stateOK`). -/
theorem DecCharged.of_good {W : List Nat} {φ : PhaseR} {cur : DecCursor} {log : List TempEv}
    {s : RunState}
    (hG : TempRunOn.Good Q (fun _ => False) hf a scalarInv W s (decTemp a cur s) log) :
    DecCharged a W (φ, cur, log) s := by
  obtain ⟨-, ⟨-, -, hnd, hS⟩, -, hstk, hpre, -, -⟩ := hG
  refine ⟨?_, hpre, hnd, hS⟩
  have e1 : (decTemp a cur s).n = s.mine a := rfl
  have e2 : (decTemp a cur s).S = decPairS cur := rfl
  simp only [WrInv.stock, scalarInv_mass, Nat.add_zero, e1, e2] at hstk
  show ((s.mine a : Int) + edgesFrom s.g.V.heap (decPairS cur) a) = tempExcess (log.map TempEv.kind)
  omega

/-- **The charged spine from the invariant** (a proof device): from a cut
where the cursor invariant and the labelled run's invariant hold at the
accounting `decTemp`, the split path's spine is a charged one with the
log carried along, and both invariants hold at its end. Each own edge's
label is `DecInv.own`'s, the labelled run's invariant carried across the
edge as a one-step labelled run (`TempRunOn.prefix`); each other
threads' edge keeps the accounting (`DecInv.env`). -/
theorem DecChargedCuts.of_inv (hQ : Q a) {W : List Nat} {x xₑ : PhaseR × DecCursor}
    {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ Q Q tid a hf) (DecEnvE tid) Q
      (fun _ => False) tid hf W x s tr xₑ) (log : List TempEv)
    (hI : DecInv Q hf tid a W x s)
    (hG : TempRunOn.Good Q (fun _ => False) hf a scalarInv W s (decTemp a x.2 s) log) :
    ∃ logR, GRunS.SeqOn A Ψ (PhaseR × DecCursor × List TempEv) (DecChargedOwnE A Ψ Q tid hf a)
      (DecChargedEnvE tid a) Q (fun _ => False) tid hf W (x.1, x.2, log) s tr
      (xₑ.1, xₑ.2, log ++ logR) ∧
      DecInv Q hf tid a (GRunS.endW W s tr) xₑ (RunStep.last s tr) ∧
      TempRunOn.Good Q (fun _ => False) hf a scalarInv (GRunS.endW W s tr) (RunStep.last s tr)
        (decTemp a xₑ.2 (RunStep.last s tr)) (log ++ logR) := by
  induction h generalizing log with
  | done W x s => exact ⟨[], by rw [List.append_nil]; exact .done _ _ _, hI, by rw [List.append_nil]; exact hG⟩
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨hI', hl⟩ := hI.own step
    have h1 : TempRunOn A Ψ Q Q (fun _ => False) tid hf a PhaseR (OwnE_R A Ψ Q Q tid hf)
        (EnvE_R tid) relOfR Unit (ScalarFillLab A) W (x.1, decTemp a x.2 s, log) s
        [⟨true, c, p, s₁⟩] (x₁.1, decTemp a x₁.2 s₁, log ++ DecStepEv a s x₁.1 x.2 x₁.2) :=
      .own ⟨step.1, _, hl, rfl⟩ seqCheck seqWriter seqSlot (.done _ _ _)
    have hG' := h1.prefix (scalarFill_ok (A := A)) (fun _ h => h) (fun _ h hn => absurd h hn) hQ hG
    obtain ⟨logR, hc, hIe, hGe⟩ := ih _ hI' hG'
    refine ⟨DecStepEv a s x₁.1 x.2 x₁.2 ++ logR, ?_, hIe, by rw [← List.append_assoc]; exact hGe⟩
    rw [← List.append_assoc]
    exact .own ⟨DecCharged.of_good hG, ⟨step, rfl⟩, hl, DecCharged.of_good hG'⟩
      seqCheck seqWriter seqSlot hc
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    obtain ⟨hI', hT⟩ := hI.env step frame
    have hR := frame.1
    have h1 : TempRunOn A Ψ Q Q (fun _ => False) tid hf a PhaseR (OwnE_R A Ψ Q Q tid hf)
        (EnvE_R tid) relOfR Unit (ScalarFillLab A) W (x.1, decTemp a x.2 s, log) s
        [⟨false, c, p, s₁⟩] (x₁.1, decTemp a x₁.2 s₁, log) :=
      .env (φ₁ := (x₁.1, decTemp a x₁.2 s₁, log)) step
        ⟨hR, hT, rfl, by show relOfR x₁.1 = relOfR x.1; rw [hR.1], fun _ => hR.2⟩ (.done _ _ _)
    have hG' := h1.prefix (scalarFill_ok (A := A)) (fun _ h => h) (fun _ h hn => absurd h hn) hQ hG
    obtain ⟨logR, hc, hIe, hGe⟩ := ih _ hI' hG'
    exact ⟨logR, .env (φ₁ := (x₁.1, x₁.2, log)) step
      ⟨DecCharged.of_good hG, ⟨frame, rfl⟩, hT, DecCharged.of_good hG'⟩ hc, hIe, hGe⟩

/-- **The charged spine projects to the labelled temporary run** whose
cuts are the charged ones' accounting (`decTemp`) and log. -/
theorem DecChargedCuts.tempRunOn {W : List Nat} {x xₑ : PhaseR × DecCursor × List TempEv}
    {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × DecCursor × List TempEv) (DecChargedOwnE A Ψ Q tid hf a)
      (DecChargedEnvE tid a) Q (fun _ => False) tid hf W x s tr xₑ) :
    TempRunOn A Ψ Q Q (fun _ => False) tid hf a PhaseR (OwnE_R A Ψ Q Q tid hf) (EnvE_R tid)
      relOfR Unit (ScalarFillLab A) W (x.1, decTemp a x.2.1 s, x.2.2) s tr
      (xₑ.1, decTemp a xₑ.2.1 (RunStep.last s tr), xₑ.2.2) := by
  induction h with
  | done W x s => exact .done _ _ _
  | own step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨-, ⟨hown, hlog⟩, hl, -⟩ := step
    exact .own ⟨hown.1, _, hl, hlog⟩ seqCheck seqWriter seqSlot ih
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    obtain ⟨-, ⟨hR, hlog⟩, hT, -⟩ := frame
    exact .env step ⟨hR.1, hT, hlog, by show relOfR x₁.1 = relOfR x.1; rw [hR.1.1],
      fun _ => hR.1.2⟩ ih

end Charged

/-- **Every reference of the call's to `a`, direct or in its tracked
holder, is charged to an unspent logged retain, at every cut**: the
split path's embedding (`DecEmbedded`), its labelled run the charged
spine's projection (`DecChargedCuts.tempRunOn`), so that the run and the
charged cuts are one spine; the provenance at the start; and the charged
spine, the provenance at both ends of every edge. The premises are
`DecTraceOn.embed_disc`'s. -/
theorem DecTraceOn.holders_charged {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat}
    {hf : Nat → Nat} {a x r : Nat} {s₀ : RunState} {tr : List RunStep} {word : List DecAct}
    (hg : DecTraceOn A Ψ Q Q tid hf a x r s₀ tr word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ha : Q a) (hmine : s₀.mine a = 0) :
    ∃ log, DecEmbedded A Ψ Q tid hf a s₀ tr word log ∧
      DecCharged a [] (.idle, DecCursor.start word, []) s₀ ∧
      DecChargedCuts A Ψ Q tid hf a s₀ tr word log := by
  obtain ⟨hI₀, hT₀⟩ := DecInv.start (Q := Q) (hf := hf) hg.1 hg.2.1 hd hmine
  have hG₀ : TempRunOn.Good Q (fun _ => False) hf a scalarInv [] s₀
      (decTemp a (DecCursor.start word) s₀) [] := by
    rw [hT₀]
    exact TempRunOn.Good.start hd ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := tid)
      (Φ := PhaseR) (relOf := relOfR)).init hd)
  obtain ⟨log, hc, hIe, hGe⟩ := DecChargedCuts.of_inv ha hg.2.2.1 [] hI₀ hG₀
  simp only [List.nil_append] at hc hGe
  obtain ⟨hW, hTe, hm, hcl, hk⟩ := hIe.finish
  have htr := DecChargedCuts.tempRunOn hc
  simp only [hT₀, hTe] at htr
  have hp : DecProv A Ψ Q Q tid hf a s₀ tr word log :=
    GRunS.SeqOn.imp (fun _ _ _ _ _ _ _ h => h.2.1) (fun _ _ _ _ _ _ _ h => h.2.1) hc
  refine ⟨log, ⟨htr, hp, ?_, hW, hm, hcl, hk⟩, DecCharged.of_good hG₀, hc⟩
  have := hGe.stock
  rw [hTe] at this
  simp only [WrInv.stock, scalarInv_mass, edgesFrom_nil] at this
  rw [← this]; rfl

end LeanObjectModel
