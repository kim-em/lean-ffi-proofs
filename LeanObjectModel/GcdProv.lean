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

From a state also laid out and with well-formed tokens, every cut is of
the discipline, laid out and token-sound (`GcdTraceOn.embed`,
`GcdCuts`): the gcd call has no fill, so no destination is exempt, and
its fresh objects are encoded (`GcdStep.fresh_laid`).

Every tracked holder reference is charged to an unspent logged retain at
every cut (`GcdTraceOn.holders_charged`, `GcdCharged`, `GcdChargedCuts`):
the labelled run's stock equation at the accounting `gcdT`, with the
holders' slots counted with multiplicity, so that an aliased state pair
`(t, t)` charges two (`GcdCharged.alias`).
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

/-! ## The cuts well formed -/

/-- **The gcd call's well-formedness at a cut** (not trusted): the
discipline, the layout and well-formed tokens. The gcd call has no fill,
so no destination is exempt from the layout. -/
def GcdCutWF (A : AddrProfile) (Q : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (s : RunState) :
    Prop :=
  DisciplineS Q (fun _ => False) hf W s ∧ s.Laid A hf ∧ s.g.TokensOK

/-- **Another thread's step keeps the gcd call's cut well formed**: the
discipline (`DisciplineS.otherStepT`), the layout and the tokens
(`OtherStepT.laidE`, nothing exempt). -/
theorem GcdCutWF.env {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q (fun _ => False) tid (· ∈ W) hf c p s s')
    (hw : GcdCutWF A Q hf W s) : GcdCutWF A Q hf (s'.g.keepW W) s' := by
  obtain ⟨hd, hL, ht⟩ := hw
  obtain ⟨-, hV', ht'⟩ := h.laidE hd (E := []) nofun (RunState.LaidE.nil_iff.2 hL) ht
  exact ⟨hd.otherStepT h, RunState.LaidE.nil_iff.1 hV', ht'⟩

section GcdLaidOwn

variable {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs} {t : Nat}
  {W : List Nat} {c p : Nat → Nat} {s s' : RunState}

/-- **The gcd call's fresh objects are encoded** (`DecStep.fresh_laid`'s
counterpart, with nothing exempt). `OwnE_R.fresh` leaves one alternative,
an adoption of an empty object array whose size word is ahead. Its step
takes a raw block, so it is an action adopting or a private allocation.
The gcd call's adoptions are of its pairs (constructors) and of the `lt`
result's slot 0 (a scalar array), never of an object array, and a
private allocation encodes its objects (`DecPrivForm`'s `ObjAt` clause). -/
theorem GcdStep.fresh_laid {φ φ' : PhaseR} {cur cur' : GcdCursor} {X : Nat → Prop}
    (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (hown : OwnE_R A Ψ Q Q tid hf W φ c p s s' φ')
    (hstep : GcdStep A Q tid hf g W φ c p s s' φ' cur cur') (hV : s.g.V.LaidOff A X s.g.rd) :
    ∀ b o, s.g.V.heap b = none → s'.g.V.heap b = some o → ObjAt A s'.g.rd b o := by
  intro b o h0 h1
  rcases OwnE_R.fresh hown hI.disc hV b o h0 h1 with hob |
      ⟨hA, hφ, hφ', -, cap, rd₀, ho2, -⟩
  · exact hob
  have hraw := hA.raw_ne_of_new h0 h1
  have hpb : p b = 1 := by rw [(hA.adopt_new h0 h1).2.2.1 b]; exact single_self b
  have hheap := (hA.adopt_new h0 h1).2.2.2.1
  -- the adopted object of an action adopting at `q` is `b`'s
  have hq : ∀ {q : Nat} {o' : Obj}, DecAdopts A c p s s' q o' → q = b ∧ o = o' := by
    intro q o' hAd
    have hpq := hAd.facts.2.1 b
    rw [hpb] at hpq
    have e : b = q := Classical.byContradiction fun hne => by rw [single_ne hne] at hpq; omega
    subst e
    rw [hAd.2.2] at h1
    exact ⟨rfl, (Option.some.inj h1).symm⟩
  -- a retirement empties a held address, which the adoption leaves alone
  have hret : ∀ {q : Nat} {o' : Obj}, s.g.V.heap q = some o' → s'.g.V.heap q = none → False := by
    intro q o' hoq hq'
    have hne : q ≠ b := by rintro rfl; rw [h0] at hoq; cases hoq
    rw [hheap q hne, hoq] at hq'
    cases hq'
  rcases hstep.2 with ⟨pre, act, cur₁, -, -, -, hop⟩ | ⟨-, -, -, hpv⟩
  · exfalso
    cases act
    case inc r k =>
      obtain ⟨b', -, hk, -⟩ := hop
      cases k
      · obtain ⟨-, -, -, -, hE, -⟩ := hk; exact hraw hE.2.2.2.2.2.1
      · obtain ⟨-, -, -, -, hE, -⟩ := hk; exact hraw hE.2.2.2.2.2.1
      · obtain ⟨-, -, -, -, hS⟩ := hk; exact hraw hS.facts.2.2.2.2.2.1
      · obtain ⟨-, -, hX, -⟩ := hk; exact hraw hX.raw_eq
      · obtain ⟨-, -, -, -, hL⟩ := hk; exact hraw hL.facts.2.2.2.2.2.2.1
    case dec r k =>
      obtain ⟨b', -, hk, -⟩ := hop
      cases k
      · obtain ⟨-, -, -, hp0, -⟩ := hk; have := hp0 b; omega
      · obtain ⟨-, -, -, hp0, -⟩ := hk; have := hp0 b; omega
      · obtain ⟨_, -, e, -⟩ := hk; exact nomatch hφ'.symm.trans e
      · obtain ⟨_, e, -⟩ := hk; exact nomatch hφ.symm.trans e
    case adoptState =>
      obtain ⟨-, -, -, -, q, ra, rb, h, -, -, -, -, hAd, -⟩ := hop
      obtain ⟨rfl, rfl⟩ := hq hAd
      cases ho2
    case adoptLtZero =>
      obtain ⟨-, -, -, -, -, z, h, -, hAd, -⟩ := hop
      obtain ⟨rfl, rfl⟩ := hq hAd
      cases ho2
    case adoptResMoved =>
      obtain ⟨-, -, -, -, q, z, x, h, -, -, -, -, hAd, -⟩ := hop
      obtain ⟨rfl, rfl⟩ := hq hAd
      cases ho2
    case readopt =>
      obtain ⟨-, -, -, -, -, q, e, y, r, h, -, -, -, -, -, hAd, -⟩ := hop
      obtain ⟨rfl, rfl⟩ := hq hAd
      cases ho2
    case retireState =>
      obtain ⟨-, -, -, -, -, -, q, f₀, f₁, o', -, hoq, -, -, hq', -⟩ := hop; exact hret hoq hq'
    case retireRes =>
      obtain ⟨-, -, -, -, -, -, q, f₀, f₁, o', -, hoq, -, -, hq', -⟩ := hop; exact hret hoq hq'
    case retireFinal =>
      obtain ⟨-, -, -, -, -, -, q, f₀, f₁, o', -, hoq, -, -, hq', -⟩ := hop; exact hret hoq hq'
    case retireZero =>
      obtain ⟨-, -, -, -, z, o', cap', d', -, hoq, -, hq', -⟩ := hop; exact hret hoq hq'
    case freeState =>
      obtain ⟨-, -, -, -, hp0, -⟩ := hop; have := hp0 b; omega
    case freeFinal =>
      obtain ⟨-, -, -, -, hp0, -⟩ := hop; have := hp0 b; omega
    case freeZero =>
      obtain ⟨-, -, -, -, hp0, -⟩ := hop; have := hp0 b; omega
    case initSlot0 =>
      obtain ⟨-, -, -, -, q, e, y, -, -, -, -, -, -, -, -, hVe, -⟩ := hop
      rw [hVe, h0] at h1; cases h1
    case linkZero =>
      obtain ⟨-, -, -, -, z, e, w, -, -, -, -, -, -, -, -, hVe, -⟩ := hop
      rw [hVe, h0] at h1; cases h1
    all_goals exact hop.elim
  · rcases hpv.2.1 with (⟨-, -, -, hobj'⟩ | ⟨y, oy, oy', hU, -⟩ | ⟨hX, -⟩) | ⟨hX, -⟩
    · exact hobj' b o h0 h1
    · exact absurd hU.raw hraw
    · exact absurd hX.2.2.2.2.2.1 hraw
    · exact absurd hX.2.2.2.2.2.1 hraw

/-- **The call's own edge keeps the gcd call's cut well formed**: the
discipline after the edge (from `GcdInvCore.own`), the tokens
(`OwnE_R.tokens`), the layout (`OwnE_R.laidY` with nothing exempt, its
fresh objects encoded by `GcdStep.fresh_laid`; a writer's finish is not
the gcd call's, its index empty, `GcdInvCore.W_nil`). -/
theorem GcdCutWF.own_core {x x' : PhaseR × GcdCursor} (hI : GcdInvCore Q hf tid g t W x s)
    (hw : GcdCutWF A Q hf W s) (h : GcdOwnE A Ψ Q Q tid hf g W x c p s s' x')
    (hd' : DisciplineS Q (fun _ => False) hf (s.g.callW W s'.g) s') :
    GcdCutWF A Q hf (s.g.callW W s'.g) s' := by
  obtain ⟨φ, cur⟩ := x
  obtain ⟨φ', cur'⟩ := x'
  obtain ⟨hown, hstep⟩ := h
  obtain ⟨hd, hL, ht⟩ := hw
  have hV := (RunState.LaidE.nil_iff (A := A) (hf := hf)).2 hL
  refine ⟨hd', RunState.LaidE.nil_iff.1 ⟨?_, nofun⟩, OwnE_R.tokens hown hd hV.1 ht⟩
  exact OwnE_R.laidY hown hd (fun _ h => h) (fun _ h h' => absurd h h') hV.1
    (Y' := fun b => b ∈ ([] : List Nat)) nofun
    (fun b o h0 h1 => .inl (GcdStep.fresh_laid hI hown hstep hV.1 b o h0 h1))
    (fun w hw hrec _ _ _ _ _ _ => absurd (OwnE_R.finish_facts hd hown hw hrec).2.2.2.2.2
      (by rw [hI.W_nil]; exact List.not_mem_nil))

end GcdLaidOwn

/-- **The gcd call's spine at well-formed cuts** (not trusted;
`DecCuts`' shape): the spine (`GcdOwnE`, `GcdEnvE`), the cut well formed
(`GcdCutWF`, at the spine's writer index) before and after every edge. -/
def GcdCuts (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (g : GcdArgs) (s₀ : RunState) (tr : List RunStep) (word : List GcdAct) (ro : Option Nat) :
    Prop :=
  GRunS.SeqOn A Ψ (PhaseR × GcdCursor)
    (fun W x c p s s' x' => GcdCutWF A Q hf W s ∧ GcdOwnE A Ψ Q Q tid hf g W x c p s s' x' ∧
      GcdCutWF A Q hf (s.g.callW W s'.g) s')
    (fun W x c p s s' x' => GcdCutWF A Q hf W s ∧ GcdEnvE tid W x c p s s' x' ∧
      GcdCutWF A Q hf (s'.g.keepW W) s')
    Q (fun _ => False) tid hf [] (.idle, GcdCursor.start word) s₀ tr (.idle, GcdCursor.final ro)

/-- The spine from a cut where the invariant's core holds and the cut is
well formed is at well-formed cuts throughout (`DecCuts.of_inv`'s
counterpart): `GcdCutWF.own_core`, `GcdCutWF.env`, the core carried by
`GcdInvCore.own`, `GcdInvCore.env`. -/
theorem GcdCuts.of_inv {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {g : GcdArgs} {t : Nat} {s₀ : RunState} (hE : GcdEntry tid g s₀) (ht : g.target = some t)
    (hQ : Q t) {W : List Nat} {x xₑ : PhaseR × GcdCursor} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q Q tid hf g) (GcdEnvE tid) Q
      (fun _ => False) tid hf W x s tr xₑ)
    (hI : GcdInvCore Q hf tid g t W x s) (hc : GcdCutWF A Q hf W s) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor)
      (fun W x c p s s' x' => GcdCutWF A Q hf W s ∧ GcdOwnE A Ψ Q Q tid hf g W x c p s s' x' ∧
        GcdCutWF A Q hf (s.g.callW W s'.g) s')
      (fun W x c p s s' x' => GcdCutWF A Q hf W s ∧ GcdEnvE tid W x c p s s' x' ∧
        GcdCutWF A Q hf (s'.g.keepW W) s')
      Q (fun _ => False) tid hf W x s tr xₑ := by
  induction h with
  | done W x s => exact .done _ _ _
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    have hI' := (GcdInvCore.own hE ht hQ hI step).1
    have hc' := GcdCutWF.own_core hI hc step hI'.disc
    exact .own ⟨hc, step, hc'⟩ seqCheck seqWriter seqSlot (ih hI' hc')
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    have hI' := (GcdInvCore.env hI step frame).1
    have hc' := GcdCutWF.env step hc
    exact .env step ⟨hc, frame, hc'⟩ (ih hI' hc')

/-! ## The embedding -/

/-- **The gcd call embeds at well-formed cuts**: under the discipline,
the layout and well-formed tokens at the start, the embedding under the
discipline alone (`GcdTraceOn.embed_disc`) and the spine at well-formed
cuts (`GcdCuts.of_inv`). -/
theorem GcdTraceOn.embed {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {g : GcdArgs} {r t : Nat} {s₀ : RunState} {tr : List RunStep} {fin : List GcdFin}
    {word : List GcdAct}
    (hg : GcdTraceOn A Ψ Q Q tid hf g r s₀ tr fin word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (hL : s₀.Laid A hf) (hT : s₀.g.TokensOK)
    (ht : g.target = some t) (hQ : Q t) (hmine : s₀.mine t = 0) :
    ∃ ro log, GcdEmbedded A Ψ Q tid hf g t s₀ tr word ro log ∧ GcdReturn g s₀ tr ro r ∧
      GcdCuts A Ψ Q tid hf g s₀ tr word ro := by
  obtain ⟨ro, log, he, hr⟩ := GcdTraceOn.embed_disc hg hd ht hQ hmine
  obtain ⟨hE, hx, ro', hs, hr'⟩ := hg
  obtain ⟨hI₀, -⟩ := GcdInvCore.start (Q := Q) (hf := hf) hE hx hd ht hmine
  have e : ro' = ro := by
    have h1 := hr'.2
    have h2 := hr.2
    by_cases hsm : SmallNat (Nat.gcd g.xa g.xb) <;> simp only [hsm, ↓reduceIte] at h1 h2 <;>
      rw [h1, h2]
  subst e
  exact ⟨ro', log, he, hr, GcdCuts.of_inv hE ht hQ hs hI₀ ⟨hd, hL, hT⟩⟩

/-! ## The holders charged -/

/-- **The provenance at one cut** (not trusted): no writer of the call's;
the direct temporaries and every reference to `t` in a tracked holder
(`edgesFrom`: each slot, with multiplicity) are the log's excess, the
retains logged less the drops logged; no prefix of the log spends more
than it took; the holders distinct, none of them `t`; the spare result
reference the call's, outside the temporaries and the holders. -/
def GcdCharged (g : GcdArgs) (t : Nat) (W : List Nat) (x : PhaseR × GcdCursor × List TempEv)
    (s : RunState) : Prop :=
  W = [] ∧
  ((gcdT g t x.2.1 s).n + edgesFrom s.g.V.heap (gcdHolders t x.2.1) t : Int) =
      tempExcess (x.2.2.map TempEv.kind) ∧
  PrefixNonneg (x.2.2.map TempEv.kind) ∧
  (gcdHolders t x.2.1).Nodup ∧ t ∉ gcdHolders t x.2.1 ∧
  s.mine t = (gcdT g t x.2.1 s).n + (if gcdSpare t x.2.1 then 1 else 0)

/-- The charged spine's own edge (not trusted): the provenance before,
the log-carrying own edge, its label at the accounting `gcdT` with the
matched action's events (the embedding's), the provenance after. -/
def GcdChargedOwnE (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (g : GcdArgs) (t : Nat) (W : List Nat) (x : PhaseR × GcdCursor × List TempEv)
    (c p : Nat → Nat) (s s' : RunState) (x' : PhaseR × GcdCursor × List TempEv) : Prop :=
  GcdCharged g t W x s ∧ GcdProvOwnE A Ψ Q Q tid hf g t W x c p s s' x' ∧
    TempLabel A Ψ Q Q tid hf t PhaseR Unit relOfR (ScalarFillLab A) W x.1 c p s s' x'.1
      (gcdT g t x.2.1 s) (gcdT g t x'.2.1 s') (GcdStepEv g t s x'.1 x.2.1 x'.2.1) ∧
    GcdCharged g t (s.g.callW W s'.g) x' s'

/-- The charged spine's other threads' edge (not trusted): the provenance
before, the log-carrying edge, the accounting kept, the provenance
after. -/
def GcdChargedEnvE (tid : Nat) (g : GcdArgs) (t : Nat) (W : List Nat)
    (x : PhaseR × GcdCursor × List TempEv) (c p : Nat → Nat) (s s' : RunState)
    (x' : PhaseR × GcdCursor × List TempEv) : Prop :=
  GcdCharged g t W x s ∧ GcdProvEnvE tid W x c p s s' x' ∧ gcdT g t x'.2.1 s' = gcdT g t x.2.1 s ∧
    GcdCharged g t (s'.g.keepW W) x' s'

/-- **The log-carrying spine with the provenance at both ends of every
edge** (not trusted): each own edge's accounting moved by the
embedding's label, each other threads' edge's kept. -/
def GcdChargedCuts (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (g : GcdArgs) (t : Nat) (s₀ : RunState) (tr : List RunStep)
    (word : List GcdAct) (ro : Option Nat) (log : List TempEv) : Prop :=
  GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdChargedOwnE A Ψ Q tid hf g t)
    (GcdChargedEnvE tid g t) Q (fun _ => False) tid hf [] (.idle, GcdCursor.start word, []) s₀ tr
    (.idle, GcdCursor.final ro, log)

/-- **A state pair holding `t` charges an unspent logged retain for each
of its slots naming `t`** (non-vacuity of the provenance): a live state
pair with `t` among its fields is a holder, its slots counted by
`edgesFrom`. -/
theorem GcdCharged.holder_pos {g : GcdArgs} {t q f₀ f₁ : Nat} {W : List Nat}
    {x : PhaseR × GcdCursor × List TempEv} {s : RunState} {h : ObjHdr}
    (hc : GcdCharged g t W x s) (hts : ¬ IsScalar t) (hst : x.2.1.st = some (.live q f₀ f₁))
    (hft : f₀ = t ∨ f₁ = t) (hq : s.g.V.heap q = some (h, .ctor [f₀, f₁] [])) :
    ((if f₀ = t then 1 else 0) + (if f₁ = t then 1 else 0) : Int) ≤
      tempExcess (x.2.2.map TempEv.kind) := by
  obtain ⟨-, hst', -⟩ := hc
  obtain ⟨L, hH⟩ : ∃ L, gcdHolders t x.2.1 = q :: L := by
    unfold gcdHolders
    rw [hst]; dsimp only; rw [ite_eq_left hft]
    exact ⟨_, rfl⟩
  have hq' : ((s.g.V.heap q).map fun o => o.2.refs.count t).getD 0 =
      (if f₀ = t then 1 else 0) + (if f₁ = t then 1 else 0) := by
    rw [hq]; exact gcd_refs_pair h f₀ f₁ hts
  rw [hH, edgesFrom_cons, hq'] at hst'
  by_cases h0 : f₀ = t <;> by_cases h1 : f₁ = t <;> simp only [h0, h1, ↓reduceIte] at hst' ⊢ <;>
    omega

/-- **Aliasing at the adoption cut**: a state pair `(t, t)` charges two
unspent logged retains, one for each slot. -/
theorem GcdCharged.alias {g : GcdArgs} {t q : Nat} {W : List Nat}
    {x : PhaseR × GcdCursor × List TempEv} {s : RunState} {h : ObjHdr}
    (hc : GcdCharged g t W x s) (hts : ¬ IsScalar t) (hst : x.2.1.st = some (.live q t t))
    (hq : s.g.V.heap q = some (h, .ctor [t, t] [])) : 2 ≤ tempExcess (x.2.2.map TempEv.kind) := by
  simpa using hc.holder_pos hts hst (.inl rfl) hq

section Charged

variable {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {g : GcdArgs} {t : Nat}

/-- **The provenance from the invariant's core and the labelled run's
invariant** at the accounting `gcdT`: the stock (`Good.stock`, the scalar
fill's inventory empty), the prefixes (`Good.prefixNonneg`), the holders
(`Good.stateOK`), the spare reference (`GcdInvCore.spare_mine`). -/
theorem GcdCharged.of_good {W : List Nat} {φ : PhaseR} {cur : GcdCursor} {log : List TempEv}
    {s : RunState} (hI : GcdInvCore Q hf tid g t W (φ, cur) s)
    (hG : TempRunOn.Good Q (fun _ => False) hf t scalarInv W s (gcdT g t cur s) log) :
    GcdCharged g t W (φ, cur, log) s := by
  obtain ⟨-, ⟨-, hn, hnd, hS⟩, -, hstk, hpre, -, -⟩ := hG
  refine ⟨hI.W_nil, ?_, hpre, hnd, fun hm => (hS t hm).2.1 rfl, ?_⟩
  · have e : (gcdT g t cur s).S = gcdHolders t cur := rfl
    simp only [WrInv.stock, scalarInv_mass, Nat.add_zero, e] at hstk
    show ((gcdT g t cur s).n + edgesFrom s.g.V.heap (gcdHolders t cur) t : Int) =
      tempExcess (log.map TempEv.kind)
    omega
  · show s.mine t = (gcdT g t cur s).n + _
    by_cases hsp : gcdSpare t cur
    · have := hI.spare_mine hsp
      simp only [gcdT, hsp, ↓reduceIte]; omega
    · simp only [gcdT, hsp, ↓reduceIte]; omega

/-- **The charged spine from the invariant** (a proof device): from a
cut where the invariant's core and the labelled run's invariant hold at
the accounting `gcdT`, the gcd call's spine is a charged one with the
log carried along, and the core holds at its end. Each own edge's label
is `GcdInvCore.own`'s, the labelled run's invariant carried across the
edge as a one-step labelled run (`TempRunOn.prefix`); each other threads'
edge keeps the accounting (`GcdInvCore.env`). -/
theorem GcdChargedCuts.of_inv {s₀ : RunState} (hE : GcdEntry tid g s₀) (ht : g.target = some t)
    (hQ : Q t) {W : List Nat} {x xₑ : PhaseR × GcdCursor} {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q Q tid hf g) (GcdEnvE tid) Q
      (fun _ => False) tid hf W x s tr xₑ) (log : List TempEv)
    (hI : GcdInvCore Q hf tid g t W x s)
    (hG : TempRunOn.Good Q (fun _ => False) hf t scalarInv W s (gcdT g t x.2 s) log) :
    ∃ logR, GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdChargedOwnE A Ψ Q tid hf g t)
      (GcdChargedEnvE tid g t) Q (fun _ => False) tid hf W (x.1, x.2, log) s tr
      (xₑ.1, xₑ.2, log ++ logR) ∧
      GcdInvCore Q hf tid g t (GRunS.endW W s tr) xₑ (RunStep.last s tr) := by
  induction h generalizing log with
  | done W x s => exact ⟨[], by rw [List.append_nil]; exact .done _ _ _, hI⟩
  | @own W x x₁ xₑ c p s s₁ tr step seqCheck seqWriter seqSlot _ ih =>
    obtain ⟨hI', hl⟩ := GcdInvCore.own hE ht hQ hI step
    have h1 : TempRunOn A Ψ Q Q (fun _ => False) tid hf t PhaseR (OwnE_R A Ψ Q Q tid hf)
        (EnvE_R tid) relOfR Unit (ScalarFillLab A) W (x.1, gcdT g t x.2 s, log) s
        [⟨true, c, p, s₁⟩] (x₁.1, gcdT g t x₁.2 s₁, log ++ GcdStepEv g t s x₁.1 x.2 x₁.2) :=
      .own ⟨step.1, _, hl, rfl⟩ seqCheck seqWriter seqSlot (.done _ _ _)
    have hG' := h1.prefix (scalarFill_ok (A := A)) (fun _ h => h) (fun _ h hn => absurd h hn) hQ hG
    obtain ⟨logR, hc, hIe⟩ := ih _ hI' hG'
    refine ⟨GcdStepEv g t s x₁.1 x.2 x₁.2 ++ logR, ?_, hIe⟩
    rw [← List.append_assoc]
    exact .own ⟨GcdCharged.of_good hI hG, ⟨step, rfl⟩, hl, GcdCharged.of_good hI' hG'⟩
      seqCheck seqWriter seqSlot hc
  | @env W x x₁ xₑ c p s s₁ tr step frame _ ih =>
    obtain ⟨hI', hT⟩ := GcdInvCore.env hI step frame
    have hR := frame.1
    have h1 : TempRunOn A Ψ Q Q (fun _ => False) tid hf t PhaseR (OwnE_R A Ψ Q Q tid hf)
        (EnvE_R tid) relOfR Unit (ScalarFillLab A) W (x.1, gcdT g t x.2 s, log) s
        [⟨false, c, p, s₁⟩] (x₁.1, gcdT g t x₁.2 s₁, log) :=
      .env (φ₁ := (x₁.1, gcdT g t x₁.2 s₁, log)) step
        ⟨hR, hT, rfl, by show relOfR x₁.1 = relOfR x.1; rw [hR.1], fun _ => hR.2⟩ (.done _ _ _)
    have hG' := h1.prefix (scalarFill_ok (A := A)) (fun _ h => h) (fun _ h hn => absurd h hn) hQ hG
    obtain ⟨logR, hc, hIe⟩ := ih _ hI' hG'
    exact ⟨logR, .env (φ₁ := (x₁.1, x₁.2, log)) step
      ⟨GcdCharged.of_good hI hG, ⟨frame, rfl⟩, hT, GcdCharged.of_good hI' hG'⟩ hc, hIe⟩

/-- **The charged spine projects to the labelled temporary run** whose
cuts are the charged ones' accounting (`gcdT`) and log: each own edge's
label and log, each other threads' edge's kept accounting. -/
theorem GcdChargedCuts.tempRunOn {W : List Nat} {x xₑ : PhaseR × GcdCursor × List TempEv}
    {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdChargedOwnE A Ψ Q tid hf g t)
      (GcdChargedEnvE tid g t) Q (fun _ => False) tid hf W x s tr xₑ) :
    TempRunOn A Ψ Q Q (fun _ => False) tid hf t PhaseR (OwnE_R A Ψ Q Q tid hf) (EnvE_R tid) relOfR
      Unit (ScalarFillLab A) W (x.1, gcdT g t x.2.1 s, x.2.2) s tr
      (xₑ.1, gcdT g t xₑ.2.1 (RunStep.last s tr), xₑ.2.2) := by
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

/-- **Every tracked holder reference is charged to an unspent retain, at
every cut**: the gcd call's embedding (`GcdEmbedded`), its labelled run
the charged spine's projection (`GcdChargedCuts.tempRunOn`), so that the
run and the charged cuts are one spine; the result at the same
reservation; the provenance at the start; and the charged spine, the
provenance at both ends of every edge. The invariant carried is the
cursor's core with the labelled run's (`GcdChargedCuts.of_inv`). -/
theorem GcdTraceOn.holders_charged {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat}
    {hf : Nat → Nat} {g : GcdArgs} {r t : Nat} {s₀ : RunState} {tr : List RunStep}
    {fin : List GcdFin} {word : List GcdAct}
    (hg : GcdTraceOn A Ψ Q Q tid hf g r s₀ tr fin word)
    (hd : DisciplineS Q (fun _ => False) hf [] s₀) (ht : g.target = some t) (hQ : Q t)
    (hmine : s₀.mine t = 0) :
    ∃ ro log, GcdEmbedded A Ψ Q tid hf g t s₀ tr word ro log ∧ GcdReturn g s₀ tr ro r ∧
      GcdCharged g t [] (.idle, GcdCursor.start word, []) s₀ ∧
      GcdChargedCuts A Ψ Q tid hf g t s₀ tr word ro log := by
  obtain ⟨hE, hx, ro, hs, hr⟩ := hg
  obtain ⟨hI₀, hT₀⟩ := GcdInvCore.start (Q := Q) (hf := hf) hE hx hd ht hmine
  have hG₀ : TempRunOn.Good Q (fun _ => False) hf t scalarInv [] s₀
      (gcdT g t (GcdCursor.start word) s₀) [] := by
    rw [hT₀]
    exact TempRunOn.Good.start hd ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := tid)
      (Φ := PhaseR) (relOf := relOfR)).init hd)
  obtain ⟨log, hc, hIe⟩ := GcdChargedCuts.of_inv hE ht hQ hs [] hI₀ hG₀
  simp only [List.nil_append] at hc
  obtain ⟨hW, hTe, hm, hcl, hk⟩ := GcdInvCore.finish hIe
  have htr := GcdChargedCuts.tempRunOn hc
  simp only [hT₀, hTe] at htr
  have hp : GcdProv A Ψ Q Q tid hf g t s₀ tr word ro log :=
    GRunS.SeqOn.imp (fun _ _ _ _ _ _ _ h => h.2.1) (fun _ _ _ _ _ _ _ h => h.2.1) hc
  refine ⟨ro, log, ⟨htr, hp, ?_, hW, hm, hcl, hk⟩, hr, GcdCharged.of_good hI₀ hG₀, hc⟩
  have hG := htr.prefix (scalarFill_ok (A := A)) (fun _ h => h) (fun _ h hn => absurd h hn) hQ
    (TempRunOn.Good.start hd ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := tid) (Φ := PhaseR)
      (relOf := relOfR)).init hd))
  have := hG.stock
  simp only [WrInv.stock, scalarInv_mass, edgesFrom_nil] at this
  rw [← this]; rfl

end LeanObjectModel
