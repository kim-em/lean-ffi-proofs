/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.PendingEdge
import LeanObjectModelTests.OP3Writers
import LeanObjectModelTests.OwnRel
import LeanObjectModelTests.SeqR

/-!
# Tests for the labelled temporary run (OPSPLIT 3, OP3-5-TEMP)

`TempRunOn` (`LeanObjectModel/TempRunOn.lean`), its invariant and sign
(`LeanObjectModel/TempRunOnSign.lean`):
- **The scalar fill through the shared proofs** (`scalar_cut`,
  `scalar_sign`): along a labelled run with the scalar fill as its writer
  family (`ScalarFillLab`, `scalarFill_ok`), at every cut, an interior
  one with the fill's destination in the index included, the call's live
  writers owe no slot (`E = []`) and the stock is the direct temporaries
  and the holders' slots; at a closed log the residue's sign with
  `E = []`.
- **The reader trap** (`midCopy_entries`, `midCopy_ledger`): in
  `PendingEdge`'s copy after its first pointer store, the call's live
  writers' outstanding slot corrections are one `edgeInc` to the box,
  and with an empty log, `R = []`, `ledgerAt (E ++ R)` at the box is
  `-1`: the sign theorem's statement is about `R`.
- **Writer edges are the writer arm's** (`only_writer`): at no open
  release, a writer edge of the call's has no label but the writer
  family's; a settlement (`settle_only_writer`), a writer start from no
  writer of the call's (`start_only_writer`, `W7S`'s start) and a
  writer's increment check (`check_only_writer`, `OP3Writers`' check)
  are writer edges, so no `own` or `atomic` edge. The pointer fill's start
  is no scalar fill label (`start_not_scalar`).
- **The sticky-drop release** (`stickyCheck`, `stickyCommit`): a
  temporary's split check at `LEAN_RC_STICKY_DROP + 1` (`OwnRel.checkR`)
  logs `.dec (LEAN_RC_STICKY_DROP + 1)`, whose test passed and which
  records no skip; its commit at `LEAN_RC_STICKY_DROP` (`OwnRel.commitR`)
  logs nothing, as every landing does (`landing_logs_nothing`).
- **The parked final** (`labelled_T5`): `SeqR`'s `T5` run (a check at
  `-2`, another thread's drop, the final at `-1`), labelled from one open
  temporary of the box: a `TempRunOn` run whose log is the single
  `.dec (-2)`, the landing's fragment empty.
-/

namespace LeanObjectModelTests.TempRunOn

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The scalar fill through the shared proofs -/

section Scalar

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
  {Φ : Type} {OwnE EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop}
  {relOf : Φ → Option (Nat × Int × Bool)}

/-- **At every cut of a scalar-fill run from a closed start**, an interior
one with the fill's destination in the index included: the invariant
holds through `TempRunOn.prefix` with `scalarFill_ok`, the call's live
writers owe no slot, and the stock is the direct temporaries and the
holders' slots to `a`, the log's excess. -/
theorem scalar_cut (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) (ha : Q₀ a)
    {φ₀ : Φ} {xₑ : Φ × TempPh Unit × List TempEv} {s₀ : RunState} {tr : List RunStep}
    (h : TempRunOn A Ψ Q₀ Q P tid hf a Φ OwnE EnvE relOf Unit (ScalarFillLab A) []
      (φ₀, ⟨0, [], false, ()⟩, []) s₀ tr xₑ)
    (hd : DisciplineS Q P hf [] s₀) :
    TempRunOn.Good Q P hf a scalarInv (GRunS.endW [] s₀ tr) (RunStep.last s₀ tr) xₑ.2.1 xₑ.2.2 ∧
      callWriterEntries (GRunS.endW [] s₀ tr) (RunStep.last s₀ tr).g = [] ∧
      ((xₑ.2.1.n + edgesFrom (RunStep.last s₀ tr).g.V.heap xₑ.2.1.S a : Nat) : Int) =
        tempExcess (xₑ.2.2.map TempEv.kind) := by
  have hOK : WrLabOK A Ψ Q₀ Q P tid hf a Φ Unit relOf (ScalarFillLab A) scalarInv () :=
    scalarFill_ok
  have hG := h.prefix hOK hQ₀ hM ha (TempRunOn.Good.start hd (hOK.init hd))
  refine ⟨hG, ?_, ?_⟩
  · have hv := scalarInv_I.mp hG.stateOK.1
    unfold callWriterEntries
    exact List.flatMap_eq_nil_iff.mpr fun w hw => by simp [EdgeWriter.entries, (hv w hw).2]
  · have := hG.stock
    rwa [WrInv.stock, scalarInv_mass, Nat.add_zero] at this

/-- **The residue's sign at a closed log of a scalar-fill run**:
`TempRunOn.boundary_sign` through `scalarFill_ok`, with `E = []`. -/
theorem scalar_sign (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) (ha : Q₀ a)
    {φ₀ : Φ} {xₑ : Φ × TempPh Unit × List TempEv} {s₀ : RunState} {tr : List RunStep}
    (h : TempRunOn A Ψ Q₀ Q P tid hf a Φ OwnE EnvE relOf Unit (ScalarFillLab A) []
      (φ₀, ⟨0, [], false, ()⟩, []) s₀ tr xₑ)
    (hd : DisciplineS Q P hf [] s₀) (h0 : tempExcess (xₑ.2.2.map TempEv.kind) = 0) :
    let s := RunStep.last s₀ tr
    let T := tempEvSkips a xₑ.2.2
    let i := T.count (.skippedInc a)
    let d := T.count (.skippedDrop a)
    let R := List.replicate (d - i) (InFlight.skippedDrop a)
    i ≤ d ∧ ∃ Lrest, s.g.L.Perm (Lrest ++ T) ∧
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (Lrest ++ R) s.g.D) := by
  intro s T i d R
  obtain ⟨-, hle, Lrest, hL, hI, -⟩ := h.boundary_sign scalarFill_ok hQ₀ hM ha hd h0
  have hE := (scalar_cut hQ₀ hM ha h hd).2.1
  simp only [hE, List.append_nil] at hL hI
  exact ⟨hle, Lrest, hL, hI⟩

end Scalar

/-! ## The reader trap: a copy in the middle -/

section MidCopy

open LeanObjectModelTests.PendingEdge (gS₁ W W₀)

/-- After the copier's first store, its record owes the slot to the box:
the call's live writers' outstanding slot corrections are one `edgeInc`. -/
theorem midCopy_entries : callWriterEntries [0x100] gS₁ = [.edgeInc 0x100 0x40] := by
  decide

/-- **With an empty log (`R = []`), `ledgerAt (E ++ R)` at the box is
`-1`**: `E`'s part is minus the outstanding slots, not the sign. -/
theorem midCopy_ledger :
    ledgerAt (callWriterEntries [0x100] gS₁ ++
      List.replicate ((tempEvSkips 0x40 []).count (.skippedDrop 0x40) -
        (tempEvSkips 0x40 []).count (.skippedInc 0x40)) (.skippedDrop 0x40)) 0x40 = -1 := by
  decide

end MidCopy

/-! ## Writer edges are the writer arm's -/

section Negatives

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
  {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr}
  {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
  {ev : List TempEv}

/-- **At no open release, a writer edge's only label is the writer
family's**: `atomic` and `own` exclude writer edges, the release arms an
idle phase. -/
theorem only_writer (hwe : WriterEdge tid W s s')
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hn : relOf φ = none) (hn' : relOf φ' = none) : WrLab a W φ c p s s' φ' t t' ev := by
  cases h with
  | atomic _ _ hnw => exact absurd hwe hnw
  | own _ _ hnw => exact absurd hwe hnw
  | writer _ _ _ _ _ _ hwl => exact hwl
  | relCheck _ _ h' => rw [hn'] at h'; cases h'
  | relLand h' => rw [hn] at h'; cases h'

/-- **A settlement of a writer of the call's is no `own` or `atomic`
edge** (`WriterSettle.writerEdge`), at any `c`, `p`, accounting and log. -/
theorem settle_only_writer {w : EdgeWriter} {b k : Nat} (step : WriterSettle A w b k s.g s'.g)
    (hw : w.dst ∈ W) (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hn : relOf φ = none) (hn' : relOf φ' = none) : WrLab a W φ c p s s' φ' t t' ev :=
  only_writer (step.writerEdge (.inl hw)) h hn hn'

section Start

open LeanObjectModelTests.OP3Writers (gE₀ gE₁ Wf)
open LeanObjectModelTests.SeqR.W7S (sS₀ sS₁ callW_start)

/-- `W7S`'s writer start, from no writer of the call's, is a writer edge:
its record newly the call's. -/
theorem start_writerEdge : WriterEdge 1 [] sS₀ sS₁ :=
  WriterEdge.of_count (w := Wf) (.inr (by
    show Wf.dst ∈ gE₀.callW [] gE₁
    rw [callW_start]; exact List.mem_singleton_self _)) (by decide)

/-- **The start is no `own` or `atomic` edge.** -/
theorem start_only_writer
    (h : TempLabel A Ψ Q₀ Q 1 hf a Φ Wr relOf WrLab [] φ c p sS₀ sS₁ φ' t t' ev)
    (hn : relOf φ = none) (hn' : relOf φ' = none) : WrLab a [] φ c p sS₀ sS₁ φ' t t' ev :=
  only_writer start_writerEdge h hn hn'

/-- **A pointer fill's start is no scalar fill label**: its value `0x300`
is no scalar. -/
theorem start_not_scalar {t t' : TempPh Unit} :
    ¬ ScalarFillLab A a [] φ c p sS₀ sS₁ φ' t t' ev := by
  rintro ⟨-, -, -, w, v, hop, hv, -, -, -, h⟩
  have hpend : sS₀.g.pend = [] := rfl
  rcases h with ⟨-, -, hp⟩ | ⟨hm, -⟩ | ⟨hm, -⟩
  · have e : [PendingOp.writer Wf] = [.writer w] := hp
    cases e
    cases hop
    exact absurd hv (by decide)
  · rw [hpend] at hm; cases hm
  · rw [hpend] at hm; cases hm

end Start

section Check

open LeanObjectModelTests.PendingEdge (s₀)
open LeanObjectModelTests.OP3Writers (sK)

/-- `OP3Writers`' increment check of thread `1`, the copier live, is a
writer edge: it opens a check while a writer of the call's is live. -/
theorem check_writerEdge : WriterEdge 1 [0x100] s₀ sK :=
  .inr ⟨by decide, 0x40, rfl⟩

/-- **The writer's increment check is no `atomic` `incCheck` edge**, though
its record has `incCheck`'s shape. -/
theorem check_only_writer
    (h : TempLabel A Ψ Q₀ Q 1 hf a Φ Wr relOf WrLab [0x100] φ c p s₀ sK φ' t t' ev)
    (hn : relOf φ = none) (hn' : relOf φ' = none) : WrLab a [0x100] φ c p s₀ sK φ' t t' ev :=
  only_writer check_writerEdge h hn hn'

end Check

end Negatives

/-! ## The sticky-drop release -/

section Sticky

open LeanObjectModelTests.OwnRel (checkR commitR gR st m₀ m₁ SD hf)
open LeanObjectModelTests.GetSplit (Vw rdR gx)
open LeanObjectModelTests.RelySteps (setRcBytes)
open LeanObjectModelTests.GlobalInv (heldOf)

/-- No protected object. -/
private abbrev Q0 : Nat → Prop := fun _ => False

/-- **A temporary's split check at `LEAN_RC_STICKY_DROP + 1`** logs its
drop at the count its test read. -/
theorem stickyCheck :
    TempLabel A [] Q0 Q0 0 hf 0x40 PhaseR Unit relOfR (ScalarFillLab A) [] .idle (fun _ => 0)
      (fun _ => 0) (st (gR (SD + 1) 1 []) m₀)
      ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁, fun _ => False, fun _ => False⟩
      (.rel 0x40 (SD + 1) true) ⟨1, [], false, ()⟩ ⟨0, [], false, ()⟩ [.dec (SD + 1)] :=
  .relCheck checkR rfl rfl List.not_mem_nil rfl rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl⟩) nofun

/-- Its test passed: the drop records no skip. -/
theorem stickyCheck_skips : tempEvSkips 0x40 [.dec (SD + 1)] = [] := by decide

/-- **The commit at `LEAN_RC_STICKY_DROP` logs nothing.** -/
theorem stickyCommit :
    TempLabel A [] Q0 Q0 0 hf 0x40 PhaseR Unit relOfR (ScalarFillLab A) [] (.rel 0x40 (SD + 1) true)
      (single 0x40) (fun _ => 0) (st (gR SD 2 [.release 0 0x40]) m₁)
      ⟨{ gR SD 2 [.release 0 0x40] with V := Vw (SD + 1) gx, rd := setRcBytes (rdR SD) (SD + 1),
                                        held := (fun q => heldOf [(0x40, 2)] q - single 0x40 q),
                                        pend := [] },
        m₁, fun _ => False, fun _ => False⟩
      .idle ⟨0, [], false, ()⟩ ⟨0, [], false, ()⟩ [] :=
  .relLand rfl rfl (fun _ => rfl) List.not_mem_nil rfl (.inl commitR)

end Sticky

/-- **Every landing logs nothing**: a labelled edge from an open release
is its landing. -/
theorem landing_logs_nothing {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {a : Nat} {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr}
    {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
    {ev : List TempEv}
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hr : relOf φ ≠ none) : ev = [] := by
  cases h with
  | atomic h0 => exact absurd h0 hr
  | own h0 => exact absurd h0 hr
  | writer h0 => exact absurd h0 hr
  | relCheck _ h0 => exact absurd h0 hr
  | relLand => rfl

/-! ## The parked final, labelled -/

section T5

open LeanObjectModelTests.SeqR (hf Q0)
open LeanObjectModelTests.SeqR.T5 (t₀ t₁ t₂ VF2 wfF2 dec2 envT frameT open_T stretch cert_T)
open LeanObjectModelTests.OwnRel.Final (preF coldF VF')

/-- `T5`'s run with the release a temporary's (`final_T` at the label
`true`). -/
theorem final_T' : ∃ rd, VF2.WF A rd ∧ ∃ s₃ : RunState,
    SeqR A [] Q0 Q0 Q0 0 hf ((t₂ rd).g.keepW ((t₀ rd).g.callW [] (t₁ rd).g)) (.rel 0x40 (-2) true)
      (t₂ rd) [⟨true, single 0x40, fun _ => 0, s₃⟩] .idle := by
  obtain ⟨rd, hV⟩ := wfF2
  have hV₁ := hV.decRefLive (dec2 rd)
  obtain ⟨s₃, _, -, -, -, -, h₃⟩ := SeqR.final_progress (cert_T hV true)
    (o := RelySteps.box (-1)) rfl rfl (preF hV₁) (coldF _)
  exact ⟨rd, hV, s₃, h₃⟩

/-- **`T5` labelled from one open temporary of the box**: the check, a
temporary's, logs `.dec (-2)`; the other thread's drop keeps the
accounting and the log; the final logs nothing. -/
theorem labelled_T5 : ∃ rd s₃, TempRunOn A [] Q0 Q0 Q0 0 hf 0x40 PhaseR (OwnE_R A [] Q0 Q0 0 hf)
    (EnvE_R 0) relOfR Unit (ScalarFillLab A) [] (.idle, ⟨1, [], false, ()⟩, []) (t₀ rd)
    [⟨true, fun _ => 0, fun _ => 0, t₁ rd⟩, ⟨false, single 0x40, fun _ => 0, t₂ rd⟩,
      ⟨true, single 0x40, fun _ => 0, s₃⟩]
    (.idle, ⟨0, [], false, ()⟩, [.dec (-2)]) := by
  obtain ⟨rd, hV, s₃, h₃⟩ := final_T'
  refine ⟨rd, s₃, ?_⟩
  -- the check: `open_T`'s one own step
  have h₁ := open_T hV true
  cases h₁ with
  | own step₁ c₁ w₁ sl₁ rest₁ =>
  cases rest₁
  rcases step₁ with ⟨-, h0, -⟩ | ⟨b, rcT, tg, -, e, hr₁⟩ | ⟨_, _, _, h0, -⟩
  · cases h0
  · cases e
    -- the final: `final_T'`'s one own step
    cases h₃ with
    | own step₃ c₃ w₃ sl₃ rest₃ =>
    cases rest₃
    rcases step₃ with ⟨h0, -⟩ | ⟨_, _, _, h0, -⟩ | ⟨b', rcT', tg', e', -, hr₃⟩
    · cases h0
    · cases h0
    · cases e'
      exact .own (φ₁ := (.rel 0x40 (-2) true, ⟨0, [], false, ()⟩, [.dec (-2)]))
        ⟨Or.inr (Or.inl ⟨_, _, _, rfl, rfl, hr₁⟩), [.dec (-2)],
          .relCheck hr₁ rfl rfl List.not_mem_nil rfl rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl⟩) nofun,
          rfl⟩ c₁ w₁ sl₁
        (.env (φ₁ := (.rel 0x40 (-2) true, ⟨0, [], false, ()⟩, [.dec (-2)])) (envT hV)
          ⟨⟨rfl, frameT⟩, rfl, rfl, rfl, fun _ => frameT⟩
          (.own (φ₁ := (.idle, ⟨0, [], false, ()⟩, [.dec (-2)])) ⟨Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hr₃⟩), [],
              by exact .relLand rfl rfl (fun _ => rfl) List.not_mem_nil rfl hr₃, by simp⟩ c₃ w₃ sl₃
            (.done _ _ _)))
  · cases h0

end T5

end LeanObjectModelTests.TempRunOn
