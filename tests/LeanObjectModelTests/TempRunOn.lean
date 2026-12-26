/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.PendingEdge
import LeanObjectModelTests.OP3Writers
import LeanObjectModelTests.OwnRel
import LeanObjectModelTests.SeqR
import LeanObjectModelTests.TempRunS
import LeanObjectModelTests.BigTemp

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
- **A scalar fill, concrete** (`scalar_labels`, `zero_labels`):
  `OP3Writers`' fresh array filled with the scalar `1`, its start (from no
  writer of the call's), store and finish real `PendStepX` steps and
  scalar fill labels; a zero-size fill's start and its finish at once.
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
- **A closed run, every premise discharged** (`labelled_fD`, `sign_fD`):
  `TempRunS`' stale skip and drop of the protected box at
  `LEAN_RC_STICKY_DROP` (`run_fD`) as a labelled run, its sign from
  `TempRunS.discA` through `scalarFill_ok`: the ledger the rest and the
  pair of skips, the residue empty.
- **The parked final** (`labelled_T5`): `SeqR`'s `T5` run (a check at
  `-2`, another thread's drop, the final at `-1`), labelled from one open
  temporary of the box: a `TempRunOn` run whose log is the single
  `.dec (-2)`, the landing's fragment empty.
- **The `own` arm's spare references** (`spare_own₀`, `spare_own₁`,
  `temp_not_own`), one-edge labels (`TempLabel` at `relOfUnit`):
  `SeqR`'s `W7` whole drop of the call's reference to the box, a record
  in flight, is an `own` edge with no open temporary and with one open
  beside the dropped one; with the call's one reference an open
  temporary, every label of it logs.
- **A genuine holder transferred** (`C_holder`, `holder_no_label`):
  `BigTempStoredChild`'s store of the call's exclusive `C`, which holds
  the tracked box, into a new object: with `C` a holder, the edge has no
  label.
- **The scalar fill as a closed run** (`segF`, `runF`, `cutF`, `signF`):
  the concrete fill's three steps as a `GRunS.SeqOn` segment of the
  call's own steps, labelled through `TempRunOn.scalarFill`; at the cut
  after the store no slot owed, and the sign from the discipline at its
  start, the residue empty.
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
      ⟨{ gR (SD + 1) 1 [] with pend := [.release 0 0x40] }, m₁,
          fun _ => False, fun _ => False, none⟩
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
        m₁, fun _ => False, fun _ => False, none⟩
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

/-! ## A scalar fill, concrete: one slot, and none

`OP3Writers`' fresh array (`gE₀`, `0x100` at capacity 1, no slot
stored), filled with the scalar `1` (`lean_box 0`) instead of the
pointer `0x300`: the start writes the size word, the store the slot, the
finish retires the record. A zero-size fill's start writes the size word
the fresh array already has, and its finish follows at once. -/

section ScalarFill

open LeanObjectModelTests.OP3Writers (gE₀ lE VE hlE SE)
open LeanObjectModelTests.PendingEdge (R₀)
open LeanObjectModelTests.ArrayGlobal (leaf)
open LeanObjectModelTests.GlobalInv (heldOf)

/-- The array filled with the scalar. -/
def DS : Obj := (R₀.1, .array 1 [1])

def lS : List (Nat × Obj) := [(0x100, DS), (0x300, leaf 1), (0x500, SE)]

/-- The scalar fill writer: one slot, the scalar `1`. -/
def Ws : EdgeWriter := ⟨0x100, .fill 1, 1, 0, []⟩

/-- The zero-size scalar fill writer. -/
def W0 : EdgeWriter := ⟨0x100, .fill 1, 0, 0, []⟩

/-- After the start: the size word written. -/
def rdS₁ : ByteReader := fun x => if 0x108 ≤ x ∧ x < 0x110 then readerOf lS x else readerOf lE x

def gF₁ : GState := { gE₀ with rd := rdS₁, pend := [.writer Ws] }

def gF₂ : GState :=
  { gF₁ with V := { VE with heap := VE.heap.set 0x100 (R₀.1, .array 1 ([] ++ [1])) },
             rd := readerOf lS, pend := [.writer (Ws.stored 1)] }

def gF₃ : GState := { gF₂ with pend := [] }

def gZ₁ : GState := { gE₀ with pend := [.writer W0] }

theorem lS_lE {x : Nat} (h1 : ¬ (0x108 ≤ x ∧ x < 0x110)) (h2 : x < 0x118 ∨ 0x120 ≤ x) :
    readerOf lS x = readerOf lE x := by
  by_cases hx : 0x100 ≤ x ∧ x < 0x120
  · have key : ∀ k < 32, ¬ (8 ≤ k ∧ k < 16) → (k < 24 ∨ 32 ≤ k) →
        readerOf lS (0x100 + k) = readerOf lE (0x100 + k) := by decide
    have e : x = 0x100 + (x - 0x100) := by omega
    rw [e]; exact key _ (by omega) (by omega) (by omega)
  · have hR : R₀.encode.length = 24 := by decide
    have hD : DS.encode.length = 32 := by decide
    have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 32) := by omega
    have hn' : ¬ (0x100 ≤ x ∧ x < 0x100 + 24) := by omega
    simp only [readerOf, lS, lE, List.find?_cons, hR, hD, hn, hn', decide_false]

theorem start_s : PendStepX A (fun _ => 0) (fun _ => 0) gE₀ gF₁ :=
  .start (w := Ws) (h := R₀.1) (cap := 1) rfl rfl rfl
    ⟨readerOf lE, fun _ _ => rfl, by decide⟩ rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv hn => by cases hv; exact absurd (by decide) hn)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun x hx => by
      show rdS₁ x = readerOf lE x
      unfold rdS₁
      rw [ite_eq_right (by simp only [Layout.offSize, Ws] at hx; omega)])
    (by decide)

theorem store_s : PendStepX A (fun q => if Ws.movesIn 1 && q == 1 then 1 else 0) (fun _ => 0)
    gF₁ gF₂ :=
  .store (w := Ws) (h := R₀.1) (cap := 1) (xs := []) (a := 1) (List.mem_singleton_self _)
    (by decide) rfl rfl (fun _ e => by cases e) (fun _ e => by cases e; rfl)
    (fun h => absurd (by decide) h) (fun h => absurd h (by decide)) rfl
    (funext fun q => by simp [EdgeWriter.movesIn, Ws, IsScalar]; rfl) rfl rfl rfl rfl rfl rfl
    (by decide)
    (fun x hx => by
      simp only [Ws, Layout.arrayDataOff] at hx
      show readerOf lS x = rdS₁ x
      unfold rdS₁
      by_cases h : 0x108 ≤ x ∧ x < 0x110
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact lS_lE h (by omega))
    (by decide) List.not_mem_nil rfl (by decide) (fun h => absurd h (by decide))

theorem finish_s : PendStepX A (fun _ => 0) (fun _ => 0) gF₂ gF₃ :=
  .finish (w := Ws.stored 1) (o := DS) (List.mem_singleton_self _) rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- The zero-size fill's start: the size word, `0`, as it was. -/
theorem start_z : PendStepX A (fun _ => 0) (fun _ => 0) gE₀ gZ₁ :=
  .start (w := W0) (h := R₀.1) (cap := 1) rfl rfl rfl
    ⟨readerOf lE, fun _ _ => rfl, by decide⟩ rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv hn => by cases hv; exact absurd (by decide) hn)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (by decide)

/-- Its finish at once: the cursor at the size, `0`. -/
theorem finish_z : PendStepX A (fun _ => 0) (fun _ => 0) gZ₁ gE₀ :=
  .finish (w := W0) (o := R₀) (List.mem_singleton_self _) rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

variable {Φ : Type} {φ φ' : Φ} {t : TempPh Unit}

/-- `0x100` is newly the call's at the start, from no writer of the call's. -/
theorem callW_s : gE₀.callW [] gF₁ = [0x100] := by
  simp [GState.callW, GState.writers, gE₀, gF₁, PendingOp.writer?, Ws]

theorem callW_z : gE₀.callW [] gZ₁ = [0x100] := by
  simp [GState.callW, GState.writers, gE₀, gZ₁, PendingOp.writer?, W0]

/-- **The one-slot fill's three steps are scalar fill labels**, the
tracked argument any but the destination and no holder: its start from no writer of the
call's, its store and its finish at the index `[0x100]`. -/
theorem scalar_labels {a : Nat} (ha : (0x100 : Nat) ≠ a) (s₀ s₁ s₂ s₃ : RunState) (h₀ : s₀.g = gE₀)
    (h₁ : s₁.g = gF₁)
    (h₂ : s₂.g = gF₂) (h₃ : s₃.g = gF₃) (ht : t.S = []) :
    ScalarFillLab A a [] φ (fun _ => 0) (fun _ => 0) s₀ s₁ φ' t t [] ∧
      ScalarFillLab A a [0x100] φ (fun q => if Ws.movesIn 1 && q == 1 then 1 else 0)
        (fun _ => 0) s₁ s₂ φ' t t [] ∧
      ScalarFillLab A a [0x100] φ (fun _ => 0) (fun _ => 0) s₂ s₃ φ' t t [] := by
  refine ⟨⟨rfl, rfl, h₀ ▸ h₁ ▸ start_s, Ws, 1, rfl, by decide, rfl, ha, by simp [ht],
      .inl ⟨rfl, by rw [h₀, h₁, callW_s]; exact List.mem_singleton_self _, by rw [h₀, h₁]; rfl⟩⟩,
    ⟨rfl, rfl, h₁ ▸ h₂ ▸ store_s, Ws, 1, rfl, by decide, rfl, ha, by simp [ht],
      .inr (.inl ⟨by rw [h₁]; exact List.mem_singleton_self _, List.mem_singleton_self _,
        by decide, by rw [h₁, h₂]; rfl⟩)⟩,
    ⟨rfl, rfl, h₂ ▸ h₃ ▸ finish_s, Ws.stored 1, 1, rfl, by decide, rfl, ha, by simp [ht],
      .inr (.inr ⟨by rw [h₂]; exact List.mem_singleton_self _, List.mem_singleton_self _, rfl,
        by rw [h₂, h₃]; rfl⟩)⟩⟩

/-- **The zero-size fill's start and finish are scalar fill labels.** -/
theorem zero_labels (s₀ s₁ s₂ : RunState) (h₀ : s₀.g = gE₀) (h₁ : s₁.g = gZ₁) (h₂ : s₂.g = gE₀)
    (ht : t.S = []) :
    ScalarFillLab A 0x300 [] φ (fun _ => 0) (fun _ => 0) s₀ s₁ φ' t t [] ∧
      ScalarFillLab A 0x300 [0x100] φ (fun _ => 0) (fun _ => 0) s₁ s₂ φ' t t [] := by
  refine ⟨⟨rfl, rfl, h₀ ▸ h₁ ▸ start_z, W0, 1, rfl, by decide, rfl, by decide, by simp [ht],
      .inl ⟨rfl, by rw [h₀, h₁, callW_z]; exact List.mem_singleton_self _, by rw [h₀, h₁]; rfl⟩⟩,
    ⟨rfl, rfl, h₁ ▸ h₂ ▸ finish_z, W0, 1, rfl, by decide, rfl, by decide, by simp [ht],
      .inr (.inr ⟨by rw [h₁]; exact List.mem_singleton_self _, List.mem_singleton_self _, rfl,
        by rw [h₁, h₂]; rfl⟩)⟩⟩

end ScalarFill

/-! ## A closed run, every premise discharged

`TempRunS`' stale skip and drop (`run_fD`: the box protected at
`LEAN_RC_STICKY_DROP`, the call's retain skipped stale, then its drop of
that temporary skipping) as a labelled run at the trivial phase, its own
edges `atomic`; `TempRunOn.boundary_sign` from `TempRunS`' discipline at
the start, the scalar fill the writer family. -/

section RunFD

open LeanObjectModelTests.TempRunS (r Qa hfa mz fD own_staleA own_dropA discA entry_SD skips_fD
  pInc_single stale_f run_fD seq_fD)
open LeanObjectModelTests.StaleInc (f₀ f₂ pInc SD)
open LeanObjectModelTests.GetSplit (setRc_Vw gx)

/-- No lent object. -/
private abbrev P0 : Nat → Prop := fun _ => False

/-- **`run_fD` labelled**, through the embedding (`TempRunS.toScalarRun`,
from `seq_fD` and `TempRunS.discA`): the stale skip an `atomic`
`incStale` edge, the drop an `atomic` `dec` edge, the log
`[.inc true, .dec SD]`. -/
theorem labelled_fD :
    TempRunOn A [] Qa Qa P0 0 hfa 0x40 Unit (GRunS.seqOwn A [] Qa Qa 0 hfa) GRunS.envAny relOfUnit
      Unit (ScalarFillLab A) [] ((), ⟨0, [], false, ()⟩, []) (r f₀ mz)
      [⟨true, fun _ => 0, pInc, r f₂ pInc⟩, ⟨true, single 0x40, fun _ => 0, r fD mz⟩]
      ((), ⟨0, [], false, ()⟩, [.inc true, .dec SD]) :=
  TempRunS.toScalarRun run_fD seq_fD ((DisciplineS.iff_nil rfl).mpr discA)
    ⟨List.nodup_nil, fun _ h => nomatch h⟩ (Nat.zero_le _)

/-- **Its sign, every premise discharged** (`TempRunOn.boundary_sign`
through `scalarFill_ok`, from `TempRunS.discA`): one skipped increment,
one skipped drop, no live writer of the call's, the residue empty: the
invariant is the one on the ledger without the pair. -/
theorem sign_fD : ∃ Lrest, fD.L.Perm (Lrest ++ [.skippedInc 0x40, .skippedDrop 0x40]) ∧
    (fD.Inv ↔ GlobalInv fD.V fD.held Lrest fD.D) := by
  have hd : DisciplineS Qa P0 hfa [] (r f₀ mz) := (DisciplineS.iff_nil rfl).mpr discA
  have h0 : tempExcess ([TempEv.inc true, .dec SD].map TempEv.kind) = 0 := by decide
  obtain ⟨-, -, Lrest, hL, hI, -⟩ := TempRunOn.boundary_sign scalarFill_ok (fun _ h => h)
    (fun _ h hn => absurd h hn) (show Qa 0x40 from rfl) (h := labelled_fD) (hd := hd) (h0 := h0)
  have hE : callWriterEntries (GRunS.endW [] (r f₀ mz)
      [⟨true, fun _ => 0, pInc, r f₂ pInc⟩, ⟨true, single 0x40, fun _ => 0, r fD mz⟩])
      (RunStep.last (r f₀ mz)
        [⟨true, fun _ => 0, pInc, r f₂ pInc⟩, ⟨true, single 0x40, fun _ => 0, r fD mz⟩]).g = [] := by
    simp [callWriterEntries, liveWriters, GState.writers, RunStep.last, r, fD]
  simp only [hE, List.append_nil, skips_fD] at hL hI
  refine ⟨Lrest, hL, ?_⟩
  simpa [RunStep.last, r] using hI

end RunFD

/-! ## The `own` arm's spare references

`SeqR`'s `W7` drop of the call's reference to the box at `-4`
(`own_W`, `v₁` to `v₂`): with no open temporary, an `own` edge (a spare
reference dropped, nothing logged); with the call holding one more, one
of them an open temporary, still an `own` edge; with the call's one
reference an open temporary, no `own` edge, and no label logs nothing:
the drop of a temporary is logged. These are one-edge labels
(`TempLabel` at `relOfUnit`) of a whole drop with a record in flight. -/

section Spare

open LeanObjectModelTests.SeqR (hf Q0)
open LeanObjectModelTests.SeqR.W7 (v₁ v₂ own_W dec_W inv₁)
open LeanObjectModelTests.SeqR.T13 (heapx_none)
open LeanObjectModelTests.OwnRel (g st)
open LeanObjectModelTests.GetSplit (Vw gx countWord_Vw gx_extent lw setRc_Vw rdR)
open LeanObjectModelTests.RelySteps (setRcBytes)
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check)

theorem nw_W : ¬ WriterEdge 0 [] v₁ v₂ :=
  WriterEdge.not_of_writers rfl fun _ h => by cases h

/-- **A spare drop at no open temporary is an `own` edge**: the call's
one reference to the box, none of its temporaries. -/
theorem spare_own₀ :
    TempLabel A [] Q0 Q0 0 hf 0x40 Unit Unit relOfUnit (ScalarFillLab A) [] () (single 0x40)
      (fun _ => 0) v₁ v₂ () ⟨0, [], false, ()⟩ ⟨0, [], false, ()⟩ [] :=
  .own rfl rfl nw_W (by exact own_W) (by decide) rfl (fun _ h => nomatch h)

/-- The call holding two references, the record in flight. -/
def u₁ : RunState := { v₁ with mine := heldOf [(0x40, 2)] }

/-- After its drop of one. -/
def u₂ : RunState := { v₂ with mine := heldOf [(0x40, 1)] }

theorem own_u {cw : Nat → Prop} [DecidablePred cw] :
    OwnStepS A [] Q0 Q0 0 cw hf (single 0x40) (fun _ => 0) u₁ u₂ := by
  have hp := PrimX.decRefLive (A := A) (s := u₁.g) (a := 0x40) (o := RelySteps.box (-4))
    (rc' := -3) (show 1 ≤ heldOf [(0x40, 3)] 0x40 by decide) rfl (by decide)
    (countWord_Vw (-4) gx gx_extent (by unfold RcRange; decide)) dec_W
  have hL : (u₁.g.L ++ if (rawCount (RelySteps.box (-4)).1.rc).isSome ∧
      (-3 : Int) = (RelySteps.box (-4)).1.rc then [InFlight.skippedDrop 0x40] else []) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  obtain ⟨o, rc', ho, hdec, hG⟩ := GlobalInv.decRefLive inv₁ (a := 0x40)
    (show 1 ≤ heldOf [(0x40, 3)] 0x40 by decide) dec_W
  have e : some (RelySteps.box (-4)) = some o := ho
  cases e
  rw [show decRef (RelySteps.box (-4)).1.rc = some (-3) by decide] at hdec
  cases hdec
  have hL₁ : (v₁.g.L ++ if (rawCount (RelySteps.box (-4)).1.rc).isSome ∧
      (-3 : Int) = (RelySteps.box (-4)).1.rc then [InFlight.skippedDrop 0x40] else []) = [] := hL
  rw [hL₁] at hG
  refine .prim ⟨hp, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ h => h.elim)
    (fun q => by
      by_cases h : q = 0x40
      · subst h; decide
      · simp [single, h])
    (funext fun q => by
      show heldOf [(0x40, 1)] q = heldOf [(0x40, 2)] q + 0 - single 0x40 q
      by_cases h : q = 0x40
      · subst h; decide
      · simp [heldOf, List.lookup, single, h, beq_false_of_ne h])
    (fun x hx => ?_) rfl rfl (GState.callIdle_nil rfl) rfl rfl
  rcases hx with hx | hx
  · by_cases e : x = 0x40
    · subst e; exact .inr (.root (.inl (by decide)))
    · refine absurd ?_ hx
      show (Vw (-3) gx).heap x = (Vw (-4) gx).heap x
      rw [← setRc_Vw (-4) (-3) gx]; simp [LeanHeap.setRc, e]
  · exact absurd hx (Nat.lt_irrefl 0)

/-- **A spare drop beside an open temporary is an `own` edge**: two of the
call's references, one its open temporary, the other dropped. -/
theorem spare_own₁ :
    TempLabel A [] Q0 Q0 0 hf 0x40 Unit Unit relOfUnit (ScalarFillLab A) [] () (single 0x40)
      (fun _ => 0) u₁ u₂ () ⟨1, [], false, ()⟩ ⟨1, [], false, ()⟩ [] :=
  .own rfl rfl (WriterEdge.not_of_writers rfl fun _ h => by cases h) (by exact own_u)
    (by decide) rfl (fun _ h => nomatch h)

/-- The fresh object `W7`'s drop cannot have allocated. -/
theorem W_no_alloc {q : Nat} (h : v₁.g.V.heap q = none) : v₂.g.V.heap q = none := by
  have h1 : q ≠ 0x40 := fun e => by subst e; cases h
  have h2 : q ≠ 0x100 := fun e => by subst e; cases h
  exact heapx_none h1 h2

/-- **The drop of the call's one reference, an open temporary, is no
`own` edge, and no label of it logs nothing**: it is the temporary's
logged drop. -/
theorem temp_not_own {t t' : TempPh Unit} {ev : List TempEv} (ht : t = ⟨1, [], false, ()⟩)
    (h : TempLabel A [] Q0 Q0 0 hf 0x40 Unit Unit relOfUnit (ScalarFillLab A) [] () (single 0x40)
      (fun _ => 0) v₁ v₂ () t t' ev) : ev ≠ [] := by
  cases h with
  | atomic _ _ _ hat =>
    cases hat with
    | incImm _ _ hc => exact absurd (hc 0x40) (by decide)
    | incCheck _ _ hp => exact absurd hp (by simp [v₁, v₂])
    | incLand => cases ht
    | incStale _ _ hc => exact absurd (hc 0x40) (by decide)
    | dec => exact List.cons_ne_nil _ _
    | store _ _ _ hq0 hq1 => rw [W_no_alloc hq0] at hq1; cases hq1
    | retire _ hq => cases ht; cases hq
    | dropStored _ hq => cases ht; cases hq
  | own _ _ _ _ hca => subst ht; exact absurd hca (by decide)
  | writer _ _ hwe => exact absurd hwe nw_W
  | relCheck _ _ h' => cases h'
  | relLand h' => cases h'

end Spare

/-! ## A genuine holder transferred: no label

`BigTempStoredChild`'s state before the store, after the retain
(`u₁`): the call holds `C` (`0x80`) exclusively, at the count 1, its one
field the box `0x40`, the tracked argument. The call's store
(`storeStep`, an `OwnStep` at any reader `rd` with `Vd.WF A rd`, one of
which exists, `wfd`) adopts `P₂`, whose fields are the box and `C`: it
consumes the call's reference to `C` without freeing it. With `C` a
holder of the accounting, no arm labels that edge: `own` and `store`
consume no holder's reference, and `retire` and `dropStored` consume
exactly one holder's reference, while the store consumes references to
both `C` and the box. -/

section HolderStore

open LeanObjectModelTests.BigTempStoredChild (P₂ Hc Hc_ne)
open LeanObjectModelTests.BigTempSticky (Q caller)
open LeanObjectModelTests.RelySteps (P box)

/-- `BigTempStoredChild`'s states before and after the store. -/
private abbrev uC₁ := LeanObjectModelTests.BigTempStoredChild.u₁
private abbrev uC₂ := LeanObjectModelTests.BigTempStoredChild.u₂

/-- `C` is a holder of the call's at `u₁` (`Holder`: exclusive, no
`stale` entry from it). -/
theorem C_holder (rd : ByteReader) : Holder (uC₁ rd) 0x80 := by
  refine ⟨⟨⟨P, rfl, rfl⟩, rfl, rfl, rfl, fun x hx _ => ?_, fun c oc hc => ?_⟩, fun _ => rfl⟩
  · simp [uC₁, BigTempStoredChild.u₁] at hx
  · by_cases h1 : c = 0x80
    · subst h1; cases hc; rfl
    by_cases h2 : c = 0x40
    · subst h2; cases hc; rfl
    · rw [show (uC₁ rd).g.V.heap c = Hc (-4) c from rfl, Hc_ne _ h1 h2] at hc; cases hc

theorem nw_C (rd : ByteReader) : ¬ WriterEdge 0 [] (uC₁ rd) (uC₂ rd) :=
  WriterEdge.not_of_writers rfl fun _ h => by cases h

/-- **The transfer of a genuine holder has no label**: at any accounting
listing `C` among the holders. -/
theorem holder_no_label (rd : ByteReader) {t t' : TempPh Unit} {ev : List TempEv}
    (hS : 0x80 ∈ t.S)
    (h : TempLabel A [] Q Q 0 caller 0x40 Unit Unit relOfUnit (ScalarFillLab A) [] ()
      (fun q => P₂.2.refs.count q) (single 0x400) (uC₁ rd) (uC₂ rd) () t t' ev) : False := by
  have c40 : P₂.2.refs.count 0x40 = 1 := by decide
  have c80 : P₂.2.refs.count 0x80 = 1 := by decide
  cases h with
  | atomic _ _ _ hat =>
    cases hat with
    | incImm _ _ hc => exact absurd (hc 0x80) (by decide)
    | incCheck _ _ hp => exact absurd hp (by simp [uC₂, BigTempStoredChild.u₂])
    | incLand _ _ hc => exact absurd (hc 0x80) (by decide)
    | incStale _ _ hc => exact absurd (hc 0x80) (by decide)
    | dec _ hc => exact absurd (hc 0x80) (by decide)
    | store _ _ _ _ _ _ _ hfr => exact absurd (hfr 0x80 hS) (by decide)
    | retire _ _ hc =>
      have h1 := hc 0x40; have h2 := hc 0x80
      rw [c40] at h1; rw [c80] at h2
      simp only [single] at h1 h2
      split at h1 <;> split at h2 <;> first | omega | simp_all
    | dropStored _ _ hc =>
      have h1 := hc 0x40; have h2 := hc 0x80
      rw [c40] at h1; rw [c80] at h2
      simp only [single] at h1 h2
      split at h1 <;> split at h2 <;> first | omega | simp_all
  | own _ _ _ _ _ _ hfr => exact absurd (hfr 0x80 hS).1 (by decide)
  | writer _ _ hwe => exact absurd hwe (nw_C rd)
  | relCheck _ _ h' => cases h'
  | relLand h' => cases h'

end HolderStore

/-! ## The scalar fill as a closed run, every premise discharged

The scalar fill of `ScalarFill` (`Ws`, start, store, finish) as the
call's own steps, the other thread's shared empty array `0x500` the
tracked argument, protected and held by the caller: a `GRunS.SeqOn`
segment of `GRunS.seqOwn` steps and scalar fill labels, labelled by
`TempRunOn.scalarFill`; at the cut after the store, the fill's
destination in the index, the invariant holds with `E = []`
(`scalar_cut`), and at its end the sign (`scalar_sign`, through
`TempRunOn.boundary_sign`) from the discipline at its start. -/

section ScalarRun

open LeanObjectModelTests.OP3Writers (gE₀ lE VE hlE mineE mineE_eq own_of)
open LeanObjectModelTests.PendingEdge (R₀)
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check)

/-- The tracked argument: the shared empty array. -/
private abbrev Qs : Nat → Prop := (· = 0x500)

/-- The caller's one reference to it. -/
def hfs : Nat → Nat := heldOf [(0x500, 1)]

private abbrev Pf : Nat → Prop := fun _ => False

/-- The call's references: the array, the leaf; after the start the
array parked. -/
def mineF : Nat → Nat := heldOf [(0x300, 1)]

def sF₀ : RunState := ⟨gE₀, mineE, fun _ => False, fun _ => False, none⟩
def sF₁ : RunState := ⟨gF₁, mineF, fun _ => False, fun _ => False, none⟩
def sF₂ : RunState := ⟨gF₂, mineF, fun _ => False, fun _ => False, none⟩
def sF₃ : RunState := ⟨gF₃, mineE, fun _ => False, fun _ => False, none⟩

theorem leF (q : Nat) : sF₀.mine q + hfs q ≤ sF₀.g.held q := by
  rw [show sF₀.mine q = mineE q from rfl, mineE_eq]
  by_cases a : q = 0x100
  · subst a; decide
  by_cases b : q = 0x300
  · subst b; decide
  by_cases c : q = 0x500
  · subst c; decide
  simp [hfs, sF₀, gE₀, hlE, heldOf, List.lookup, a, b, beq_false_of_ne a, beq_false_of_ne b,
    beq_false_of_ne c]

/-- **The discipline at the fill's start**: the call holds the fresh
array and the leaf, the caller the shared array, protected. -/
theorem discF : Discipline Qs hfs sF₀ where
  noCallLoan _ h := by simp [sF₀, gE₀] at h
  inv := ⟨globalCount_of_check (l := lE) (hl := hlE) (L := []) (D := []) (by decide),
    fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl leF
  committed := RunState.committed_of_nil rfl leF
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lE
  threadLocal := RunState.threadLocal_of_ofList lE
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a _ ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by
    subst ha
    rw [show sF₀.g.V.heap 0x500 = some (⟨-1, 0, 0, Layout.tagArray⟩, .array 1 []) from rfl] at ho
    cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [sF₀, gE₀])
  pendingEdge := .of_nil rfl fun _ _ => by simp [sF₀, gE₀]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

variable {cw : Nat → Prop} [DecidablePred cw]

theorem parkF₀ (q : Nat) : gE₀.callPark cw q = 0 := by
  simp [GState.callPark, GState.writers, gE₀]

theorem parkF₁ (hcw : ∀ d, cw d ↔ d = 0x100) (q : Nat) :
    gF₁.callPark cw q = if q = 0x100 then 1 else 0 := by
  simp [GState.callPark, GState.writers, gF₁, PendingOp.writer?, Ws, EdgeWriter.parked, IsScalar, hcw]

theorem parkF₂ (hcw : ∀ d, cw d ↔ d = 0x100) (q : Nat) :
    gF₂.callPark cw q = if q = 0x100 then 1 else 0 := by
  simp [GState.callPark, GState.writers, gF₂, gF₁, PendingOp.writer?, Ws, EdgeWriter.parked,
    EdgeWriter.stored, EdgeWriter.owes, EdgeWriter.movesIn, IsScalar, hcw]

theorem parkF₃ (q : Nat) : gF₃.callPark cw q = 0 := by
  simp [GState.callPark, GState.writers, gF₃]

theorem mineF_eq (q : Nat) : mineF q = if q = 0x300 then 1 else 0 := by
  by_cases b : q = 0x300
  · subst b; decide
  simp [mineF, heldOf, List.lookup, beq_false_of_ne b, b]

theorem own_startF (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A [] Qs Qs 1 cw hfs (fun _ => 0) (fun _ => 0) sF₀ sF₁ :=
  .writer start_s (own_of hcw fun op hop => by
      simp only [sF₀, sF₁, gE₀, gF₁, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gF₁.callPark _ q ≤ mineE q + gE₀.callPark _ q + 0
      rw [parkF₁ hcw, parkF₀, mineE_eq]; omega)
    (fun w hw _ h => by
      obtain rfl : w = Ws := by simpa [sF₁, gF₁, GState.writers, PendingOp.writer?] using hw
      exact absurd h (by decide))
    (fun w _ hw _ _ _ => by
      obtain rfl : w = Ws := by simpa [sF₁, gF₁] using hw
      exact ⟨R₀.1, rfl, rfl⟩)
    (funext fun q => by
      show mineF q = mineE q + gE₀.callPark _ q + 0 - 0 - gF₁.callPark _ q
      rw [parkF₁ hcw, parkF₀, mineE_eq, mineF_eq]; split <;> split <;> omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_storeF (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A [] Qs Qs 1 cw hfs (fun q => if Ws.movesIn 1 && q == 1 then 1 else 0) (fun _ => 0)
      sF₁ sF₂ :=
  .writer store_s (own_of hcw fun op hop => by
      simp only [sF₁, sF₂, gF₁, gF₂, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if Ws.movesIn 1 && q == 1 then 1 else 0) + gF₂.callPark _ q ≤
        mineF q + gF₁.callPark _ q + 0
      rw [parkF₁ hcw, parkF₂ hcw]
      simp [EdgeWriter.movesIn, Ws, IsScalar])
    (fun w hw _ h => by
      obtain rfl : w = Ws.stored 1 := by simpa [sF₂, gF₂, GState.writers, PendingOp.writer?] using hw
      exact absurd h (by decide))
    (fun w _ hw _ hc _ => by
      obtain rfl : w = Ws.stored 1 := by simpa [sF₂, gF₂] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show mineF q = mineF q + gF₁.callPark _ q + 0 - (if Ws.movesIn 1 && q == 1 then 1 else 0) -
        gF₂.callPark _ q
      rw [parkF₁ hcw, parkF₂ hcw]
      simp [EdgeWriter.movesIn, Ws, IsScalar])
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨Ws, List.mem_singleton_self _, (hcw _).2 rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [sF₂, gF₂, sF₁, gF₁, gE₀, LeanHeap.set, e]) h
      · exact absurd h (by simp))
    (fun x _ hx _ _ => by
      subst hx; simp [sF₂, gF₂, sF₁, gF₁, gE₀, LeanHeap.set]) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_finishF (hcw : ∀ d, cw d ↔ d = 0x100) :
    OwnStepS A [] Qs Qs 1 cw hfs (fun _ => 0) (fun _ => 0) sF₂ sF₃ :=
  .writer finish_s (own_of hcw fun op hop => by
      simp only [sF₂, sF₃, gF₂, gF₃, List.append_nil, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gF₃.callPark _ q ≤ mineF q + gF₂.callPark _ q + 0
      rw [parkF₂ hcw, parkF₃]; omega)
    (fun _ h => by simp [GState.writers, sF₃, gF₃] at h)
    (fun _ _ hw => by simp [sF₃, gF₃] at hw)
    (funext fun q => by
      show mineE q = mineF q + gF₂.callPark _ q + 0 - 0 - gF₃.callPark _ q
      rw [parkF₂ hcw, parkF₃, mineE_eq, mineF_eq]; split <;> split <;> omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem callW_F₁ : gE₀.callW [] gF₁ = [0x100] := callW_s
theorem callW_F₂ : gF₁.callW [0x100] gF₂ = [0x100] := by decide
theorem callW_F₃ : gF₂.callW [0x100] gF₃ = [] := by decide

/-- The fill's trace. -/
def trF : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, sF₁⟩,
    ⟨true, fun q => if Ws.movesIn 1 && q == 1 then 1 else 0, fun _ => 0, sF₂⟩,
    ⟨true, fun _ => 0, fun _ => 0, sF₃⟩]

/-- **The fill as a segment of the spine**: each step the call's own
(`GRunS.seqOwn`, the writer attributed at its index) and a scalar fill
label. -/
theorem segF : GRunS.SeqOn A [] Unit
    (fun W _ c p s s' _ => GRunS.seqOwn A [] Qs Qs 1 hfs W () c p s s' () ∧
      ScalarFillLab A 0x500 W () c p s s' () (⟨0, [], false, ()⟩ : TempPh Unit) ⟨0, [], false, ()⟩ [])
    GRunS.envAny Qs Pf 1 hfs [] () sF₀ trF () := by
  obtain ⟨l₁, l₂, l₃⟩ := scalar_labels (a := 0x500) (by decide) (φ := ()) (φ' := ())
    (t := ⟨0, [], false, ()⟩) sF₀ sF₁ sF₂ sF₃ rfl rfl rfl rfl rfl
  have c₁ : ∀ d, (d ∈ ([] : List Nat) ∨ d ∈ sF₀.g.callW [] sF₁.g) ↔ d = 0x100 := fun d => by
    show _ ∨ d ∈ gE₀.callW [] gF₁ ↔ _
    rw [callW_F₁]; simp
  have c₂ : ∀ d, (d ∈ sF₀.g.callW [] sF₁.g ∨ d ∈ sF₁.g.callW (sF₀.g.callW [] sF₁.g) sF₂.g) ↔
      d = 0x100 := fun d => by
    show d ∈ gE₀.callW [] gF₁ ∨ d ∈ gF₁.callW (gE₀.callW [] gF₁) gF₂ ↔ _
    rw [callW_F₁, callW_F₂]; simp
  have c₃ : ∀ d, (d ∈ sF₁.g.callW (sF₀.g.callW [] sF₁.g) sF₂.g ∨
      d ∈ sF₂.g.callW (sF₁.g.callW (sF₀.g.callW [] sF₁.g) sF₂.g) sF₃.g) ↔ d = 0x100 := fun d => by
    show d ∈ gF₁.callW (gE₀.callW [] gF₁) gF₂ ∨
      d ∈ gF₂.callW (gF₁.callW (gE₀.callW [] gF₁) gF₂) gF₃ ↔ _
    rw [callW_F₁, callW_F₂, callW_F₃]; simp
  have w₁ : sF₀.g.callW [] sF₁.g = [0x100] := callW_F₁
  have w₂ : sF₁.g.callW (sF₀.g.callW [] sF₁.g) sF₂.g = [0x100] := by
    rw [w₁]; exact callW_F₂
  refine .own (φ₁ := ()) ⟨own_startF c₁, l₁⟩ (fun _ h => absurd h (by simp [sF₀, gE₀]))
    (fun _ => by simp [sF₀, sF₁, gE₀, gF₁]) (fun _ ⟨_, h⟩ => absurd h (by simp [sF₀, gE₀])) ?_
  refine .own (φ₁ := ()) ⟨own_storeF c₂, by rw [w₁]; exact l₂⟩ (fun _ h => absurd h (by simp [sF₁, gF₁]))
    (fun _ => by simp [sF₁, sF₂, gF₁, gF₂, Ws, EdgeWriter.stored])
    (fun _ ⟨_, h⟩ => absurd h (by simp [sF₁, gF₁])) ?_
  exact .own (φ₁ := ()) ⟨own_finishF c₃, by rw [w₂]; exact l₃⟩ (fun _ h => absurd h (by simp [sF₂, gF₂, gF₁]))
    (fun _ => by simp [sF₂, sF₃, gF₂, gF₃, gF₁])
    (fun _ ⟨_, h⟩ => absurd h (by simp [sF₂, gF₂, gF₁])) (.done _ _ _)

/-- **The fill labelled** (`TempRunOn.scalarFill`). -/
theorem runF : TempRunOn A [] Qs Qs Pf 1 hfs 0x500 Unit (GRunS.seqOwn A [] Qs Qs 1 hfs)
    GRunS.envAny relOfUnit Unit (ScalarFillLab A) [] ((), ⟨0, [], false, ()⟩, []) sF₀ trF
    ((), ⟨0, [], false, ()⟩, []) :=
  TempRunOn.scalarFill rfl segF

/-- **At the interior cut after the store** (`W = [0x100]`, the fill's
destination in the index): the invariant through `scalar_cut`, no slot
owed. -/
theorem cutF : GRunS.endW [] sF₀ (trF.take 2) = [0x100] ∧
    callWriterEntries (GRunS.endW [] sF₀ (trF.take 2)) (RunStep.last sF₀ (trF.take 2)).g = [] := by
  have hd : DisciplineS Qs Pf hfs [] sF₀ := (DisciplineS.iff_nil rfl).mpr discF
  obtain ⟨xₘ, h₁, -⟩ := GRunS.SeqOn.append_iff.mp (show TempRunOn A [] Qs Qs Pf 1 hfs 0x500 Unit
    (GRunS.seqOwn A [] Qs Qs 1 hfs) GRunS.envAny relOfUnit Unit (ScalarFillLab A) []
    ((), ⟨0, [], false, ()⟩, []) sF₀ (trF.take 2 ++ trF.drop 2) ((), ⟨0, [], false, ()⟩, []) from runF)
  refine ⟨?_, (scalar_cut (fun _ h => h) (fun _ h hn => absurd h hn) (show Qs 0x500 from rfl) h₁
    hd).2.1⟩
  show gF₁.callW (gE₀.callW [] gF₁) gF₂ = _
  rw [callW_F₁, callW_F₂]

/-- **Its sign, every premise discharged**: an empty log, no slot owed,
the residue empty. -/
theorem signF : ∃ Lrest, gF₃.L.Perm Lrest ∧ (gF₃.Inv ↔ GlobalInv gF₃.V gF₃.held Lrest gF₃.D) := by
  have hd : DisciplineS Qs Pf hfs [] sF₀ := (DisciplineS.iff_nil rfl).mpr discF
  have h0 : tempExcess (([] : List TempEv).map TempEv.kind) = 0 := rfl
  obtain ⟨-, Lrest, hL, hI⟩ := scalar_sign (fun _ h => h) (fun _ h hn => absurd h hn)
    (show Qs 0x500 from rfl) (h := runF) (hd := hd) (h0 := h0)
  simp only [tempEvSkips, List.flatMap_nil, List.append_nil, List.count_nil, Nat.sub_self,
    List.replicate_zero] at hL hI
  exact ⟨Lrest, hL, hI⟩

end ScalarRun

end LeanObjectModelTests.TempRunOn
