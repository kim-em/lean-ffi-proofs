/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.EpisodeReplay
import LeanObjectModelTests.EpisodeReplayGet
import LeanObjectModelTests.OP3Writers
import LeanObjectModelTests.GcdProv
import LeanObjectModelTests.IRunBuild

/-!
# Tests: main's text of each strengthened statement fails on a real step (GETWIN-2)

GETWIN-2 adds the call's get window token (`RunState.callWin`) and its
invariant (`DisciplineS.callWin`), and strengthens premises of merged
statements to keep it. For each, a witness applies main's exact
statement, over this branch's `RunState`, to a real step (for the
equation lemmas, to concrete states) whose post-state's token names a ref
with no record in flight (`0x777`), and refutes the conclusion
(`not_tok`: no state of `DisciplineS` has such a token), or, for the
`OwnStepS` facts, a real get step that moves the counted word main's text
says is kept.

- **The get's narrowing facts** (`nil_stQ_needs_hw`, `notW_stQ_needs_hng`,
  `nil_cases_needs_hw`): a get's increment of a single-threaded word
  (`getP`, not a writer edge, `notWriter_P`).
- **The writers' steps** (`ownStore_needs_hnw`, `ownFinish_needs_hnw`,
  `ownStart_needs_hnw`, `ownWriter_needs_hnw`, `writerLand_needs_hcw`,
  `writerSettle_needs_hcw`): the fill's start, stores, finish, landing
  (a new Discipline proof at the fill's start, `discAS`, carried by
  `DisciplineS.ownStepS` over five steps to `discAC`), and the
  settlement of a fill of a single-threaded box (`settleZ`; its
  post-state of the branch's `WriterSettle` arm, `discZT`). For
  `writerSettle` no premise of main's text constrains the post-state's
  token, which is why main's statement could not be kept: the witness
  resets it on the one real settlement here.
- **The call's tickets** (`ownCheck_needs_hcw`, `ownLand_needs_hcw`,
  `ownStaleSkip_needs_hcw`, `ownStepM_needs_hnw`): the race's test and
  landing, a stale skip and a retain.
- **The frames** (`ofB_needs_hcw`, `otherStepP_needs_hcw`,
  `otherStepP_needs_hrec`): the race's start, and the environment's close,
  with the token after it on the persistent record the close erases (an
  `OtherStepP` step, though not a runtime one: another thread closing the
  window the call's token names is what `hrec` excludes).
- **The equations** (`eq_lift_needs_hcw`, `lift_end_needs_hcw`,
  `eq_mk_needs_h14`): concrete states; main's `eq_mk` does not elaborate
  against the five-field `RunState`, and no completion of its anonymous
  constructor with a fixed token `cw` holds.
-/

namespace LeanObjectModelTests.MainTextWitness

open LeanObjectModel LeanObjectModelTests

private abbrev A : AddrProfile := .aarch64_va48

/-- **The shared helper**: a window token on a ref with no record in
flight is no state of `DisciplineS`. -/
theorem not_tok {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState} {y : Nat}
    (hw : s.callWin = some y) (h0 : s.g.winCount y = 0) : ¬ DisciplineS Q P hf W s := fun hd => by
  have := (hd.callWin y hw).1
  omega

section Get
open LeanObjectModelTests.GetSplit
open LeanObjectModelTests.GlobalInv (heldOf)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)


/-! ## A get's whole increment of a single-threaded word -/

def gP₁ : GState :=
  ⟨Vw 1 gx0, rdR 1, heldOf [(0x40, 1)], [], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.persistent [])]⟩
def gP₂ : GState :=
  ⟨Vw 2 gx0, setRcBytes (rdR 1) 2, heldOf [(0x40, 2)], [], [], [], [], [], [],
    [.refGet 0x100 0x40 .incd (.persistent [])]⟩
def σP₁ : RunState := ⟨gP₁, fun _ => 0, fun _ => False, fun _ => False, some 0x100⟩
def σP₂ : RunState := ⟨gP₂, fun _ => 0, fun _ => False, fun _ => False, some 0x100⟩

theorem held_P (q : Nat) :
    heldOf [(0x40, 2)] q = heldOf [(0x40, 1)] q + if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, e, beq_false_of_ne e]

theorem incP :
    PendStepX A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) gP₁ gP₂ :=
  .getInc (x := 0x100) (w := 0x40) (l := .persistent []) (List.mem_singleton_self _)
    (fun h => absurd h (by decide))
    (fun _ => ⟨RelySteps.box 1, List.not_mem_nil, rfl, by unfold RcRange; decide,
      countWord_Vw _ _ gx0_extent (by unfold RcRange; decide), fun _ _ _ => apart_Vw _ _ gx0_extent,
      ⟨RelySteps.box 1, rfl, by
          show Vw 2 gx0 = { Vw 1 gx0 with heap := (Vw 1 gx0).heap.setRc 0x40 (incRefN 1 1) }
          rw [show incRefN 1 1 = 2 by decide, setRc_Vw]; rfl,
        setRcBytes_writes _ _, by
          show BytesAt (setRcBytes (rdR 1) 2) 0x40 (rcBytes (incRefN 1 1))
          rw [show incRefN 1 1 = 2 by decide]; exact setRcBytes_at _ _⟩,
      by decide, by decide⟩)
    (funext held_P) rfl rfl rfl rfl rfl (by simp [gP₁, gP₂])

theorem getP (Q : Nat → Prop) (hQ : ¬ Q 0x100) (cw : Nat → Prop) :
    OwnGet A Q 0 cw (fun _ => 0) (fun _ => 0) (fun _ => 0) σP₁ σP₂ 0x100 0x40 where
  step := ⟨_, _, incP⟩
  phase := .inr (.inl ⟨rfl, rfl, rfl, .persistent [], .open, .incd, List.mem_singleton_self _,
    .inl ⟨rfl, rfl⟩, by simp [σP₁, σP₂, gP₁, gP₂], trivial⟩)
  hc := rfl
  mine := funext fun _ => (Nat.add_zero _).symm
  mineTok := rfl
  hfTok := rfl
  notQ := hQ
  seqOpen h := absurd h (by simp [σP₁])
  noRel := by decide

theorem nil_stQ_needs_hw :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat}
      {s s' : RunState}, OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s' →
        ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x := fun h => by
  have := h (A := A) (Ψ := []) (OwnStepS.get (getP (· = 0x40) (by decide) _)) 0x40 (RelySteps.box 1)
    rfl rfl (by decide)
  revert this; decide

theorem notWriter_P : ¬ WriterEdge 0 [] σP₁ σP₂ := fun h => by
  rcases h with h | ⟨h, -⟩ <;> exact h rfl

theorem notW_stQ_needs_hng :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {W : List Nat}
      {s s' : RunState} {hf c p : Nat → Nat},
      OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s' →
      ¬ WriterEdge tid W s s' →
        ∀ x o, Q₀ x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x := fun h => by
  have := h (A := A) (Ψ := []) (Q₀ := (· = 0x40)) (Q := fun _ => False) (W := [])
    (OwnStepS.get (getP _ id _)) notWriter_P 0x40 (RelySteps.box 1) rfl rfl (by decide)
  revert this; decide

/-! ## nil_cases -/

open LeanObjectModelTests.EpisodeReplayGet (σ₁ σ₂ getChk discG₁) in
theorem nil_cases_needs_hw :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat}
      {s s' : RunState}, OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' →
    (∃ r r' : ByteReader, OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := r } }
        { s' with g := { s'.g with rd := r' } }) ∨
      (∃ a, s'.g = { s.g with pend := .staleCheck tid a :: s.g.pend } ∧ s'.mine = s.mine ∧
        s'.mineTok = s.mineTok ∧ s'.hfTok = s.hfTok ∧ c = (fun _ => 0) ∧ p = (fun _ => 0)) ∨
      (∃ a n, CheckedLand A tid a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) ∨
      (∃ a n, StaleSkip A a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) := fun h => by
  rcases h (A := A) (Ψ := []) (Q₀ := fun _ => False) (OwnStepS.get (getChk _)) with
    ⟨r, r', hM⟩ | ⟨a, hg, -⟩ | ⟨a, n, hL, -⟩ | ⟨a, n, hS, -⟩
  · have := OwnStepM.pend_eq hM discG₁.inv
    change σ₂.g.pend = σ₁.g.pend at this
    revert this; decide
  · have : σ₂.g.pend.length = σ₁.g.pend.length + 1 := by rw [hg]; rfl
    revert this; decide
  · have := hL.1
    simp [σ₁, g₁] at this
  · obtain ⟨hn, _, -, -, -, -, -, -, -, -, hL'⟩ := hS
    cases n with
    | zero => omega
    | succ n => simp [σ₁, σ₂, g₁, g₂, List.replicate_succ] at hL'

/-! ## cases_of_not_writerEdge -/

open LeanObjectModelTests.EpisodeReplayGet (σ₁ σ₂ getChk discG₁) in
theorem notWriter_chk : ¬ WriterEdge 0 [] σ₁ σ₂ := fun h => by
  rcases h with h | ⟨h, -⟩ <;> exact h rfl

open LeanObjectModelTests.EpisodeReplayGet (σ₁ σ₂ getChk discG₁) in
/-- **`OwnStepS.cases_of_not_writerEdge` needs its get disjunct**: main's
four-way split fails at the get's test (`getChk`), which is no writer edge
(`notWriter_chk`), as `nil_cases_needs_hw`'s does. -/
theorem cases_of_not_writerEdge_needs_get :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {W : List Nat}
      {hf c p : Nat → Nat} {s s' : RunState},
      OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s' →
      ¬ WriterEdge tid W s s' →
    (∃ r r' : ByteReader, OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := r } }
        { s' with g := { s'.g with rd := r' } }) ∨
      (∃ a, s'.g = { s.g with pend := .staleCheck tid a :: s.g.pend } ∧ s'.mine = s.mine ∧
        s'.mineTok = s.mineTok ∧ s'.hfTok = s.hfTok ∧ c = (fun _ => 0) ∧ p = (fun _ => 0)) ∨
      (∃ a n, CheckedLand A tid a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) ∨
      (∃ a n, StaleSkip A a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) := fun h => by
  rcases h (A := A) (Ψ := []) (Q₀ := fun _ => False) (W := []) (OwnStepS.get (getChk _))
      notWriter_chk with
    ⟨r, r', hM⟩ | ⟨a, hg, -⟩ | ⟨a, n, hL, -⟩ | ⟨a, n, hS, -⟩
  · have := OwnStepM.pend_eq hM discG₁.inv
    change σ₂.g.pend = σ₁.g.pend at this
    revert this; decide
  · have : σ₂.g.pend.length = σ₁.g.pend.length + 1 := by rw [hg]; rfl
    revert this; decide
  · have := hL.1
    simp [σ₁, g₁] at this
  · obtain ⟨hn, _, -, -, -, -, -, -, -, -, hL'⟩ := hS
    cases n with
    | zero => omega
    | succ n => simp [σ₁, σ₂, g₁, g₂, List.replicate_succ] at hL'

/-! ## ownStore, ownFinish -/

open LeanObjectModelTests.OP3Writers

/-- `sE₂` with a window token naming a ref no record is on. -/
def sE₂w : RunState := { sE₂ with callWin := some 0x777 }
def sE₃w : RunState := { sE₃ with callWin := some 0x777 }

theorem ownStore_needs_hnw :
    ¬ ∀ {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {w : EdgeWriter} {s s' : RunState}
      {P : Nat → Prop} {W : List Nat}, DisciplineS Q P hf W s →
      ∀ {h : ObjHdr} {cap : Nat} {xs : List Nat} {a : Nat},
      PendStepX A (fun q => if w.movesIn a && q == a then 1 else 0) (fun _ => 0) s.g s'.g →
      .writer w ∈ s.g.pend → w.dst ∈ W →
      s.g.V.heap w.dst = some (h, .array cap xs) → xs.length = w.cursor →
      (∀ src, w.op = .copy src → w.out = [] ∧
        ∃ hs caps ys, s.g.V.heap src = some (hs, .array caps ys) ∧ ys[w.cursor]? = some a) →
      (∀ v, w.op = .fill v → a = v) →
      s'.g.V = { s.g.V with heap := s.g.V.heap.set w.dst (h, .array cap (xs ++ [a])) } →
      s'.g.held = (fun q => s.g.held q - if w.movesIn a && q == a then 1 else 0) →
      s'.g.L = (if w.owes a then s.g.L ++ [.edgeInc w.dst a] else s.g.L) → s'.g.D = s.g.D →
      s'.g.dels = s.g.dels → s'.g.raw = s.g.raw → s'.g.resv = s.g.resv →
      s'.g.marks = s.g.marks →
      s'.g.pend = s.g.pend.map (fun op => if op = .writer w then .writer (w.stored a) else op) →
      s'.mine = s.mine → s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      s.g.CallIdle →
      DisciplineS Q P hf W s' := fun H => by
  have hd := H (A := A) (s := sE₁) (s' := sE₂w) (w := Wf) disc_writer store_f
    (List.mem_singleton_self _) (by decide) rfl rfl (fun _ e => by cases e) (fun _ e => by cases e; rfl)
    rfl rfl (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl rfl (GState.callIdle_nil rfl)
  have := (hd.callWin 0x777 rfl).1
  revert this; decide

/-- The discipline after the store, by the branch's `DisciplineS.ownStore`. -/
theorem disc_stored : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] sE₂ :=
  DisciplineS.ownStore (A := A) (s := sE₁) (s' := sE₂) (w := Wf) disc_writer store_f
    (List.mem_singleton_self _) (by decide) rfl rfl (fun _ e => by cases e) (fun _ e => by cases e; rfl)
    rfl rfl (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem ownFinish_needs_hnw :
    ¬ ∀ {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {w : EdgeWriter} {s s' : RunState}
      {P : Nat → Prop} {W : List Nat}, DisciplineS Q P hf W s →
      PendStepX A (fun _ => 0) (fun _ => 0) s.g s'.g →
      s'.g.V = s.g.V → s'.g.held = s.g.held → s'.g.L = s.g.L → s'.g.D = s.g.D →
      s'.g.dels = s.g.dels → s'.g.raw = s.g.raw → s'.g.resv = s.g.resv →
      s'.g.marks = s.g.marks → s'.g.pend = s.g.pend.erase (.writer w) →
      w ∈ s.g.writers → w.dst ∈ W → w.out = [] →
      s'.mine = (fun q => s.mine q + w.parked q) →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok → s.g.CallIdle →
      DisciplineS Q P hf W s' := fun H => by
  have hd := H (A := A) (s := sE₂) (s' := sE₃w) (w := Wf.stored 0x300) disc_stored finish_f
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (funext fun q => by
      by_cases a : q = 0x100
      · subst a; decide
      · simp [sE₃w, sE₃, sE₂, heldOf, a, Wf, EdgeWriter.stored, EdgeWriter.parked, EdgeWriter.owes,
          EdgeWriter.movesIn, IsScalar])
    rfl rfl (GState.callIdle_nil rfl)
  have := (hd.callWin 0x777 rfl).1
  revert this; decide

end Get

/-! ## `ownCheck`, `ownLand`: the race -/

section Race
open LeanObjectModelTests.TempRunS (r m₀ m₁ Rm R0 R1 R2 checkT1 checkR landT1 access pInc_single)
open LeanObjectModelTests.EpisodeReplay (C race_disc)
open LeanObjectModelTests.StaleInc (pInc)

theorem ownCheck_needs_hcw :
    ¬ ∀ {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {P : Nat → Prop} {W : List Nat}
      {c p : Nat → Nat} {s s' : RunState} {t a : Nat}, DisciplineS Q P hf W s →
      PendStepX A c p s.g s'.g → s'.g.pend = .staleCheck t a :: s.g.pend → s'.mine = s.mine →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok → DisciplineS Q P hf W s' := fun H =>
  not_tok (s := { r R0 m₀ with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) (s := r Rm m₀) race_disc checkT1 rfl rfl rfl rfl)

/-- The race's state with both tests open, by the branch's `ownCheck`. -/
theorem disc_R1 : DisciplineS C.Q C.P C.hf [] (r R1 m₀) :=
  DisciplineS.ownCheck (A := A)
    (DisciplineS.ownCheck (A := A) (s' := r R0 m₀) race_disc checkT1 rfl rfl rfl rfl rfl)
    checkR rfl rfl rfl rfl rfl

theorem ownLand_needs_hcw :
    ¬ ∀ {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {t a n : Nat} {s s' : RunState}
      {P : Nat → Prop} {W : List Nat}, DisciplineS Q P hf W s →
      CheckedLand A t a n s.g s'.g → CallAccessible hf s a →
      s'.mine = (fun q => s.mine q + if q = a then n else 0) →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok → DisciplineS Q P hf W s' := fun H =>
  not_tok (s := { r R2 m₁ with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) disc_R1 landT1 (access R1)
      (funext fun q => by
        show m₀ q + pInc q = m₀ q + if q = 0x40 then 1 else 0
        rw [pInc_single]; rfl)
      rfl rfl)

end Race

/-! ## `ownStaleSkip`: the stale skip at a released count -/

section Stale
open LeanObjectModelTests.TempRunS (r Qa hfa mz discA accessA pInc_single)
open LeanObjectModelTests.StaleInc (f₀ f₂ pInc)
open LeanObjectModelTests.TempRunS (stale_f)

theorem ownStaleSkip_needs_hcw :
    ¬ ∀ {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {a n : Nat} {s s' : RunState}
      {P : Nat → Prop} {W : List Nat}, DisciplineS Q P hf W s →
      StaleSkip A a n s.g s'.g → CallAccessible hf s a →
      s'.mine = (fun q => s.mine q + if q = a then n else 0) →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok → DisciplineS Q P hf W s' := fun H =>
  not_tok (s := { r f₂ pInc with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) (P := fun _ => False) (W := []) ((DisciplineS.iff_nil rfl).mpr discA) stale_f
      (accessA f₀ mz)
      (funext fun q => by
        show pInc q = mz q + if q = 0x40 then 1 else 0
        rw [pInc_single]; simp [mz, single])
      rfl rfl)

end Stale

/-! ## `ownStepM`: the call's retain of a persistent object -/

section Retain
open LeanObjectModelTests.GcdProv (sN s₀ Q hf t disc retain_env inv₁ heldOf_succ)
open LeanObjectModelTests.GlobalInv (heldOf)

theorem ownStepM_needs_hnw :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {Pw Q₀ : Nat → Prop}
      {c p : Nat → Nat} {s s' : RunState} {W : List Nat},
      OwnStepM A Ψ Q₀ Q hf c p s s' → (∀ a, Q₀ a → Q a) → (∀ a, Q a → ¬ Q₀ a → 0 < hf a) →
      DisciplineS Q Pw hf W s →
      Rely Q₀ hf s.g.V.heap s'.g.V.heap ∧ DisciplineS Q Pw hf W s' ∧ s'.g.Inv ∧
        ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
          RelyCount (hf a) o.1.rc o'.1.rc ∨
            (¬ Q₀ a ∧ LentMark (hf a) o o' ∧ ¬ CountMove o.1.rc o'.1.rc) := fun H =>
  not_tok (s := { sN 1 with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) (Ψ := []) (Q₀ := Q) (Q := Q) (hf := hf) (s := s₀)
      (s' := { sN 1 with callWin := some 0x777 })
      (.prim (retain_env 0 inv₁).envPrim (fun _ _ _ _ _ => rfl) (fun _ => Nat.zero_le _)
        (heldOf_succ 0) (fun x hx => by
          have hx : x = t := by
            rcases hx with hx | hx
            · exact absurd rfl hx
            · exact Classical.byContradiction fun h => by simp [single, h] at hx
          rw [hx]; exact .inr (.root (.inl (by simp [sN, heldOf, List.lookup]))))
        rfl rfl (GState.callIdle_nil rfl))
      (fun _ h => h) (fun _ h h' => absurd h h') disc).2.1

end Retain

/-! ## `ofB`: the race's start with a token -/

section OfB
open LeanObjectModelTests.TempRunS (r m₀ Rm)
open LeanObjectModelTests.EpisodeReplay (C race_disc)

theorem ofB_needs_hcw :
    ¬ ∀ {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState},
      DisciplineB Q P hf s →
      (∀ a o, Q a → s.g.V.heap a = some o → isUnshared o.1.rc = true →
        ¬ AccessibleX hf (s.g.callPark (· ∈ W)) s a ∧ ¬ DelAccess s a) →
      s.ThreadLocalX hf (s.g.callPark (· ∈ W))
        (fun r => ∃ w ∈ s.g.writers, w.dst ∈ W ∧ (PendingOp.writer w).Root r) →
      (∀ w ∈ s.g.writers, w.dst ∈ W → ∀ y, s.g.OpReach (.writer w) y →
        ∀ x, 0 < s.g.L.count (.stale y x) → y ∈ s.g.D) → DisciplineS Q P hf W s := fun H =>
  not_tok (s := { r Rm m₀ with callWin := some 0x777 }) rfl (by decide)
    (H (W := []) (((DisciplineS.iff_nil rfl).mp race_disc).setWin (some 0x777)).toB
      race_disc.ownedX race_disc.threadLocalX (fun _ _ h => absurd h List.not_mem_nil))

end OfB

/-! ## `otherStepP`: another thread's close of its get -/

section Other
open LeanObjectModelTests.IRunBuild (σ₂ σ₃ g₂ QK hfK disc₂ otherClose)

theorem disc₂S : DisciplineS QK (fun _ => False) hfK [] σ₂ := (DisciplineS.iff_nil rfl).mpr disc₂

/-- **`hcw`**: the close with the window token set after it. -/
theorem otherStepP_needs_hcw :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {Pw : Nat → Prop}
      {c p : Nat → Nat} {s s' : RunState} {W : List Nat},
      OtherStepP A Ψ Q Pw hf c p s s' → DisciplineS Q Pw hf W s →
      (∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)) →
      Rely (fun a => Q a ∧ ¬ Pw a) hf s.g.V.heap s'.g.V.heap ∧ DisciplineS Q Pw hf W s' ∧
        ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
          RelyCount (hf a) o.1.rc o'.1.rc := fun H =>
  have h₃ : OtherStepP A [] QK (fun _ => False) hfK _ _ σ₂ { σ₃ with callWin := some 0x777 } :=
    { otherClose with }
  not_tok (s := { σ₃ with callWin := some 0x777 }) rfl (by decide)
    (H h₃ disc₂S (fun _ h => absurd h List.not_mem_nil)).2.1

/-- The state before the close with the call's window token on its
record (`x`, persistent): a state of `DisciplineS`. -/
def σ₂w : RunState := { σ₂ with callWin := some 0x100 }

theorem disc₂w : DisciplineS QK (fun _ => False) hfK [] σ₂w :=
  DisciplineS.ofB ((disc₂ : DisciplineP QK (fun _ => False) hfK σ₂).setWin (some 0x100)).toB
    disc₂S.ownedX disc₂S.threadLocalX (fun _ _ h => absurd h List.not_mem_nil)
    (fun y hy => by
      cases hy
      exact ⟨by decide, fun w b l h => by cases List.mem_singleton.mp h; trivial⟩)
    (fun x w b ch h => by cases List.mem_singleton.mp h)

/-- **`hrec`**: the close erases the window's record. -/
theorem otherStepP_needs_hrec :
    ¬ ∀ {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {Pw : Nat → Prop}
      {c p : Nat → Nat} {s s' : RunState} {W : List Nat},
      OtherStepP A Ψ Q Pw hf c p s s' → DisciplineS Q Pw hf W s →
      (∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w)) →
      Rely (fun a => Q a ∧ ¬ Pw a) hf s.g.V.heap s'.g.V.heap ∧ DisciplineS Q Pw hf W s' ∧
        ∀ a o o', Q a → s.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
          RelyCount (hf a) o.1.rc o'.1.rc := fun H =>
  have h₃ : OtherStepP A [] QK (fun _ => False) hfK _ _ σ₂w { σ₃ with callWin := some 0x100 } :=
    { otherClose with }
  not_tok (s := { σ₃ with callWin := some 0x100 }) rfl (by decide)
    (H h₃ disc₂w (fun _ h => absurd h List.not_mem_nil)).2.1

end Other

/-! ## `ownStart`, `ownWriter`, `writerLand`: the call's writers -/

section Writers
open LeanObjectModelTests.OP3Writers
open LeanObjectModelTests.PendingEdge (R₀)
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check)

theorem ownStart_needs_hnw :
    ¬ ∀ {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {s s' : RunState} {w : EdgeWriter}
      {P : Nat → Prop} {W : List Nat}, DisciplineS Q P hf W s →
      PendStepX A (fun _ => 0) (fun _ => 0) s.g s'.g →
      s'.g.V = s.g.V → s'.g.held = s.g.held → s'.g.L = s.g.L → s'.g.D = s.g.D →
      s'.g.dels = s.g.dels → s'.g.raw = s.g.raw → s'.g.resv = s.g.resv →
      s'.g.marks = s.g.marks → s'.g.pend = .writer w :: s.g.pend →
      ∀ {h : ObjHdr} {cap : Nat}, w.cursor = 0 → w.out = [] →
      s.g.V.heap w.dst = some (h, .array cap []) → h.rc = 1 → w.size ≤ cap →
      w.dst ∉ s.g.D → ¬ s.g.Reserved w.dst → s.g.held w.dst = 1 →
      (∀ z, s.g.L.count (.stale w.dst z) = 0) →
      (∀ x ∈ s.g.L, x.target = w.dst → x.src.isSome ∨ 0 ≤ x.weight) →
      (∀ w' ∈ s.g.writers, w'.dst ≠ w.dst) →
      (∀ src, w.op = .copy src → src ≠ w.dst ∧ src ∉ s.g.D ∧
        (∀ z, s.g.L.count (.stale src z) = 0) ∧
        ∃ hs caps ys, s.g.V.heap src = some (hs, .array caps ys) ∧ ys.length = w.size ∧ hs.rc ≠ 1) →
      s'.mine = (fun q => s.mine q - w.parked q) → (∀ q, w.parked q ≤ s.mine q) →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok → s.g.CallIdle →
      DisciplineS Q P hf (w.dst :: W) s' := fun H =>
  not_tok (s := { sE₁ with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) (s' := { sE₁ with callWin := some 0x777 }) (w := Wf) (h := R₀.1) (cap := 1)
      (discipline_sized_nil.withRd (readerOf lE)) start_f rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (by decide) List.not_mem_nil (GState.not_reserved_nil rfl _) rfl
      (fun _ => rfl) (fun _ h => nomatch h)
      (fun _ h => absurd h (by rw [GState.writers_nil rfl]; exact List.not_mem_nil)) (fun _ h => by cases h)
      (funext fun q => by
        show 0 = mineE q - Wf.parked q
        rw [parkedWf, mineE_eq]; omega)
      (fun q => by
        show Wf.parked q ≤ mineE q
        rw [parkedWf, mineE_eq]; omega)
      rfl rfl (GState.callIdle_nil rfl))

/-! ### The fill of three in the discipline -/

/-- Before the fill's start: the call holds the fresh array and `v`. -/
def sAS : RunState := ⟨gAS, hA0, fun _ => False, fun _ => False, none⟩

theorem hA0_le (q : Nat) : sAS.mine q + 0 ≤ sAS.g.held q := Nat.le_of_eq (Nat.add_zero _)

/-- **The discipline before the fill's start**: nothing in flight, no
object protected, the caller holding nothing. -/
theorem discAS : Discipline (fun _ => False) (fun _ => 0) sAS where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := TempRunS.inv_gAS
  markHeld_le := RunState.markHeld_le_of_nil rfl hA0_le
  committed := RunState.committed_of_nil rfl hA0_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lA 0)
  threadLocal := RunState.threadLocal_of_ofList (lA 0) rfl
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sAS, gAS])
  pendingEdge := .of_nil rfl fun _ _ => by simp [sAS, gAS]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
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

theorem cwEq {W : List Nat} {g g' : GState} (hW : ∀ d, d ∈ W → d = 0x100)
    (hc : g.callW W g' = [0x100]) : (fun d => d ∈ W ∨ d ∈ g.callW W g') = (· = 0x100) :=
  funext fun d => propext (by
    rw [hc]
    constructor
    · rintro (h | h)
      · exact hW d h
      · exact List.mem_singleton.mp h
    · intro h; exact .inr (List.mem_singleton.mpr h))

/-- A step's call writer set, up to equality (the instances agree). -/
theorem ownStepS_cw {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat}
    {s s₁ : RunState} {cw cw' : Nat → Prop} [i : DecidablePred cw] [i' : DecidablePred cw']
    (e : cw' = cw) (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s₁) :
    OwnStepS A Ψ Q₀ Q tid cw' hf c p s s₁ := by
  subst e; rwa [Subsingleton.elim i' i]

/-- One of the fill's own steps keeps the discipline (the branch's
`DisciplineS.ownStepS`), its writer the call's. -/
theorem stepD {W : List Nat} {s s₁ : RunState} {c p : Nat → Nat}
    (hd : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) W s)
    (h : OwnStepS A [] (fun _ => False) (fun _ => False) 1 (· = 0x100) (fun _ => 0) c p s s₁)
    (hW : ∀ d, d ∈ W → d = 0x100) (hc : s.g.callW W s₁.g = [0x100]) :
    DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] s₁ := by
  have h' := ownStepS_cw (cw' := fun d => d ∈ W ∨ d ∈ s.g.callW W s₁.g) (cwEq hW hc) h
  have := hd.ownStepS h' (fun _ h => h) (fun _ h => h.elim)
  rwa [hc] at this

theorem mem100 (d : Nat) (h : d ∈ [0x100]) : d = 0x100 := List.mem_singleton.mp h

theorem discA0 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gA0) :=
  stepD ((DisciplineS.iff_nil rfl).mpr discAS) (own_startA (Ψ := []) (Qm := fun _ => False))
    (fun _ h => absurd h List.not_mem_nil) (by decide)

theorem discA1 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gA1) :=
  stepD discA0 (own_storeA0 (Ψ := []) (Qm := fun _ => False)) mem100 (by decide)

theorem discA2 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gA2) :=
  stepD discA1 (own_storeA1 (Ψ := []) (Qm := fun _ => False)) mem100 (by decide)

theorem discA3 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gA3) :=
  stepD discA2 (own_storeA2 (Ψ := []) (Qm := fun _ => False)) mem100 (by decide)

/-- **A state of `DisciplineS` reached through a real fill**: the test of
`v` open, the writer's two owed slots outstanding. -/
theorem discAC : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gAC) :=
  stepD discA3 (own_checkA (Ψ := []) (Qm := fun _ => False)) mem100 (by decide)

theorem writerLand_needs_hcw :
    ¬ ∀ {A : AddrProfile} {t : Nat} {w : EdgeWriter} {a k : Nat} {Q P : Nat → Prop}
      {hf : Nat → Nat} {s s' : RunState} {W : List Nat}, DisciplineS Q P hf W s →
      WriterLand A t w a k s.g s'.g → s'.mine = s.mine →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok → DisciplineS Q P hf W s' := fun H =>
  not_tok (s := { rA gAL with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) discAC landA rfl rfl rfl)

/-- `callPark` reads its predicate only pointwise. -/
theorem callPark_congr {P P' : Nat → Prop} [DecidablePred P] [DecidablePred P']
    (h : ∀ d, P d ↔ P' d) {g : GState} {q : Nat} : g.callPark P q = g.callPark P' q := by
  unfold GState.callPark
  have : (fun w : EdgeWriter => decide (P w.dst)) = fun w => decide (P' w.dst) :=
    funext fun w => decide_eq_decide.mpr (h _)
  rw [this]

theorem cw01 : (rA gA0).g.callW [0x100] (rA gA1).g = [0x100] := by decide

theorem hP01 (d : Nat) : (d ∈ [0x100] ∨ d ∈ (rA gA0).g.callW [0x100] (rA gA1).g) ↔ d = 0x100 := by
  rw [cw01]; simp

theorem ownWriter_needs_hnw :
    ¬ ∀ {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {s s' : RunState}
      {P : Nat → Prop} {W : List Nat} {c p : Nat → Nat},
      DisciplineS Q P hf W s → PendStepX A c p s.g s'.g →
      (∀ op, s'.g.pend.count op ≠ s.g.pend.count op →
        ∃ w, op = .writer w ∧ (w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g)) →
      (∀ q, c q + s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q ≤
        s.mine q + s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q + p q) →
      s'.mine = (fun q => s.mine q + s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q +
        p q - c q - s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q) →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok → s.g.CallIdle →
      DisciplineS Q P hf (s.g.callW W s'.g) s' := fun H =>
  not_tok (s := { rA gA1 with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) (s := rA gA0) (s' := { rA gA1 with callWin := some 0x777 }) discA0 storeA0
      (own_of (cw := fun d => d ∈ [0x100] ∨ d ∈ (rA gA0).g.callW [0x100] (rA gA1).g) hP01
        fun op hop => by
          simp only [rA, gA0, gA1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hop
          rcases hop with rfl | rfl
          · exact ⟨_, rfl, rfl⟩
          · exact ⟨_, rfl, rfl⟩)
      (fun q => by
        rw [callPark_congr hP01, callPark_congr hP01]
        show (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) + gA1.callPark (· = 0x100) q ≤
          0 + gA0.callPark (· = 0x100) q + 0
        rw [parkA (g := gA1) rfl rfl, parkA (g := gA0) rfl rfl, pkA (.inl rfl), pkA0]
        by_cases a : q = 0x40
        · subst a; decide
        · have : (q == 0x40) = false := beq_false_of_ne a
          simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, a]; split <;> omega)
      (funext fun q => by
        rw [callPark_congr hP01, callPark_congr hP01]
        show 0 = 0 + gA0.callPark (· = 0x100) q + 0 - (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) -
          gA1.callPark (· = 0x100) q
        rw [parkA (g := gA1) rfl rfl, parkA (g := gA0) rfl rfl, pkA (.inl rfl), pkA0]
        by_cases a : q = 0x40
        · subst a; decide
        · have : (q == 0x40) = false := beq_false_of_ne a
          simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, a]; split <;> omega)
      rfl rfl (GState.callIdle_nil rfl))

end Writers

/-! ## `writerSettle`: a fill of three of a single-threaded box

The fill of three (`OP3Writers`, section `Ready`) with `v`
single-threaded at count 1 (the same raw count as the fixture's shared
`-1`), copied with the box's count changed: its start and three stores,
then the writer's two owed slots settled at one increment of 2, the count
to 3 (`WriterSettle`'s `EnvPrim` arm: the count not `SharedLive`; a
shared count would take the `WriterLand` path). The first non-vacuous
`WriterSettle` of the tests. -/

section Settle
open LeanObjectModelTests.OP3Writers (fillO WA0 WA1 WA2 WF₃ hA0 hA0_eq rA parkA pkA0 pkA not_moves own_of)
open LeanObjectModelTests.GlobalInv (heldOf globalCount_of_check)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_writes setRcBytes_at)

def lZ (n : Nat) : List (Nat × Obj) := [(0x40, RelySteps.box 1), (0x100, fillO n)]

/-- After the increment: the box at 3. -/
def lZI : List (Nat × Obj) := [(0x40, RelySteps.box 3), (0x100, fillO 3)]

/-- The bytes after the start (its size word 3 written) with `n` slots stored. -/
def rdZ (n : Nat) : ByteReader := fun x =>
  if 0x118 + 8 * n ≤ x ∧ x < 0x130 then none else readerOf (lZ 3) x

def VZ0 : AllocView := ⟨.ofList (lZ 0), [], [(0x40, 16), (0x100, 48)]⟩


def gZ0 : GState := ⟨VZ0, rdZ 0, hA0, [], [], [], [], [], [], [.writer WA0]⟩
def gZ1 : GState :=
  ⟨{ VZ0 with heap := VZ0.heap.set 0x100 ((fillO 0).1, .array 3 (List.replicate 0 0x40 ++ [0x40])) },
    rdZ 1, fun q => hA0 q - if WA0.movesIn 0x40 && q == 0x40 then 1 else 0, [], [], [], [], [], [],
    [.writer WA1]⟩
def gZ2 : GState :=
  ⟨{ gZ1.V with heap := gZ1.V.heap.set 0x100 ((fillO 0).1, .array 3 (List.replicate 1 0x40 ++ [0x40])) },
    rdZ 2, fun q => gZ1.held q - if WA1.movesIn 0x40 && q == 0x40 then 1 else 0,
    [.edgeInc 0x100 0x40], [], [], [], [], [], [.writer WA2]⟩
def gZ3 : GState :=
  ⟨{ gZ2.V with heap := gZ2.V.heap.set 0x100 ((fillO 0).1, .array 3 (List.replicate 2 0x40 ++ [0x40])) },
    rdZ 3, fun q => gZ2.held q - if WA2.movesIn 0x40 && q == 0x40 then 1 else 0,
    [.edgeInc 0x100 0x40, .edgeInc 0x100 0x40], [], [], [], [], [], [.writer WF₃]⟩

theorem rdZ_frame (n : Nat) :
    WritesOnly (rdZ n) (rdZ (n + 1)) (0x100 + Layout.arrayDataOff + 8 * n) 8 := fun x hx => by
  simp only [Layout.arrayDataOff] at hx
  unfold rdZ
  by_cases h1 : 0x118 + 8 * (n + 1) ≤ x ∧ x < 0x130 <;>
    by_cases h2 : 0x118 + 8 * n ≤ x ∧ x < 0x130 <;> simp only [h1, h2, ↓reduceIte] <;>
    first | rfl | (exfalso; omega)

theorem storeZ0 : PendStepX A (fun q => if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0)
    gZ0 gZ1 :=
  .store (w := WA0) (h := (fillO 0).1) (cap := 3) (xs := List.replicate 0 0x40) (a := 0x40)
    (List.mem_singleton_self _) (by decide) rfl (by decide) (fun _ e => by cases e)
    (fun _ e => by cases e; rfl) (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun _ => by decide) rfl rfl
    (by decide) rfl rfl rfl rfl rfl (by decide) (rdZ_frame 0) (by decide) List.not_mem_nil rfl
    (by decide) (fun h => absurd h (by decide))

theorem storeZ1 : PendStepX A (fun q => if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0)
    gZ1 gZ2 :=
  .store (w := WA1) (h := (fillO 0).1) (cap := 3) (xs := List.replicate 1 0x40) (a := 0x40)
    (List.mem_singleton_self _) (by decide) rfl (by decide) (fun _ e => by cases e)
    (fun _ e => by cases e; rfl) (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun h => absurd h (by decide))
    rfl rfl (by decide) rfl rfl rfl rfl rfl (by decide) (rdZ_frame 1) (by decide) List.not_mem_nil
    rfl (by decide) (fun _ => ⟨0x100, .inl rfl, _, rfl, by decide⟩)

theorem storeZ2 : PendStepX A (fun q => if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0)
    gZ2 gZ3 :=
  .store (w := WA2) (h := (fillO 0).1) (cap := 3) (xs := List.replicate 2 0x40) (a := 0x40)
    (List.mem_singleton_self _) (by decide) rfl (by decide) (fun _ e => by cases e)
    (fun _ e => by cases e; rfl) (fun _ => ⟨List.not_mem_nil, rfl⟩) (fun h => absurd h (by decide))
    rfl rfl (by decide) rfl rfl rfl rfl rfl (by decide) (rdZ_frame 2) (by decide) List.not_mem_nil
    rfl (by decide) (fun _ => ⟨0x100, .inl rfl, _, rfl, by decide⟩)

/-- Before the start: the call holds the fresh empty array (capacity 3,
unmarked, its size word 0) and `v`. -/
def rdZS : ByteReader := fun x => if 0x108 ≤ x ∧ x < 0x110 then readerOf (lZ 0) x else rdZ 0 x

def gZS : GState := ⟨VZ0, rdZS, hA0, [], [], [], [], [], [], []⟩

theorem startZ : PendStepX A (fun _ => 0) (fun _ => 0) gZS gZ0 :=
  .start (w := WA0) (h := (fillO 0).1) (cap := 3) rfl rfl rfl ⟨rdZS, fun _ _ => rfl, by decide⟩ rfl
    (by decide) List.not_mem_nil (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv _ => by cases hv; exact ⟨by decide, List.not_mem_nil, rfl⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun x hx => by
      show rdZ 0 x = rdZS x
      unfold rdZS
      rw [ite_eq_right (by simp only [Layout.offSize, WA0] at hx; omega)])
    (by decide)

theorem parkZS (q : Nat) : gZS.callPark (· = 0x100) q = 0 := by
  simp [GState.callPark, GState.writers, gZS]

/-- **The start, at the fill's exact capacity** (`OwnStepS.writer`'s
`fillCap` used: capacity 3, unmarked): the array's and `v`'s references
parked. -/
theorem own_startZ {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      ⟨gZS, hA0, fun _ => False, fun _ => False, none⟩ (rA gZ0) :=
  .writer startZ (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gZS, gZ0, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + gZ0.callPark (· = 0x100) q ≤ hA0 q + gZS.callPark (· = 0x100) q + 0
      rw [parkA (g := gZ0) rfl rfl, parkZS, pkA0, hA0_eq]; omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ _ _ => by
      obtain rfl : w = WA0 := by simpa [rA, gZ0] using hw
      exact ⟨(fillO 0).1, rfl, rfl⟩)
    (funext fun q => by
      show 0 = hA0 q + gZS.callPark (· = 0x100) q + 0 - 0 - gZ0.callPark (· = 0x100) q
      rw [parkA (g := gZ0) rfl rfl, parkZS, pkA0, hA0_eq]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_storeZ0 {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gZ0) (rA gZ1) :=
  .writer storeZ0 (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gZ0, gZ1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) + gZ1.callPark (· = 0x100) q ≤
        0 + gZ0.callPark (· = 0x100) q + 0
      rw [parkA (g := gZ1) rfl rfl, parkA (g := gZ0) rfl rfl, pkA (.inl rfl), pkA0]
      by_cases a : q = 0x40
      · subst a; decide
      · have : (q == 0x40) = false := beq_false_of_ne a
        simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, a]; split <;> omega)
    (fun _ _ _ h => h)
    (fun w _ hw _ hc _ => by
      obtain rfl : w = WA1 := by simpa [rA, gZ1] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show 0 = 0 + gZ0.callPark (· = 0x100) q + 0 - (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) -
        gZ1.callPark (· = 0x100) q
      rw [parkA (g := gZ1) rfl rfl, parkA (g := gZ0) rfl rfl, pkA (.inl rfl), pkA0]
      by_cases a : q = 0x40
      · subst a; decide
      · have : (q == 0x40) = false := beq_false_of_ne a
        simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, a]; split <;> omega)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨WA0, List.mem_singleton_self _, rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [rA, gZ1, gZ0, LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_storeZ1 {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gZ1) (rA gZ2) :=
  .writer storeZ1 (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gZ1, gZ2, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) + gZ2.callPark (· = 0x100) q ≤
        0 + gZ1.callPark (· = 0x100) q + 0
      rw [parkA (g := gZ2) rfl rfl, parkA (g := gZ1) rfl rfl, pkA (.inr (.inl rfl)), pkA (.inl rfl),
        not_moves (.inl rfl)]
      simp)
    (fun _ _ _ h => h)
    (fun w _ hw _ hc _ => by
      obtain rfl : w = WA2 := by simpa [rA, gZ2] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show 0 = 0 + gZ1.callPark (· = 0x100) q + 0 - (if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) -
        gZ2.callPark (· = 0x100) q
      rw [parkA (g := gZ2) rfl rfl, parkA (g := gZ1) rfl rfl, pkA (.inr (.inl rfl)), pkA (.inl rfl),
        not_moves (.inl rfl)]
      simp)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨WA1, List.mem_singleton_self _, rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [rA, gZ2, gZ1, LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem own_storeZ2 {Ψ : RetPolicy} {Qm : Nat → Prop} :
    OwnStepS A Ψ (fun _ => False) Qm 1 (· = 0x100) (fun _ => 0)
      (fun q => if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) (fun _ => 0) (rA gZ2) (rA gZ3) :=
  .writer storeZ2 (own_of (cw := (· = 0x100)) (fun _ => Iff.rfl) fun op hop => by
      simp only [rA, gZ2, gZ3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show (if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) + gZ3.callPark (· = 0x100) q ≤
        0 + gZ2.callPark (· = 0x100) q + 0
      rw [parkA (g := gZ3) rfl rfl, parkA (g := gZ2) rfl rfl, pkA (.inr (.inr rfl)),
        pkA (.inr (.inl rfl)), not_moves (.inr rfl)]
      simp)
    (fun _ _ _ h => h)
    (fun w _ hw _ hc _ => by
      obtain rfl : w = WF₃ := by simpa [rA, gZ3] using hw
      exact absurd hc (by decide))
    (funext fun q => by
      show 0 = 0 + gZ2.callPark (· = 0x100) q + 0 - (if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) -
        gZ3.callPark (· = 0x100) q
      rw [parkA (g := gZ3) rfl rfl, parkA (g := gZ2) rfl rfl, pkA (.inr (.inr rfl)),
        pkA (.inr (.inl rfl)), not_moves (.inr rfl)]
      simp)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x100
        · subst e
          exact .inr (.inr ⟨WA2, List.mem_singleton_self _, rfl, .root (.inl (by decide))⟩)
        · exact absurd (by simp [rA, gZ3, gZ2, LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ h => h.elim) rfl rfl (GState.callIdle_nil rfl) rfl rfl

/-- After the stores: the box, and the array with its three slots. -/
theorem heapZ3 : gZ3.V.heap = LeanHeap.ofList (lZ 3) := funext fun a => by
  by_cases e : a = 0x100
  · subst e; decide
  · simp [gZ3, gZ2, gZ1, VZ0, LeanHeap.set, LeanHeap.ofList, lZ, List.lookup, e, beq_false_of_ne e]

theorem heldZ3 : gZ3.held = heldOf [(0x100, 1)] := funext fun q => by
  show hA0 q - (if WA0.movesIn 0x40 && q == 0x40 then 1 else 0) -
    (if WA1.movesIn 0x40 && q == 0x40 then 1 else 0) - (if WA2.movesIn 0x40 && q == 0x40 then 1 else 0) =
    heldOf [(0x100, 1)] q
  rw [not_moves (.inl rfl), not_moves (.inr rfl)]
  by_cases a : q = 0x40
  · subst a; decide
  · by_cases b : q = 0x100
    · subst b; decide
    · simp [hA0, heldOf, List.lookup, beq_false_of_ne a, beq_false_of_ne b]

theorem apartZ : gZ3.V.CountApart 0x40 := by
  refine ⟨fun d od hd hne => ?_, fun q hq => by simp [gZ3, gZ2, gZ1, VZ0] at hq, fun b hb hne => ?_⟩
  · rw [heapZ3] at hd
    by_cases e : d = 0x100
    · subst e; exact .inl (by decide)
    · simp [LeanHeap.ofList, lZ, List.lookup, beq_false_of_ne hne, beq_false_of_ne e] at hd
  · have hb' : b ∈ [(0x40, 16), (0x100, 48)] := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · exact absurd rfl hne
    · exact .inl (by decide)

theorem countWordZ : CountWordAt A gZ3.V gZ3.rd 0x40 :=
  ⟨RelySteps.box 1, by rw [heapZ3]; rfl, by decide, by unfold RcRange; decide, by decide,
    by decide, fun _ => apartZ⟩

/-- Before the fill's start. -/
def sZS : RunState := ⟨gZS, hA0, fun _ => False, fun _ => False, none⟩

theorem hZS_le (q : Nat) : sZS.mine q + 0 ≤ sZS.g.held q := Nat.le_of_eq (Nat.add_zero _)

theorem discZS : Discipline (fun _ => False) (fun _ => 0) sZS where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lZ 0) (hl := [(0x40, 1), (0x100, 1)]) (L := []) (by decide),
    fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl hZS_le
  committed := RunState.committed_of_nil rfl hZS_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lZ 0)
  threadLocal := RunState.threadLocal_of_ofList (lZ 0) rfl
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [sZS, gZS])
  pendingEdge := .of_nil rfl fun _ _ => by simp [sZS, gZS]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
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

theorem discZ0 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gZ0) :=
  stepD ((DisciplineS.iff_nil rfl).mpr discZS) (own_startZ (Ψ := []) (Qm := fun _ => False))
    (fun _ h => absurd h List.not_mem_nil) (by decide)

theorem discZ1 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gZ1) :=
  stepD discZ0 (own_storeZ0 (Ψ := []) (Qm := fun _ => False)) mem100 (by decide)

theorem discZ2 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gZ2) :=
  stepD discZ1 (own_storeZ1 (Ψ := []) (Qm := fun _ => False)) mem100 (by decide)

/-- **The stores done**: the writer's slots 1 and 2 owed, `v` single-threaded. -/
theorem discZ3 : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gZ3) :=
  stepD discZ2 (own_storeZ2 (Ψ := []) (Qm := fun _ => False)) mem100 (by decide)

/-- The increment of 2 at the single-threaded count, 1 to 3: the
references the thread's until the writer takes them. -/
def gZI : GState :=
  ⟨{ gZ3.V with heap := gZ3.V.heap.setRc 0x40 (incRefN (RelySteps.box 1).1.rc 2) },
    setRcBytes (rdZ 3) (incRefN (RelySteps.box 1).1.rc 2),
    fun q => gZ3.held q + (if q = 0x40 then 2 else 0) - 0,
    gZ3.L ++ List.replicate (incSkipped (RelySteps.box 1).1.rc 2) (.skippedInc 0x40),
    [], [], [], [], [], gZ3.pend⟩

/-- The slots settled: the references the writer's, both owed entries gone. -/
def gZT : GState :=
  { gZI with held := gZ3.held,
             L := Nat.iterate (fun L : List InFlight => L.erase (.edgeInc 0x100 0x40)) 2 gZI.L,
             pend := gZI.pend.map fun op =>
               if op = .writer WF₃ then .writer { WF₃ with out := WF₃.out.drop 2 } else op }

theorem heapZI : gZI.V.heap = LeanHeap.ofList lZI := funext fun a => by
  show gZ3.V.heap.setRc 0x40 (incRefN (RelySteps.box 1).1.rc 2) a = _
  rw [heapZ3, show incRefN (RelySteps.box 1).1.rc 2 = 3 by decide]
  by_cases e : a = 0x40
  · subst e; simp [LeanHeap.setRc, LeanHeap.ofList, lZ, lZI]; rfl
  · simp [LeanHeap.setRc, LeanHeap.ofList, lZ, lZI, List.lookup, e, beq_false_of_ne e]

theorem heldZI : gZI.held = heldOf [(0x100, 1), (0x40, 2)] := funext fun q => by
  show gZ3.held q + (if q = 0x40 then 2 else 0) - 0 = _
  rw [heldZ3]
  by_cases a : q = 0x40
  · subst a; decide
  · by_cases b : q = 0x100
    · subst b; decide
    · simp [heldOf, List.lookup, a, beq_false_of_ne a, beq_false_of_ne b]

theorem primZ : EnvPrim A (fun _ => 0) (fun q => if q = 0x40 then 2 else 0) gZ3 gZI :=
  ⟨.incRefN (o := RelySteps.box 1) List.not_mem_nil (by rw [heapZ3]; rfl)
      (by unfold RcRange; decide) countWordZ (fun _ _ _ => apartZ) (by decide)
      ⟨RelySteps.box 1, by rw [heapZ3]; rfl, rfl, setRcBytes_writes _ _, setRcBytes_at _ _⟩,
    rfl, rfl,
    ⟨by rw [heapZI, heldZI]
        exact globalCount_of_check (l := lZI) (hl := [(0x100, 1), (0x40, 2)]) (L := gZI.L) (by decide),
      fun _ h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The box is single-threaded, not shared and live. -/
theorem notShared : ¬ gZ3.SharedLive 0x40 := fun ⟨o, ho, _, h2⟩ => by
  rw [heapZ3] at ho
  cases ho
  exact absurd h2 (by decide)

/-- **The writer's owed slots settled** (`WriterSettle`, its `EnvPrim` arm). -/
theorem settleZ : WriterSettle A WF₃ 0x40 2 gZ3 gZT :=
  ⟨⟨by decide,
      (by
        unfold WriterSel
        exact ⟨by decide, by decide, (fun _ e => by cases e), (fun _ e => by cases e; exact ⟨rfl, .inl rfl⟩)⟩),
      by decide, by decide⟩,
    gZI, rfl, .inl ⟨primZ, notShared⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The settling keeps the discipline** (the branch's
`DisciplineS.writerSettle`, its window token kept). -/
theorem discZT : DisciplineS (fun _ => False) (fun _ => False) (fun _ => 0) [0x100] (rA gZT) :=
  DisciplineS.writerSettle (Q₀ := fun _ => False) discZ3 settleZ rfl rfl rfl (fun _ _ h => h.elim)
    (fun _ h => h.elim) rfl

theorem writerSettle_needs_hcw :
    ¬ ∀ {A : AddrProfile} {w : EdgeWriter} {a k : Nat} {Q P : Nat → Prop} {hf : Nat → Nat}
      {s s' : RunState} {Q₀ : Nat → Prop} {W : List Nat}, DisciplineS Q P hf W s →
      WriterSettle A w a k s.g s'.g → s'.mine = s.mine →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      (∀ x o, Q₀ x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x) →
      (∀ a, Q a → ¬ Q₀ a → 0 < hf a) →
      DisciplineS Q P hf W s' := fun H =>
  not_tok (s := { rA gZT with callWin := some 0x777 }) rfl (by decide)
    (H (A := A) (Q₀ := fun _ => False) discZ3 settleZ rfl rfl rfl (fun _ _ h => h.elim)
      (fun _ h => h.elim))

end Settle

/-! ## The equation lemmas -/

section Eqs
open LeanObjectModelTests.GetWindow (τJ cJ)

theorem eq_lift_needs_hcw :
    ¬ ∀ {κ σ : RunState} {K : List InFlight} {t : CallState} {R Rv : List (Nat × Nat)},
      σ.g.V = t.view → σ.g.rd = t.bytes → (∀ q, σ.g.held q = κ.g.held q - κ.mine q + t.held q) →
      σ.g.L = κ.g.L ++ K → σ.g.D = κ.g.D → σ.g.dels = κ.g.dels → σ.g.raw = R → σ.g.resv = Rv →
      σ.g.marks = κ.g.marks → σ.g.pend = κ.g.pend → (∀ q, σ.mine q = t.held q) →
      (∀ b, σ.mineTok b ↔ b ∈ t.raw ++ t.resv) → σ.hfTok = κ.hfTok → σ = κ.liftIn K t R Rv :=
  fun H => by
    have := congrArg RunState.callWin
      (H (κ := τJ) (σ := { τJ.liftIn [] cJ [] [] with callWin := some 0 }) (K := []) (t := cJ)
        (R := []) (Rv := []) rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
        (fun _ => Iff.rfl) rfl)
    cases this

/-- With neither the call nor the other threads stepping, a run is a
stutter. -/
theorem GRun.false_eq {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun _ _ _ _ => False) (fun _ _ _ _ => False) c p s s') : s = s' := by
  induction h with
  | done => rfl
  | own h => exact h.elim
  | env h => exact h.elim

theorem lift_end_needs_hcw :
    ¬ ∀ {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
      {c p : Nat → Nat} {σ₀ σ : RunState}, GRun own env c p σ₀ σ → ∀ {κ : RunState}
      {K : List InFlight} {t : CallState} {R Rv : List (Nat × Nat)},
      σ.g.V = t.view → σ.g.rd = t.bytes → (∀ q, σ.g.held q = κ.g.held q - κ.mine q + t.held q) →
      σ.g.L = κ.g.L ++ K → σ.g.D = κ.g.D → σ.g.dels = κ.g.dels → σ.g.raw = R → σ.g.resv = Rv →
      σ.g.marks = κ.g.marks → σ.g.pend = κ.g.pend → (∀ q, σ.mine q = t.held q) →
      (∀ b, σ.mineTok b ↔ b ∈ t.raw ++ t.resv) → σ.hfTok = κ.hfTok →
      GRun own env c p σ₀ (κ.liftIn K t R Rv) := fun H => by
  have := congrArg RunState.callWin (GRun.false_eq
    (H (.done { τJ.liftIn [] cJ [] [] with callWin := some 0 }) (κ := τJ) (K := []) (t := cJ)
      (R := []) (Rv := []) rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
      (fun _ => Iff.rfl) rfl))
  cases this

/-- **`eq_mk`**: main's text no longer elaborates against the five-field
`RunState`; no completion of its constructor, at any window `cw`, holds. -/
theorem eq_mk_needs_h14 (cw : Option Nat) :
    ¬ ∀ {u : RunState} {V : AllocView} {rd : ByteReader} {held : Nat → Nat}
      {L : List InFlight} {D : List Nat} {dels : List DelRun} {raw resv : List (Nat × Nat)}
      {marks : List Marking} {pend : List PendingOp} {mine : Nat → Nat} {mt hft : Nat × Nat → Prop},
      u.g.V = V → u.g.rd = rd → (∀ q, u.g.held q = held q) → u.g.L = L →
      u.g.D = D → u.g.dels = dels → u.g.raw = raw → u.g.resv = resv →
      u.g.marks = marks → u.g.pend = pend → (∀ q, u.mine q = mine q) →
      u.mineTok = mt → u.hfTok = hft →
      u = ⟨⟨V, rd, held, L, D, dels, raw, resv, marks, pend⟩, mine, mt, hft, cw⟩ := fun H => by
  have := congrArg RunState.callWin
    (H (u := { τJ with callWin := match cw with | none => some 0 | some _ => none })
      rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl)
  cases cw <;> cases this

end Eqs

/-! ## `ApplyIncsEnd`'s window conjunct and `OverEntry.of_incs`

`ApplyIncsEnd` (a proof device) gains `u'.callWin = u.callWin`, which
strengthens `OverEntry.of_incs`'s premise without changing its text. Main's
definition, copied here, is the branch's without that conjunct
(`applyIncsEnd_iff_main`). Main's `of_incs`, over main's definition, is
false (`of_incs_needs_callWin`): `OverEntry` pins the post-state's window
to the entry's. -/

section Incs
open LeanObjectModelTests.GlobalInv (heldOf)

/-- Main's `ApplyIncsEnd` (origin/main, ApplySBatch), verbatim. -/
def ApplyIncsEndMain (ws : List Nat) (u u' : RunState) : Prop :=
  IncEach ws u.g.V u.g.rd u'.g.V u'.g.rd ∧ (∀ q, u'.g.held q = u.g.held q + ws.count q) ∧
  u'.g.L = u.g.L ++ incEachList u.g.V.heap ws ∧ (∀ q, u'.mine q = u.mine q + ws.count q) ∧
  u'.g.D = u.g.D ∧ u'.g.dels = u.g.dels ∧ u'.g.raw = u.g.raw ∧ u'.g.resv = u.g.resv ∧
  u'.g.marks = u.g.marks ∧ u'.g.pend = u.g.pend ∧ u'.mineTok = u.mineTok ∧ u'.hfTok = u.hfTok

/-- **The branch's `ApplyIncsEnd` is main's with the window kept.** -/
theorem applyIncsEnd_iff_main {ws : List Nat} {u u' : RunState} :
    ApplyIncsEnd ws u u' ↔ ApplyIncsEndMain ws u u' ∧ u'.callWin = u.callWin := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **At the window closed at both ends it is main's.** -/
theorem applyIncsEnd_iff_none {ws : List Nat} {u u' : RunState} (hw : u.callWin = none)
    (hw' : u'.callWin = none) : ApplyIncsEnd ws u u' ↔ ApplyIncsEndMain ws u u' := by
  rw [applyIncsEnd_iff_main, hw, hw']; simp

/-- A closure with no fixed arguments at `0x40`, shared (count 2). -/
def cloHdr : ObjHdr := ⟨2, 0, 0, Layout.tagClosure⟩

def gClo : GState :=
  ⟨⟨.ofList [(0x40, (cloHdr, .closure 0x1000 1 []))], [], [(0x40, 16)]⟩, fun _ => none,
    heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

def σClo : RunState := ⟨gClo, heldOf [(0x40, 1)], fun _ => False, fun _ => False, none⟩

/-- The same state, a window token set. -/
def σCloW : RunState := { σClo with callWin := some 0x500 }

/-- **`OverEntry.of_incs` needs `ApplyIncsEnd`'s window conjunct**: main's
statement, over main's definition, fails at `σClo`. With no fixed
arguments there is nothing to increment, so main's `ApplyIncsEnd [] σClo
σCloW` holds, and `OverEntry` asks the post-state's window to be the
entry's, `none`. -/
theorem of_incs_needs_callWin :
    ¬ ∀ {s u : RunState} {f : Nat} {hdr : ObjHdr} {fn ar : Nat}
      {fixed : List Nat} {n : Nat}, s.g.V.heap f = some (hdr, .closure fn ar fixed) →
      hdr.rc ≠ 1 → ApplyIncsEndMain (ObjBody.closure fn ar fixed).refs s u →
      OverEntry s false f hdr fixed n u.g.V u.g.rd u := fun h => by
  have hm : ApplyIncsEndMain (ObjBody.closure 0x1000 1 []).refs σClo σCloW :=
    ⟨IncEach.nil _ _, fun _ => rfl, by simp [σCloW, σClo, ObjBody.refs]; rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, he⟩ := h (s := σClo) (u := σCloW) (f := 0x40) (hdr := cloHdr)
    (fn := 0x1000) (ar := 1) (fixed := []) (n := 0) rfl (by decide) hm
  have := congrArg RunState.callWin he
  simp [σCloW, σClo] at this

end Incs

end LeanObjectModelTests.MainTextWitness
