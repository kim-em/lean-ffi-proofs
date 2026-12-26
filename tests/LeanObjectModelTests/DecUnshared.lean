/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.StaleInc
import LeanObjectModelTests.OP3Writers

/-!
# Tests for the lent sign among other threads' steps (TEMPRUN-UNSHARED)

`LeanObjectModel/DecUnshared.lean`, `DecTraceOn.unshared_sign_env`: its
premises other than the trace, met on one concrete state, and the other
threads' step lemma it rests on (`OtherStepT.unshared_keep`) applied to a
real step that changes the state. Not a full trace (no `DecTraceOn` is
built, DEC-TRACE-WITNESS in STATUS.md): `a` here is a box standing in for
the argument, which `DecEntry` asks to be a big `Nat` (`IsNat`, not a
scalar, of at least `decSplitDigits` limbs). So the test shows the
premises consistent together and `unshared_keep` not vacuous, not that
they hold alongside a trace.
- **The premises hold together** (`premises`): `a` at
  `0x100`, a count-1 box, protected (`Q a`) and held by the caller alone
  (`0 < hf a`, the call holding none); another thread's count-1 box at
  `0x40`; the discipline at no writer of the call's (`DisciplineS … []`,
  `disc`), and the count positive and within `TempSafeRc`.
- **Another thread's retain of its own box is an `OtherStepT` step**
  (`env`, `lean_inc_ref`, `0x40` from 1 to 2), and `unshared_keep` keeps
  `a`'s heap entry across it while the step changes `0x40`'s
  (`env_keeps`).
- **The caller's reference is what keeps it** (`env_moves_unheld`): the
  same step changes `0x40`, unshared at a positive count but held by
  neither the call nor its caller (`hf 0x40 = 0`).
-/

namespace LeanObjectModelTests.DecUnshared

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.GetSplit (Vw rdR countWord_Vw apart_Vw setRc_Vw lw)
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.StaleInc (pInc)
open LeanObjectModelTests.OP3Writers (notPending_nil)

private abbrev A : AddrProfile := .aarch64_va48

/-- The argument `a`, at `0x100`, protected from the other threads. -/
abbrev Q : Nat → Prop := (· = 0x100)
/-- The caller's one reference to `a`. -/
abbrev hf : Nat → Nat := heldOf [(0x100, 1)]

/-- A count-1 box (`RelySteps.box`). -/
abbrev B : Obj := RelySteps.box 1

/-- Before: both boxes at count 1, `0x40` the other thread's, `0x100` the caller's. -/
def g₀ : GState := ⟨Vw 1 B, rdR 1, heldOf [(0x40, 1), (0x100, 1)], [], [], [], [], [], [], []⟩

/-- After the other thread's retain of `0x40`: its count 2. The ledger is
empty (`incSkipped 1 1 = 0`), spelled as `PrimX.incRefN` appends it so
that the step's ledger matches by `rfl`. -/
def g₁ : GState :=
  ⟨Vw 2 B, setRcBytes (rdR 1) 2, heldOf [(0x40, 2), (0x100, 1)],
    List.replicate (incSkipped 1 1) (.skippedInc 0x40), [], [], [], [], [], []⟩

def s₀ : RunState := ⟨g₀, fun _ => 0, fun _ => False, fun _ => False, none⟩
def s₁ : RunState := ⟨g₁, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem box_extent : B.extent = 16 := by decide

theorem held_le (q : Nat) : s₀.mine q + hf q ≤ s₀.g.held q := by
  by_cases e : q = 0x100
  · subst e; decide
  · simp [s₀, hf, heldOf, List.lookup, beq_false_of_ne e]

/-! ## The discipline -/

theorem callAcc : CallAccessible hf s₀ 0x100 := .root (.inl (by decide))
theorem tl : s₀.ThreadLocal hf := RunState.threadLocal_of_ofList (lw 1 B)

theorem held_le₀ (q : Nat) : (fun _ => 0) q + s₀.mine q + hf q ≤ s₀.g.held q := by
  have := held_le q; show 0 + s₀.mine q + hf q ≤ s₀.g.held q; omega

/-- **The discipline at the entry**: `a` unshared and reached by the call's
caller alone; the other thread's box shared by no reference of the call's. -/
theorem disc₀ : Discipline Q hf s₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv (Vw 1 B) (heldOf [(0x40, 1), (0x100, 1)]) [] [] from
    ⟨globalCount_of_check (l := lw 1 B) (hl := [(0x40, 1), (0x100, 1)]) (by decide),
      fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_le
  committed := RunState.committed_of_nil rfl held_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lw 1 B)
  threadLocal := tl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  owned a o ha ho hu := by subst ha; exact tl _ o callAcc ho hu
  staleSource _ _ h := absurd h (by simp [s₀, g₀])
  pendingEdge := .of_nil (by simp [s₀, g₀]) fun _ _ => by simp [s₀, g₀]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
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

theorem disc : DisciplineS Q (fun _ => False) hf [] s₀ := (DisciplineS.iff_nil rfl).mpr disc₀

/-- **`unshared_sign_env`'s premises but the trace, met together.** -/
theorem premises : DisciplineS Q (fun _ => False) hf [] s₀ ∧ 0 < hf 0x100 ∧
    s₀.g.V.heap 0x100 = some B ∧ 0 < B.1.rc ∧ TempSafeRc B.1.rc :=
  ⟨disc, by decide, rfl, by decide, by decide⟩

/-! ## The other thread's retain -/

theorem inc : IncRefN 0x40 1 g₀.V g₀.rd (.ok (g₁.V, g₁.rd)) :=
  ⟨B, rfl, by
      show Vw 2 B = { Vw 1 B with heap := (Vw 1 B).heap.setRc 0x40 (incRefN B.1.rc 1) }
      rw [show incRefN B.1.rc 1 = 2 by decide, setRc_Vw]; rfl,
    setRcBytes_writes _ _, by
      show BytesAt _ 0x40 (rcBytes (incRefN B.1.rc 1))
      rw [show incRefN B.1.rc 1 = 2 by decide]; exact setRcBytes_at _ _⟩

theorem held_inc (q : Nat) :
    heldOf [(0x40, 2), (0x100, 1)] q = heldOf [(0x40, 1), (0x100, 1)] q + pInc q - (fun _ => 0) q := by
  by_cases e : q = 0x40
  · subst e; decide
  by_cases e' : q = 0x100
  · subst e'; decide
  · simp [heldOf, List.lookup, pInc, e, beq_false_of_ne e, beq_false_of_ne e']

theorem prim : EnvPrimX A (fun _ => 0) pInc g₀ g₁ :=
  ⟨.incRefN (o := B) List.not_mem_nil rfl (by unfold RcRange; decide)
      (countWord_Vw _ _ box_extent (by unfold RcRange; decide))
      (fun _ _ _ => apart_Vw _ _ box_extent) (by decide) (.inr (by decide)) inc,
    funext held_inc, rfl,
    ⟨globalCount_of_check (l := lw 2 B) (hl := [(0x40, 2), (0x100, 1)])
      (L := List.replicate (incSkipped 1 1) (.skippedInc 0x40)) (by decide), fun _ h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl⟩

theorem heap_other {x : Nat} (e : x ≠ 0x40) : g₁.V.heap x = g₀.V.heap x := by
  have hb : (x == 0x40) = false := beq_false_of_ne e
  simp [g₀, g₁, Vw, lw, LeanHeap.ofList, List.lookup, hb]

/-- What the retain changes is `0x40`: its heap entry and its count word. -/
theorem changed_40 {x : Nat} (h : g₀.Changed g₁ x) : x = 0x40 := by
  refine Classical.byContradiction fun e => ?_
  rcases h with h | h
  · exact h (heap_other e)
  · exact e (GState.ByteChanged.eq_of_writes (setRcBytes_writes _ _) (fun z o hz hne => by
      by_cases e1 : z = 0x100
      · subst e1; exact .inl (by omega)
      · simp [g₀, Vw, lw, LeanHeap.ofList, List.lookup, beq_false_of_ne hne, beq_false_of_ne e1] at hz) h)

theorem refs_g₁ {x : Nat} {o' : Obj} (h : g₁.V.heap x = some o') (q : Nat) : o'.2.refs.count q = 0 := by
  by_cases e : x = 0x40
  · subst e; cases h; rw [show (RelySteps.box 2).2.refs = [] by decide]; rfl
  · rw [heap_other e] at h
    by_cases e1 : x = 0x100
    · subst e1; cases h; rw [show B.2.refs = [] by decide]; rfl
    · simp [g₀, Vw, lw, LeanHeap.ofList, List.lookup, beq_false_of_ne e, beq_false_of_ne e1] at h

/-- **Another thread's retain of its own box is an `OtherStepT` step.** -/
theorem env : OtherStepT A [] Q (fun _ => False) 1 (· ∈ ([] : List Nat)) hf (fun _ => 0) pInc s₀ s₁ where
  step := .prim prim
  notCall := RunState.notCall_of_nil rfl rfl held_le₀
  notPending := notPending_nil rfl rfl rfl held_le₀
  mine_eq := rfl
  access x hx := by
    have e : x = 0x40 := by
      rcases hx with hx | hx
      · exact changed_40 hx
      · by_cases e : x = 0x40
        · exact e
        · simp [pInc, e] at hx
    subst e; exact .inr (.inl (.root (.inl (by decide))))
  stores x o' y hx hlt := by
    change g₁.V.heap x = some o' at hx
    rw [refs_g₁ hx] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  notHeld x _ _ _ hch := by rw [changed_40 hch]; decide
  visibleGain x o o' y _ ho' hlt _ _ := by
    rw [refs_g₁ (x := x) ho'] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  mineTok_eq := rfl
  hfTok_eq := rfl
  tokens _ h := by rcases h with h | h <;> exact h.elim
  staleRule _ _ _ _ hne := absurd (by simp [s₀, s₁, g₀, g₁, show incSkipped 1 1 = 0 by decide]) hne
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  newReserved _ h := absurd h (GState.not_reserved_nil rfl _)
  writerFrame _ hw _ := by simp [GState.writers, s₀, g₀] at hw
  callMarks := rfl
  pend_eq := .inl rfl
  pendFrame := GState.PendKept.of_nil rfl
  callChecks _ := rfl
  callWriters _ _ := rfl
  checkAccess _ _ h := absurd h (Nat.lt_irrefl _)
  callWin := rfl
  callWinRec _ _ _ _ := rfl
  noCallLoan _ _ := rfl

/-- **`unshared_keep` across the real step**: `a`'s heap entry kept, while
the step changes the state (the other thread's box's count). -/
theorem env_keeps : s₁.g.V.heap 0x100 = s₀.g.V.heap 0x100 ∧ s₁ ≠ s₀ :=
  ⟨OtherStepT.unshared_keep (a := 0x100) env (by decide) (o := B) rfl (by decide),
    fun h => absurd (congrArg (fun s : RunState => s.g.V.heap 0x40) h) (by decide)⟩

/-- **Without the caller's reference the conclusion fails**: `0x40`, unshared
at a positive count with `hf 0x40 = 0`, is changed by the same step. -/
theorem env_moves_unheld : hf 0x40 = 0 ∧ 0 < (s₀.g.V.heap 0x40).elim 0 (·.1.rc) ∧
    s₁.g.V.heap 0x40 ≠ s₀.g.V.heap 0x40 :=
  ⟨by decide, by decide, by decide⟩

end LeanObjectModelTests.DecUnshared
