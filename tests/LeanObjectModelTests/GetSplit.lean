/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.GetWindow

/-!
# A get window's increment split at its sticky test (OPSPLIT 2)

`lean_st_ref_get`'s `lean_inc_ref(w)` of the word it saves is a relaxed
test then an atomic add. A window's increment is three steps:
`PendStep.getCheck` (the test passed, `open → checked`, one `incPending`
entry), `PendStep.getCommit` (the add, `checked → incd`, the entry spent)
and `PendStep.getSkip` (the test found the count frozen, `open → incd`,
one `skippedInc` entry); `PendStep.getInc` keeps the whole increment at
the current count.

- **The only reference, at `-1`** (Codex's P1): a persistent ref `x`
  holding the box `w`, whose one reference is `x`'s slot, read by a getter
  through `x`'s address (`Lender.persistent []`). The get opens, checks
  and commits (`open₁`, `check₁`, `commit₁`), the records well formed
  (`pendWF₃`) and the global invariant holding throughout (`inv₀` to
  `inv₃`). A checked window parks only the saved word
  (`PendingOp.parked`): parking 2 there fails `OtherStepP.notPending`
  at the commit (`old_parking_fails`), the split passes it
  (`commit_notPending`), and the old credit (`min (p q) …`) fails it
  (`old_credit_fails`).
- **`GState.PendingWF.acquire_of_pending`'s forced change**: at the
  checked state the ledger has an `incPending` entry of `w` and no
  acquisition record is in flight (`acquire_of_pending_needs_window`).
- **A stale skip** (RELAXRF, main's ruling (ii)): `w` at
  `LEAN_RC_STICKY` with one release in flight; the window opens, the
  release commits to `LEAN_RC_STICKY + 1`, and the window's test, which
  read the frozen count, skips (`openS`, `relS`, `skipS`). The skip's
  `skippedInc` is of a count above `LEAN_RC_STICKY`
  (`skip_not_untracked`: the old ledger conjunct `SkipsUntracked` fails),
  bounded with its releases in flight (`skip_bounded`, `GState.SkipsBounded`),
  and `LedgerWF` holds at every state (`ledgerWF_S`).
- **A stale check** (two windows on `w`, at `LEAN_RC_STICKY + 1`): both
  check, the second commits to `LEAN_RC_STICKY`, and the first commits
  at that frozen count to `LEAN_RC_STICKY - 1` (`checkA`, `checkB`,
  `commitB`, `commitA`). `getCommit`'s guard `LEAN_RC_STUCK_ST < rc - 1`
  decides: it holds at the frozen count and fails at a stuck one
  (`commit_guard_stuck`). The frozen bound (`frozenBound_T`), the
  undercount bound (`ledgerWF_T`), `GState.KeepsBound` and
  `GState.KeepsSum` hold across the commit (`keeps_T`).
-/

namespace LeanObjectModelTests.GetSplit

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.GetWindow (gPHdr)

private abbrev A : AddrProfile := .aarch64_va48

/-- The bytes: the box's `m_rc` at `rc`, nothing else read. -/
def rdR (rc : Int) : ByteReader := setRcBytes (fun _ => none) rc

theorem rdR_none {x : Nat} (rc : Int) (h : ¬ (0x40 ≤ x ∧ x < 0x44)) : rdR rc x = none := by
  simp [rdR, setRcBytes, h]

/-- No object is encoded at `0x100` (its bytes are not read). -/
theorem not_objAt_x (rc : Int) (o : Obj) : ¬ ObjAt A (rdR rc) 0x100 o := fun h => by
  have := h.2.2.1 0 (by simp [hdrBytes_length])
  rw [rdR_none rc (by omega)] at this
  cases this

/-! ## The only reference, at `-1` (P1) -/

/-- `x` holding the box. -/
def gx : Obj := (gPHdr, .sealed .ref 16 [0x40])

/-- `x` with its slot taken by the window. -/
def gx0 : Obj := (gPHdr, .sealed .ref 16 [0])

def lw (rc : Int) (o : Obj) : List (Nat × Obj) := [(0x40, RelySteps.box rc), (0x100, o)]

def Vw (rc : Int) (o : Obj) : AllocView := ⟨.ofList (lw rc o), [], [(0x40, 16), (0x100, 16)]⟩

theorem setRc_Vw (rc rc' : Int) (o : Obj) :
    (Vw rc o).heap.setRc 0x40 rc' = (Vw rc' o).heap := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, Vw, lw, LeanHeap.ofList, List.lookup]; rfl
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, Vw, lw, LeanHeap.ofList, h, List.lookup, hb]

theorem set_Vw (rc : Int) (o o' : Obj) : (Vw rc o).heap.set 0x100 o' = (Vw rc o').heap := by
  funext a
  by_cases h : a = 0x100
  · subst h; simp [LeanHeap.set, Vw, lw, LeanHeap.ofList, List.lookup]
  · have hb : (a == 0x100) = false := beq_false_of_ne h
    simp [LeanHeap.set, Vw, lw, LeanHeap.ofList, h, List.lookup, hb]

theorem apart_Vw (rc : Int) (o : Obj) (ho : o.extent = 16) : (Vw rc o).CountApart 0x40 := by
  refine ⟨fun d od hd hne => ?_, fun q hq => by simp [Vw] at hq, fun b hb hne => ?_⟩
  · by_cases e : d = 0x100
    · subst e
      have : od = o := by simpa [Vw, lw, LeanHeap.ofList, List.lookup] using hd.symm
      subst this; omega
    · have hb1 : (d == 0x40) = false := beq_false_of_ne hne
      have hb2 : (d == 0x100) = false := beq_false_of_ne e
      simp [Vw, lw, LeanHeap.ofList, List.lookup, hb1, hb2] at hd
  · simp only [Vw, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact .inl (by decide)

theorem countWord_Vw {rd : ByteReader} (rc : Int) (o : Obj) (ho : o.extent = 16) (hr : RcRange rc) :
    CountWordAt A (Vw rc o) (setRcBytes rd rc) 0x40 :=
  ⟨RelySteps.box rc, rfl, by decide, hr, setRcBytes_at _ rc,
    show Layout.hdrSize ≤ (RelySteps.box 0).extent by decide, fun _ => apart_Vw rc o ho⟩

theorem gx_extent : gx.extent = 16 := by decide
theorem gx0_extent : gx0.extent = 16 := by decide

/-- Before the get: the getter holds nothing; the box's one reference is
`x`'s slot. -/
def g₀ : GState := ⟨Vw (-1) gx, rdR (-1), heldOf [], [], [], [], [], [], [], []⟩

/-- The window open on `x`, `x` its own lender, the slot's reference
handed to the getter and parked. -/
def g₁ : GState :=
  ⟨Vw (-1) gx0, rdR (-1), heldOf [(0x40, 1)], [], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.persistent [])]⟩

/-- The test passed: the getter's new reference held, its increment
pending. -/
def g₂ : GState :=
  ⟨Vw (-1) gx0, rdR (-1), heldOf [(0x40, 2)], [.incPending 0x40], [], [], [], [], [],
    [.refGet 0x100 0x40 .checked (.persistent [])]⟩

/-- The add committed: the count at `-2`. -/
def g₃ : GState :=
  ⟨Vw (-2) gx0, setRcBytes (rdR (-1)) (-2), heldOf [(0x40, 2)], [], [], [], [], [], [],
    [.refGet 0x100 0x40 .incd (.persistent [])]⟩

theorem inv₀ : GlobalCount g₀.V.heap g₀.held g₀.L g₀.D :=
  globalCount_of_check (l := lw (-1) gx) (hl := []) (by decide)
theorem inv₁ : GlobalCount g₁.V.heap g₁.held g₁.L g₁.D :=
  globalCount_of_check (l := lw (-1) gx0) (hl := [(0x40, 1)]) (by decide)
theorem inv₂ : GlobalCount g₂.V.heap g₂.held g₂.L g₂.D :=
  globalCount_of_check (l := lw (-1) gx0) (hl := [(0x40, 2)]) (by decide)
theorem inv₃ : GlobalCount g₃.V.heap g₃.held g₃.L g₃.D :=
  globalCount_of_check (l := lw (-2) gx0) (hl := [(0x40, 2)]) (by decide)

theorem held_add (hl : List (Nat × Nat)) (hl' : List (Nat × Nat))
    (h : ∀ q, heldOf hl' q = heldOf hl q + if q = 0x40 then 1 else 0) :
    heldOf hl' = fun q => heldOf hl q + if q = 0x40 then 1 else 0 := funext h

theorem held_g₁ (q : Nat) :
    heldOf [(0x40, 1)] q = heldOf [] q + if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, e, beq_false_of_ne e]

theorem held_g₂ (q : Nat) : heldOf [(0x40, 2)] q = heldOf [(0x40, 1)] q + if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, e, beq_false_of_ne e]

/-- **The opening** (`getOpen`), `x` its own lender. -/
theorem open₁ :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) g₀ g₁ := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inr ⟨rfl, gx, rfl, rfl⟩, (fun _ h => by cases h),
      List.not_mem_nil⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) ?_ (funext held_g₁) rfl rfl rfl rfl
    rfl rfl rfl (fun _ _ => rfl) (fun h => absurd h (not_objAt_x _ _))
  show Vw (-1) gx0 = { Vw (-1) gx with heap := (Vw (-1) gx).heap.set 0x100 gx0 }
  rw [set_Vw]; rfl

/-- **The test passes** (`getCheck`) at `-1`, above `LEAN_RC_STUCK_ST`. -/
theorem check₁ : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) g₁ g₂ :=
  .getCheck (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box (-1)) (List.mem_singleton_self _)
    (by decide) List.not_mem_nil rfl (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide))
    (by decide) (by decide) rfl rfl (funext held_g₂) rfl rfl rfl rfl rfl rfl rfl

/-- **The add commits** (`getCommit`), from `-1` to `-2`. -/
theorem commit₁ : PendStep A (fun _ => 0) (fun _ => 0) g₂ g₃ :=
  .getCommit (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box (-1)) (L₀ := [])
    (List.mem_singleton_self _) (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx0_extent)
    ⟨RelySteps.box (-1), rfl, by
        show Vw (-2) gx0 = { Vw (-1) gx0 with heap := (Vw (-1) gx0).heap.setRc 0x40 ((RelySteps.box (-1)).1.rc - 1) }
        rw [show (RelySteps.box (-1)).1.rc - 1 = -2 by decide, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl rfl

theorem pendWF₁ : g₁.PendingWF :=
  open₁.pendWF (GState.PendingWF.nil rfl fun _ => rfl) fun x v l' h _ => by
    simp only [g₁, g₀, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact ⟨RelySteps.box (-1), rfl, by decide⟩

theorem pendWF₂ : g₂.PendingWF :=
  check₁.pendWF pendWF₁ fun _ _ _ h _ => by simp [g₂, g₁] at h

theorem pendWF₃ : g₃.PendingWF :=
  commit₁.pendWF pendWF₂ fun _ _ _ h _ => by simp [g₃, g₂] at h

/-- `OtherStepP.notPending` at `q`, for a step consuming nothing of the
call or the caller (`mine` and `hf` zero), over a parking rule (`ph`:
`GState.pendHeld`, `wh`: `GState.winHeld`, or the rejected one below). -/
def NotPendingAt (c p : Nat → Nat) (ph wh : GState → Nat → Nat) (s s' : GState) (q : Nat) : Prop :=
  c q + s'.markHeld q + ph s' q + s.L.count (.incPending q) ≤
    s.held q + min (p q + (s.L.count (.incPending q) - s'.L.count (.incPending q))) (wh s' q - wh s q)

/-- The same with the credit before OPSPLIT 2, `min (p q) (winHeld' - winHeld)`. -/
def NotPendingOld (c p : Nat → Nat) (s s' : GState) (q : Nat) : Prop :=
  c q + s'.markHeld q + s'.pendHeld q + s.L.count (.incPending q) ≤
    s.held q + min (p q) (s'.winHeld q - s.winHeld q)

/-- The rejected parking rule: a checked window parking 2 of its word, as
an `incd` one does. -/
def oldWinParked : PendingOp → Nat → Nat
  | .refGet _ w ph _ => fun q => if q = w ∧ ¬ IsScalar w then (if ph = .open then 1 else 2) else 0
  | _ => fun _ => 0

def oldPendHeld (g : GState) (q : Nat) : Nat :=
  (g.pend.map fun op => match op with
    | .refGet _ _ _ l => l.parkedAt q + oldWinParked op q
    | op => op.parked q).sum

def oldWinHeld (g : GState) (q : Nat) : Nat := (g.pend.map fun op => oldWinParked op q).sum

/-- **The split passes `notPending` at the commit**: the commit's spent
`incPending` entry is credited as the reference it parks. -/
theorem commit_notPending : NotPendingAt (fun _ => 0) (fun _ => 0) GState.pendHeld GState.winHeld g₂ g₃ 0x40 := by
  unfold NotPendingAt; decide

/-- And at the check. -/
theorem check_notPending :
    NotPendingAt (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) GState.pendHeld GState.winHeld g₁ g₂ 0x40 := by
  unfold NotPendingAt; decide

/-- **Parking 2 at a checked window fails it at the commit** (Codex's P1):
the commit adds nothing to the window's parking, so the spent entry gets
no credit, `3 ≤ 2`. -/
theorem old_parking_fails :
    ¬ NotPendingAt (fun _ => 0) (fun _ => 0) oldPendHeld oldWinHeld g₂ g₃ 0x40 := by
  unfold NotPendingAt; decide

/-- **The old credit fails it at the commit** (`OtherStepP.notPending`'s
forced change): `p` is zero at a commit, `3 ≤ 2`. -/
theorem old_credit_fails : ¬ NotPendingOld (fun _ => 0) (fun _ => 0) g₂ g₃ 0x40 := by
  unfold NotPendingOld; decide

/-- **`PendStep.winHeld_up`'s and `EnvStepP.winCredit`'s forced change**:
the commit raises the window's parking and lowers the pending count. -/
theorem winHeld_up_needs_le :
    g₂.winHeld 0x40 < g₃.winHeld 0x40 ∧ g₃.L.count (.incPending 0x40) ≠ g₂.L.count (.incPending 0x40) := by
  decide

/-- **`GState.PendingWF.acquire_of_pending`'s forced change**: at the
checked state the records are well formed and an increment of `w` is
pending, but no acquisition record is in flight; the checked window is. -/
theorem acquire_of_pending_needs_window :
    g₂.PendingWF ∧ 0 < g₂.L.count (.incPending 0x40) ∧
      (¬ ∃ n l, PendingOp.acquire 0x40 n l ∈ g₂.pend) ∧
      PendingOp.refGet 0x100 0x40 .checked (.persistent []) ∈ g₂.pend :=
  ⟨pendWF₂, by decide, fun ⟨_, _, h⟩ => by simp [g₂] at h, List.mem_singleton_self _⟩

/-! ## A stale skip (RELAXRF, main's ruling (ii))

The box `w` at `LEAN_RC_STICKY`, frozen, one release of it in flight (its
test passed above `LEAN_RC_STICKY_DROP`, before increments froze the
count). A get on `x` opens its window (`openS`); the release commits,
raising the count to `LEAN_RC_STICKY + 1` (`relS`); the window's
`lean_inc_ref`, whose relaxed test read the frozen count before the
commit, skips (`skipS`). -/

def S : Int := Layout.rcSticky

def k₀ : GState := ⟨Vw S gx, rdR S, heldOf [(0x40, 1)], [], [], [], [], [], [], [.release 0 0x40]⟩

def k₁ : GState :=
  ⟨Vw S gx0, rdR S, heldOf [(0x40, 2)], [], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.persistent []), .release 0 0x40]⟩

def k₂ : GState :=
  ⟨Vw (S + 1) gx0, setRcBytes (rdR S) (S + 1), heldOf [(0x40, 1)], [], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.persistent [])]⟩

def k₃ : GState :=
  ⟨Vw (S + 1) gx0, setRcBytes (rdR S) (S + 1), heldOf [(0x40, 2)], [.skippedInc 0x40], [], [], [], [],
    [], [.refGet 0x100 0x40 .incd (.persistent [])]⟩

theorem held_k₁ (q : Nat) :
    heldOf [(0x40, 2)] q = heldOf [(0x40, 1)] q + if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, e, beq_false_of_ne e]

theorem held_k₂ (q : Nat) : heldOf [(0x40, 1)] q = heldOf [(0x40, 2)] q - if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [heldOf, List.lookup, e, beq_false_of_ne e]

theorem openS :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) k₀ k₁ := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inr ⟨rfl, gx, rfl, rfl⟩, (fun _ h => by cases h),
      List.not_mem_nil⟩
    (fun _ h => by simp [k₀] at h; subst h; rfl) (fun _ h => by simp [k₀] at h; subst h; simp [PendingOp.nodes])
    (fun _ => rfl) ?_ (funext held_k₁) rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (fun h => absurd h (not_objAt_x _ _))
  show Vw S gx0 = { Vw S gx with heap := (Vw S gx).heap.set 0x100 gx0 }
  rw [set_Vw]; rfl

/-- **The release commits** (`relCommit`), from `LEAN_RC_STICKY` to one
above it: a frozen count raised. -/
theorem relS : PendStep A (fun q => if q = 0x40 then 1 else 0) (fun _ => 0) k₁ k₂ :=
  .relCommit (t := 0) (a := 0x40) (o := RelySteps.box S) (by simp [k₁]) (by decide) List.not_mem_nil rfl
    (by decide) (by decide) (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide))
    (apart_Vw _ _ gx0_extent)
    ⟨RelySteps.box S, rfl, by
        show Vw (S + 1) gx0 = { Vw S gx0 with heap := (Vw S gx0).heap.setRc 0x40 ((RelySteps.box S).1.rc + 1) }
        rw [show (RelySteps.box S).1.rc + 1 = S + 1 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (funext held_k₂) rfl rfl rfl rfl rfl rfl (by decide)

/-- **The stale skip** (`getSkip`): at `LEAN_RC_STICKY + 1`, the count
with its releases in flight (none) at most `LEAN_RC_STICKY_DROP`. -/
theorem skipS : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) k₂ k₃ :=
  .getSkip (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box (S + 1))
    (List.mem_singleton_self _) (by decide) List.not_mem_nil rfl (by decide) (by decide) rfl rfl
    (funext held_g₂) rfl rfl rfl rfl rfl rfl rfl

/-- **The skip is of a count above `LEAN_RC_STICKY`**: the ledger conjunct
before OPSPLIT 2 (`SkipsUntracked`, `PendStep.ledger`'s and
`EnvStepP.ledger`'s last) fails for it, its forced weakening. -/
theorem skip_not_untracked : ¬ SkipsUntracked k₂.L k₃.L k₃.V.heap := fun h => by
  have := h 0x40 (RelySteps.box (S + 1)) (by decide) rfl
  revert this; decide

/-- The new conjunct holds (`PendStep.ledger`), and the count with its
releases in flight is at most `LEAN_RC_STICKY_DROP` after the skip. -/
theorem skip_bounded : k₂.SkipsBounded k₃ ∧
    ∃ o, k₃.V.heap 0x40 = some o ∧ o.1.rc + k₃.pendRel 0x40 ≤ Layout.rcStickyDrop :=
  ⟨skipS.ledger.2.2, RelySteps.box (S + 1), rfl, by decide⟩

/-- **`LedgerWF` holds at every state of the run**: only the box is ever
undercounted, after the skip, at `LEAN_RC_STICKY + 1` with no release in
flight. -/
theorem ledgerWF_S : k₀.LedgerWF ∧ k₁.LedgerWF ∧ k₂.LedgerWF ∧ k₃.LedgerWF := by
  refine ⟨GState.ledgerWF_of_clean, GState.ledgerWF_of_clean, GState.ledgerWF_of_clean,
    ⟨fun a o ho hu => ?_, fun _ _ h => by simp [k₃] at h⟩⟩
  have ha : a = 0x40 := by
    rcases hu with hx | ⟨d, -, hx⟩ <;> simp [k₃] at hx; exact hx
  subst ha; cases ho; exact .inr (by decide)

/-! ## A stale check: two windows, both checked at `LEAN_RC_STICKY + 1`

Two gets saving the same box `w`, on `x` and `x₂` (`0x200`), at
`LEAN_RC_STICKY + 1`, with an earlier skip of `w` on the ledger (so `w`
is undercounted throughout). Both tests pass (`checkA`, `checkB`); the
second's add brings the count to `LEAN_RC_STICKY` (`commitB`); the first's
test read a value above the frozen band that is now stale, and its add
lands at the frozen count, bringing it to `LEAN_RC_STICKY - 1` (`commitA`).
`getCommit`'s guard decides whether the add applies; it fails at a stuck
count (`commit_guard_stuck`). -/

def wA (ph : WinPhase) : PendingOp := .refGet 0x100 0x40 ph (.persistent [])
def wB (ph : WinPhase) : PendingOp := .refGet 0x200 0x40 ph (.persistent [])

def t₀ : GState :=
  ⟨Vw (S + 1) gx0, rdR (S + 1), heldOf [(0x40, 2)], [.skippedInc 0x40], [], [], [], [], [],
    [wA .open, wB .open]⟩
def t₁ : GState :=
  ⟨Vw (S + 1) gx0, rdR (S + 1), heldOf [(0x40, 3)], [.skippedInc 0x40, .incPending 0x40], [], [], [],
    [], [], [wA .checked, wB .open]⟩
def t₂ : GState :=
  ⟨Vw (S + 1) gx0, rdR (S + 1), heldOf [(0x40, 4)],
    [.skippedInc 0x40, .incPending 0x40, .incPending 0x40], [], [], [], [], [], [wA .checked, wB .checked]⟩
def t₃ : GState :=
  ⟨Vw S gx0, setRcBytes (rdR (S + 1)) S, heldOf [(0x40, 4)], [.skippedInc 0x40, .incPending 0x40], [],
    [], [], [], [], [wA .checked, wB .incd]⟩
def t₄ : GState :=
  ⟨Vw (S - 1) gx0, setRcBytes (setRcBytes (rdR (S + 1)) S) (S - 1), heldOf [(0x40, 4)],
    [.skippedInc 0x40], [], [], [], [], [], [wA .incd, wB .incd]⟩

theorem held_up (n : Nat) (q : Nat) :
    heldOf [(0x40, n + 1)] q = heldOf [(0x40, n)] q + if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; simp [heldOf, List.lookup]
  · simp [heldOf, List.lookup, e, beq_false_of_ne e]

theorem checkA : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) t₀ t₁ :=
  .getCheck (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box (S + 1)) (by simp [t₀, wA])
    (by decide) List.not_mem_nil rfl (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide))
    (by decide) (by decide) rfl rfl (funext (held_up 2)) rfl rfl rfl rfl rfl rfl (by decide)

theorem checkB : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) t₁ t₂ :=
  .getCheck (x := 0x200) (w := 0x40) (l := .persistent []) (o := RelySteps.box (S + 1)) (by simp [t₁, wB])
    (by decide) List.not_mem_nil rfl (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide))
    (by decide) (by decide) rfl rfl (funext (held_up 3)) rfl rfl rfl rfl rfl rfl (by decide)

/-- **The second window's add** (`getCommit`), to `LEAN_RC_STICKY`. -/
theorem commitB : PendStep A (fun _ => 0) (fun _ => 0) t₂ t₃ :=
  .getCommit (x := 0x200) (w := 0x40) (l := .persistent []) (o := RelySteps.box (S + 1))
    (L₀ := [.skippedInc 0x40, .incPending 0x40])
    (by simp [t₂, wB]) (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx0_extent)
    ⟨RelySteps.box (S + 1), rfl, by
        show Vw S gx0 = { Vw (S + 1) gx0 with heap := (Vw (S + 1) gx0).heap.setRc 0x40 ((RelySteps.box (S + 1)).1.rc - 1) }
        rw [show (RelySteps.box (S + 1)).1.rc - 1 = S by decide, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- **The first window's stale add** (`getCommit`): its test passed at
`LEAN_RC_STICKY + 1`; the add lands at the frozen `LEAN_RC_STICKY`, above
`LEAN_RC_STUCK_ST + 1` (the guard), and brings it to `LEAN_RC_STICKY - 1`. -/
theorem commitA : PendStep A (fun _ => 0) (fun _ => 0) t₃ t₄ :=
  .getCommit (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box S)
    (L₀ := [.skippedInc 0x40])
    (by simp [t₃, wA]) (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_Vw _ _ gx0_extent (by unfold RcRange; decide)) (apart_Vw _ _ gx0_extent)
    ⟨RelySteps.box S, rfl, by
        show Vw (S - 1) gx0 = { Vw S gx0 with heap := (Vw S gx0).heap.setRc 0x40 ((RelySteps.box S).1.rc - 1) }
        rw [show (RelySteps.box S).1.rc - 1 = S - 1 from rfl, setRc_Vw]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- The count is frozen when the stale add lands. -/
example : rcKind (RelySteps.box S).1.rc = .mtFrozen := by decide

/-- **The guard decides**: at a stuck count (`LEAN_RC_STUCK_ST + 1`, the
add would reach `LEAN_RC_STUCK_ST`) `getCommit` does not apply, at the
frozen one it does. -/
theorem commit_guard_stuck :
    (∀ o, (Vw (Layout.rcStuckSt + 1) gx0).heap 0x40 = some o → ¬ Layout.rcStuckSt < o.1.rc - 1) ∧
      ∀ o, t₃.V.heap 0x40 = some o → Layout.rcStuckSt < o.1.rc - 1 :=
  ⟨fun o ho => by cases ho; decide, fun o ho => by cases ho; decide⟩

theorem pendRel_T (g : GState) (h : g.pend.all (fun op => match op with | .release _ _ => false | _ => true))
    (hd : g.dels = []) (hm : g.marks = []) (a : Nat) : g.pendRel a = 0 := by
  have : (g.pend.map fun op => op.releases a).sum = 0 := by
    generalize g.pend = l at h
    induction l with
    | nil => rfl
    | cons op t ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      cases op <;> simp_all [PendingOp.releases]
  simp [GState.pendRel, this, hd, hm]

/-- **The frozen bound holds across the stale add**, before and after. -/
theorem frozenBound_T : t₃.FrozenBound 0x40 ∧ t₄.FrozenBound 0x40 :=
  ⟨⟨RelySteps.box S, rfl, by decide, by rw [pendRel_T t₃ (by decide) rfl rfl]; decide⟩,
    ⟨RelySteps.box (S - 1), rfl, by decide, by rw [pendRel_T t₄ (by decide) rfl rfl]; decide⟩⟩

/-- **`GState.KeepsBound` and `GState.KeepsSum` hold across it**
(`PendStep.keepsBound`, `PendStep.keepsSum`); the sum, at
`LEAN_RC_STICKY` before, is lowered. -/
theorem keeps_T : t₃.KeepsBound t₄ ∧ t₃.KeepsSum t₄ ∧
    (RelySteps.box (S - 1)).1.rc + t₄.pendRel 0x40 < (RelySteps.box S).1.rc + t₃.pendRel 0x40 := by
  refine ⟨commitA.keepsBound, commitA.keepsSum, ?_⟩
  rw [pendRel_T t₃ (by decide) rfl rfl, pendRel_T t₄ (by decide) rfl rfl]; decide

/-- **The undercount bound holds at every state** (`GState.LedgerWF`):
`w`, undercounted throughout, with no release in flight, is at most
`LEAN_RC_STICKY + 1`. -/
theorem ledgerWF_T : t₀.LedgerWF ∧ t₁.LedgerWF ∧ t₂.LedgerWF ∧ t₃.LedgerWF ∧ t₄.LedgerWF := by
  have key : ∀ g : GState, (∀ x ∈ g.L, x = .skippedInc 0x40 ∨ x = .incPending 0x40) →
      g.pendRel 0x40 = 0 → (∀ o, g.V.heap 0x40 = some o → o.1.rc ≤ S + 1) → g.LedgerWF := by
    intro g hL hr hb
    refine ⟨fun a o ho hu => ?_, fun a d hx => by rcases hL _ hx with h | h <;> cases h⟩
    have ha : a = 0x40 := by
      rcases hu with hx | ⟨d, -, hx⟩
      · rcases hL _ hx with h | h <;> cases h; rfl
      · rcases hL _ hx with h | h <;> cases h
    subst ha
    have := hb o ho
    rw [hr]; exact .inr (by simp only [S, Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin] at this ⊢; omega)
  refine ⟨key t₀ (by decide) (pendRel_T t₀ (by decide) rfl rfl _) (fun o ho => by cases ho; decide),
    key t₁ (by decide) (pendRel_T t₁ (by decide) rfl rfl _) (fun o ho => by cases ho; decide),
    key t₂ (by decide) (pendRel_T t₂ (by decide) rfl rfl _) (fun o ho => by cases ho; decide),
    key t₃ (by decide) (pendRel_T t₃ (by decide) rfl rfl _) (fun o ho => by cases ho; decide),
    key t₄ (by decide) (pendRel_T t₄ (by decide) rfl rfl _) (fun o ho => by cases ho; decide)⟩

end LeanObjectModelTests.GetSplit
