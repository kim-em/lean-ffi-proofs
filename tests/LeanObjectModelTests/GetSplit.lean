/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.GetWindow
import LeanObjectModelTests.ArrayGlobal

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
  (`commit_notPending`, and the production premise itself,
  `commit_notPending_full`, pinned to `OtherStepP.notPending` by
  `notPending_pinned`), and the old credit (`min (p q) …`) fails it
  (`old_credit_fails`).
- **`GState.PendingWF.acquire_of_pending`'s forced change**: at the
  checked state the ledger has an `incPending` entry of `w` and no
  acquisition record is in flight (`acquire_of_pending_needs_window`).
- **A stale skip** (RELAXRF, admitted): `w` at
  `LEAN_RC_STICKY` with one release in flight; the window opens, the
  release commits to `LEAN_RC_STICKY + 1`, and the window's test, which
  read the frozen count, skips (`openS`, `relS`, `skipS`). The skip's
  `skippedInc` is of a count above `LEAN_RC_STICKY`
  (`skip_not_untracked`: the old ledger conjunct `SkipsUntracked` fails),
  bounded with its releases in flight (`skip_bounded`, `GState.SkipsBounded`),
  and the global invariant, the records and `LedgerWF` hold at every state
  (`inv_S`, `pendWF_S`, `ledgerWF_S`; the box's count reconciled with its
  references by a `reset` correction).
- **A stale check** (two windows on `w`, at `LEAN_RC_STICKY + 1`): both
  check, the second commits to `LEAN_RC_STICKY`, and the first commits
  at that frozen count to `LEAN_RC_STICKY - 1` (`checkA`, `checkB`,
  `commitB`, `commitA`). `getCommit`'s guard `LEAN_RC_STUCK_ST < rc - 1`
  decides: it holds at the frozen count and fails at a stuck one
  (`commit_guard_stuck`; no `PendStep` takes a checked window at
  `LEAN_RC_STUCK_ST + 1` to `incd`, `commit_rejected_stuck`). The frozen bound (`frozenBound_T`), the
  undercount bound (`ledgerWF_T`), `GState.KeepsBound` and
  `GState.KeepsSum` hold across the commit (`keeps_T`), and the global
  invariant and the records at every state (`inv_T`, `pendWF_T`; both
  refs allocated, the box reconciled by a `reset` correction).
- **A check after the freeze** (`checkFrozen`): a window's check at the
  state's frozen `LEAN_RC_STICKY`, its test having read a stale count;
  `lean_is_unstuck_mt` at the state's count fails there (`check_old_fails`).
- The frozen fixtures reconcile their counts with a few references by a
  `reset` correction (`RS`, `RT`): synthetic witnesses of the relation,
  standing for runs with about `2^31 - 2^28` references.
- **On encoded bytes, as other threads' steps** (`Laid`): from
  `GetWindow`'s encoded open window (`τD`), the check and the commit are
  `OtherStep`s (`otherE`, `otherF`), the discipline holding after each
  (`discE`, `discF`), the bytes after the commit encoding the heap
  (`lF_enc`).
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
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inr (.inl ⟨rfl, gx, rfl, rfl⟩), (fun _ h => by cases h),
      List.not_mem_nil, fun _ h => by cases h⟩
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

/-- `OtherStepP.notPending` at `q`, with the call's references `mine` and
the caller's `hf`: the production premise, pinned by `notPending_pinned`. -/
def NotPendingFull (c p mine hf : Nat → Nat) (s s' : GState) (q : Nat) : Prop :=
  c q + mine q + hf q + s'.markHeld q + s'.pendHeld q + s.L.count (.incPending q) ≤
    s.held q + min (p q + (s.L.count (.incPending q) - s'.L.count (.incPending q)))
      (s'.winHeld q - s.winHeld q)

/-- **`NotPendingFull` is `OtherStepP.notPending`'s premise**, by
definitional unfolding both ways: a change to the production credit breaks
these. -/
theorem notPending_pinned {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q P hf c p s s') : ∀ q, NotPendingFull c p s.mine hf s.g s'.g q :=
  h.notPending

theorem notPending_pinned' {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : ∀ q, NotPendingFull c p s.mine hf s.g s'.g q) :
    type_of% (@OtherStepP.notPending A Ψ Q P hf c p s s') := fun _ => h

/-- **The production premise at the commit**, the call and its caller
holding nothing: the split passes it, the spent `incPending` entry credited. -/
theorem commit_notPending_full :
    NotPendingFull (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) g₂ g₃ 0x40 := by
  unfold NotPendingFull; decide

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

/-! ## A stale skip (RELAXRF, admitted)

The box `w` at `LEAN_RC_STICKY`, frozen, one release of it in flight (its
test passed above `LEAN_RC_STICKY_DROP`, before increments froze the
count). A get on `x` opens its window (`openS`); the release commits,
raising the count to `LEAN_RC_STICKY + 1` (`relS`); the window's
`lean_inc_ref`, whose relaxed test read the frozen count before the
commit, skips (`skipS`). -/

def S : Int := Layout.rcSticky

/-- The box's correction: its count `-LEAN_RC_STICKY` against its two
references (the releaser's and `x`'s slot). A synthetic stand-in for the
references a real run would hold near `LEAN_RC_STICKY`, so that the
fixture is small; a `reset` entry's runtime source, `lean_mark_mt`, would
publish the box at the frozen count. -/
def RS : InFlight := .reset 0x40 (-S - 2)

/-- `LedgerWF` of a state whose ledger holds only the box's correction
`.reset 0x40 (-rc - 2)`, its skips and its pending increments, from the
bound on the box's count with its releases in flight when it has a skip. -/
theorem ledgerWF_R (g : GState) (rc : Int) (hrc : rc < -2)
    (hL : ∀ x ∈ g.L, x = .reset 0x40 (-rc - 2) ∨ x = .skippedInc 0x40 ∨ x = .incPending 0x40)
    (hb : ∀ o, g.V.heap 0x40 = some o → .skippedInc 0x40 ∈ g.L →
      o.1.rc + g.pendRel 0x40 ≤ Layout.rcStickyDrop) :
    g.LedgerWF := by
  refine ⟨fun a o ho hu => ?_, fun a d hx => ?_⟩
  · rcases hu with hx | ⟨d, hd, hx⟩
    · rcases hL _ hx with e | e | e <;> cases e
      exact .inr (hb o ho hx)
    · rcases hL _ hx with e | e | e <;> cases e
      omega
  · rcases hL _ hx with e | e | e <;> cases e
    omega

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

def k₀ : GState := ⟨Vw S gx, rdR S, heldOf [(0x40, 1)], [RS], [], [], [], [], [], [.release 0 0x40]⟩

def k₁ : GState :=
  ⟨Vw S gx0, rdR S, heldOf [(0x40, 2)], [RS], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.persistent []), .release 0 0x40]⟩

def k₂ : GState :=
  ⟨Vw (S + 1) gx0, setRcBytes (rdR S) (S + 1), heldOf [(0x40, 1)], [RS], [], [], [], [], [],
    [.refGet 0x100 0x40 .open (.persistent [])]⟩

def k₃ : GState :=
  ⟨Vw (S + 1) gx0, setRcBytes (rdR S) (S + 1), heldOf [(0x40, 2)], [RS, .skippedInc 0x40], [], [], [],
    [], [], [.refGet 0x100 0x40 .incd (.persistent [])]⟩

/-- **The global invariant at every state of the run**. -/
theorem inv_S : k₀.Inv ∧ k₁.Inv ∧ k₂.Inv ∧ k₃.Inv :=
  ⟨⟨globalCount_of_check (l := lw S gx) (hl := [(0x40, 1)]) (L := [RS]) (by decide), fun _ h => by cases h⟩,
    ⟨globalCount_of_check (l := lw S gx0) (hl := [(0x40, 2)]) (L := [RS]) (by decide), fun _ h => by cases h⟩,
    ⟨globalCount_of_check (l := lw (S + 1) gx0) (hl := [(0x40, 1)]) (L := [RS]) (by decide),
      fun _ h => by cases h⟩,
    ⟨globalCount_of_check (l := lw (S + 1) gx0) (hl := [(0x40, 2)]) (L := [RS, .skippedInc 0x40])
      (by decide), fun _ h => by cases h⟩⟩

/-- The release record at entry is well formed (its thread below
`threadBound`, no other release in flight). -/
theorem pendWF_k₀ : k₀.PendingWF :=
  ⟨fun a => by simp [k₀, RS, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [k₀, List.mem_singleton] at h; subst h
      exact (by decide : (0 : Nat) < threadBound),
    by simp [GState.releasers, k₀, PendingOp.releaser?], by simp [k₀], by simp [k₀]⟩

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
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inr (.inl ⟨rfl, gx, rfl, rfl⟩), (fun _ h => by cases h),
      List.not_mem_nil, fun _ h => by cases h⟩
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

/-- **The records are well formed at every state of the run**
(`PendStep.pendWF`). -/
theorem pendWF_S : k₀.PendingWF ∧ k₁.PendingWF ∧ k₂.PendingWF ∧ k₃.PendingWF :=
  have h1 : k₁.PendingWF := openS.pendWF pendWF_k₀ fun x v l' h _ => by
    simp only [k₁, k₀, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact ⟨RelySteps.box S, rfl, by decide⟩
  have h2 : k₂.PendingWF := relS.pendWF h1 fun _ _ _ h _ => by simp [k₂, k₁] at h
  ⟨pendWF_k₀, h1, h2, skipS.pendWF h2 fun _ _ _ h _ => by simp [k₃, k₂] at h⟩

/-- The new conjunct holds (`PendStep.ledger`), and the count with its
releases in flight is at most `LEAN_RC_STICKY_DROP` after the skip. -/

theorem skip_bounded : k₂.SkipsBounded k₃ ∧
    ∃ o, k₃.V.heap 0x40 = some o ∧ o.1.rc + k₃.pendRel 0x40 ≤ Layout.rcStickyDrop :=
  ⟨skipS.ledger.2.2, RelySteps.box (S + 1), rfl, by decide⟩

/-- **`LedgerWF` holds at every state of the run**: only the box is ever
undercounted, after the skip, at `LEAN_RC_STICKY + 1` with no release in
flight. -/
theorem ledgerWF_S : k₀.LedgerWF ∧ k₁.LedgerWF ∧ k₂.LedgerWF ∧ k₃.LedgerWF :=
  ⟨ledgerWF_R k₀ S (by decide) (by decide) fun _ _ h => absurd h (by decide),
    ledgerWF_R k₁ S (by decide) (by decide) fun _ _ h => absurd h (by decide),
    ledgerWF_R k₂ S (by decide) (by decide) fun _ _ h => absurd h (by decide),
    ledgerWF_R k₃ S (by decide) (by decide) fun o ho _ => by
      cases ho; rw [pendRel_T k₃ (by decide) rfl rfl]; decide⟩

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

/-- The box, and both refs with their slots taken by the windows. -/
def lt (rc : Int) : List (Nat × Obj) := [(0x40, RelySteps.box rc), (0x100, gx0), (0x200, gx0)]

def VT (rc : Int) : AllocView := ⟨.ofList (lt rc), [], [(0x40, 16), (0x100, 16), (0x200, 16)]⟩

theorem setRc_VT (rc rc' : Int) : (VT rc).heap.setRc 0x40 rc' = (VT rc').heap := by
  funext a
  by_cases h : a = 0x40
  · subst h; simp [LeanHeap.setRc, VT, lt, LeanHeap.ofList, List.lookup]; rfl
  · have hb : (a == 0x40) = false := beq_false_of_ne h
    simp [LeanHeap.setRc, VT, lt, LeanHeap.ofList, h, List.lookup, hb]

theorem lt_apart (rc : Int) : ∀ p ∈ lt rc, p.1 ≠ 0x40 → 0x40 + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x40 :=
  fun p hp hne => by
    simp only [lt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact .inl (by decide)
    · exact .inl (by decide)

theorem apart_VT (rc : Int) : (VT rc).CountApart 0x40 :=
  ArrayGlobal.countApart_ofList (lt_apart rc) (by decide) (by decide)

theorem countWord_VT {rd : ByteReader} (rc : Int) (hr : RcRange rc) :
    CountWordAt A (VT rc) (setRcBytes rd rc) 0x40 :=
  ArrayGlobal.countWordAt_ofList (o := RelySteps.box rc) rfl (by decide) hr (setRcBytes_at _ rc)
    (show Layout.hdrSize ≤ (RelySteps.box 0).extent by decide) (lt_apart rc) (by decide) (by decide)

/-- The two windows' correction of the box, with its earlier skip, at
`LEAN_RC_STICKY + 1` against its two parked references: a synthetic
stand-in for the references a real run would hold near
`LEAN_RC_STICKY` (as `RS`). -/
def RT : InFlight := .reset 0x40 (-S - 2)

def t₀ : GState :=
  ⟨VT (S + 1), rdR (S + 1), heldOf [(0x40, 2)], [RT, .skippedInc 0x40], [], [], [], [], [],
    [wA .open, wB .open]⟩
def t₁ : GState :=
  ⟨VT (S + 1), rdR (S + 1), heldOf [(0x40, 3)], [RT, .skippedInc 0x40, .incPending 0x40], [], [], [],
    [], [], [wA .checked, wB .open]⟩
def t₂ : GState :=
  ⟨VT (S + 1), rdR (S + 1), heldOf [(0x40, 4)],
    [RT, .skippedInc 0x40, .incPending 0x40, .incPending 0x40], [], [], [], [], [],
    [wA .checked, wB .checked]⟩
def t₃ : GState :=
  ⟨VT S, setRcBytes (rdR (S + 1)) S, heldOf [(0x40, 4)], [RT, .skippedInc 0x40, .incPending 0x40], [],
    [], [], [], [], [wA .checked, wB .incd]⟩
def t₄ : GState :=
  ⟨VT (S - 1), setRcBytes (setRcBytes (rdR (S + 1)) S) (S - 1), heldOf [(0x40, 4)],
    [RT, .skippedInc 0x40], [], [], [], [], [], [wA .incd, wB .incd]⟩

/-- **The global invariant at every state of the run**. -/
theorem inv_T : t₀.Inv ∧ t₁.Inv ∧ t₂.Inv ∧ t₃.Inv ∧ t₄.Inv :=
  ⟨⟨globalCount_of_check (l := lt (S + 1)) (hl := [(0x40, 2)]) (L := t₀.L) (by decide), fun _ h => by cases h⟩,
    ⟨globalCount_of_check (l := lt (S + 1)) (hl := [(0x40, 3)]) (L := t₁.L) (by decide), fun _ h => by cases h⟩,
    ⟨globalCount_of_check (l := lt (S + 1)) (hl := [(0x40, 4)]) (L := t₂.L) (by decide), fun _ h => by cases h⟩,
    ⟨globalCount_of_check (l := lt S) (hl := [(0x40, 4)]) (L := t₃.L) (by decide), fun _ h => by cases h⟩,
    ⟨globalCount_of_check (l := lt (S - 1)) (hl := [(0x40, 4)]) (L := t₄.L) (by decide), fun _ h => by cases h⟩⟩

/-- A window on `x`, its own lender, saving the box, is well formed at
`t₀`. -/
theorem okT (x : Nat) (hx : x = 0x100 ∨ x = 0x200) : (PendingOp.refGet x 0x40 .open (.persistent [])).OK t₀ := by
  rcases hx with rfl | rfl <;>
  exact ⟨by decide, List.not_mem_nil, ⟨gPHdr, 16, rfl, by decide⟩, by decide,
    fun _ => ⟨_, rfl, by decide⟩, .inr (.inl ⟨rfl, gx0, rfl, rfl⟩), (fun _ h => by cases h), List.not_mem_nil,
    (fun h => nomatch h), fun _ h => by cases h⟩

/-- **The records are well formed at entry**: two open windows. -/
theorem pendWF_t₀ : t₀.PendingWF :=
  ⟨fun a => by simp [t₀, RT, wA, wB, GState.pendAcq, PendingOp.acquires],
    fun op h => by
      simp only [t₀, wA, wB, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact okT _ (.inl rfl)
      · exact okT _ (.inr rfl),
    by simp [GState.releasers, t₀, wA, wB]; decide, by simp [t₀], by simp [t₀]⟩

theorem held_up (n : Nat) (q : Nat) :
    heldOf [(0x40, n + 1)] q = heldOf [(0x40, n)] q + if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; simp [heldOf, List.lookup]
  · simp [heldOf, List.lookup, e, beq_false_of_ne e]

theorem checkA : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) t₀ t₁ :=
  .getCheck (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box (S + 1)) (by simp [t₀, wA])
    (by decide) List.not_mem_nil rfl (countWord_VT _ (by unfold RcRange; decide))
    (by decide) (by decide) rfl rfl (funext (held_up 2)) rfl rfl rfl rfl rfl rfl (by decide)

theorem checkB : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) t₁ t₂ :=
  .getCheck (x := 0x200) (w := 0x40) (l := .persistent []) (o := RelySteps.box (S + 1)) (by simp [t₁, wB])
    (by decide) List.not_mem_nil rfl (countWord_VT _ (by unfold RcRange; decide))
    (by decide) (by decide) rfl rfl (funext (held_up 3)) rfl rfl rfl rfl rfl rfl (by decide)

/-- The first window's check taken after the freeze: the state's count
already `LEAN_RC_STICKY`, the test having read `LEAN_RC_STICKY + 1`. -/
def tF₀ : GState :=
  ⟨VT S, rdR S, heldOf [(0x40, 2)], [RT, .skippedInc 0x40], [], [], [], [], [], [wA .open, wB .incd]⟩
def tF₁ : GState :=
  ⟨VT S, rdR S, heldOf [(0x40, 3)], [RT, .skippedInc 0x40, .incPending 0x40], [], [], [], [], [],
    [wA .checked, wB .incd]⟩

/-- **A check whose relaxed load read a stale count** (`getCheck` at the
frozen `LEAN_RC_STICKY`); the runtime's test (`lean_is_unstuck_mt`,
`isUnstuckMt`) at the state's count fails there (`check_old_fails`): a
`getCheck` that asked it would reject this run. -/
theorem checkFrozen : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) tF₀ tF₁ :=
  .getCheck (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box S) (by simp [tF₀, wA])
    (by decide) List.not_mem_nil rfl (countWord_VT _ (by unfold RcRange; decide))
    (by decide) (by decide) rfl rfl (funext (held_up 2)) rfl rfl rfl rfl rfl rfl (by decide)

theorem check_old_fails : isUnstuckMt (RelySteps.box S).1.rc = false := by decide

/-- **The second window's add** (`getCommit`), to `LEAN_RC_STICKY`. -/
theorem commitB : PendStep A (fun _ => 0) (fun _ => 0) t₂ t₃ :=
  .getCommit (x := 0x200) (w := 0x40) (l := .persistent []) (o := RelySteps.box (S + 1))
    (L₀ := [RT, .skippedInc 0x40, .incPending 0x40])
    (by simp [t₂, wB]) (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_VT _ (by unfold RcRange; decide)) (apart_VT _)
    ⟨RelySteps.box (S + 1), rfl, by
        show VT S = { VT (S + 1) with heap := (VT (S + 1)).heap.setRc 0x40 ((RelySteps.box (S + 1)).1.rc - 1) }
        rw [show (RelySteps.box (S + 1)).1.rc - 1 = S by decide, setRc_VT]; rfl,
      setRcBytes_writes _ _, setRcBytes_at _ _⟩
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- **The first window's stale add** (`getCommit`): its test passed at
`LEAN_RC_STICKY + 1`; the add lands at the frozen `LEAN_RC_STICKY`, above
`LEAN_RC_STUCK_ST + 1` (the guard), and brings it to `LEAN_RC_STICKY - 1`. -/
theorem commitA : PendStep A (fun _ => 0) (fun _ => 0) t₃ t₄ :=
  .getCommit (x := 0x100) (w := 0x40) (l := .persistent []) (o := RelySteps.box S)
    (L₀ := [RT, .skippedInc 0x40])
    (by simp [t₃, wA]) (by decide) List.not_mem_nil rfl (by decide) (by decide)
    (countWord_VT _ (by unfold RcRange; decide)) (apart_VT _)
    ⟨RelySteps.box S, rfl, by
        show VT (S - 1) = { VT S with heap := (VT S).heap.setRc 0x40 ((RelySteps.box S).1.rc - 1) }
        rw [show (RelySteps.box S).1.rc - 1 = S - 1 from rfl, setRc_VT]; rfl,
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

/-- The checked window at a stuck count `LEAN_RC_STUCK_ST + 1`. -/
def tS : GState :=
  ⟨Vw (Layout.rcStuckSt + 1) gx0, rdR (Layout.rcStuckSt + 1), heldOf [(0x40, 2)], [.incPending 0x40], [],
    [], [], [], [], [.refGet 0x100 0x40 .checked (.persistent [])]⟩

/-- **The commit at the stuck count is not a step** (`getCommit`'s guard):
no `PendStep` at all takes the checked window there to `incd`, its entry
spent. -/
theorem commit_rejected_stuck (c p : Nat → Nat) (s' : GState)
    (hp : s'.pend = [.refGet 0x100 0x40 .incd (.persistent [])]) : ¬ PendStep A c p tS s' := by
  intro h
  cases h <;> try simp_all [tS, Vw, lw, LeanHeap.ofList, List.lookup, RelySteps.box]
  -- the commit: its guard fails
  all_goals
    subst_vars
    simp_all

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
theorem ledgerWF_T : t₀.LedgerWF ∧ t₁.LedgerWF ∧ t₂.LedgerWF ∧ t₃.LedgerWF ∧ t₄.LedgerWF :=
  have hb : ∀ g : GState, g.pend.all (fun op => match op with | .release _ _ => false | _ => true) →
      g.dels = [] → g.marks = [] → (∀ o, g.V.heap 0x40 = some o → o.1.rc ≤ S + 1) →
      ∀ o, g.V.heap 0x40 = some o → .skippedInc 0x40 ∈ g.L →
        o.1.rc + g.pendRel 0x40 ≤ Layout.rcStickyDrop := fun g hp hd hm hr o ho _ => by
    have := hr o ho
    rw [pendRel_T g hp hd hm]
    simp only [S, Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin] at this ⊢; omega
  ⟨ledgerWF_R t₀ S (by decide) (by decide) (hb t₀ (by decide) rfl rfl fun o ho => by cases ho; decide),
    ledgerWF_R t₁ S (by decide) (by decide) (hb t₁ (by decide) rfl rfl fun o ho => by cases ho; decide),
    ledgerWF_R t₂ S (by decide) (by decide) (hb t₂ (by decide) rfl rfl fun o ho => by cases ho; decide),
    ledgerWF_R t₃ S (by decide) (by decide) (hb t₃ (by decide) rfl rfl fun o ho => by cases ho; decide),
    ledgerWF_R t₄ S (by decide) (by decide) (hb t₄ (by decide) rfl rfl fun o ho => by cases ho; decide)⟩

/-- **The records are well formed at every state of the run**
(`PendStep.pendWF`): the checked windows' words objects (`PendingOp.OK`). -/
theorem pendWF_T : t₀.PendingWF ∧ t₁.PendingWF ∧ t₂.PendingWF ∧ t₃.PendingWF ∧ t₄.PendingWF :=
  have h1 := checkA.pendWF pendWF_t₀ fun _ _ _ h _ => by simp [t₁, t₀, wA, wB] at h
  have h2 := checkB.pendWF h1 fun _ _ _ h _ => by simp [t₂, t₁, wA, wB] at h
  have h3 := commitB.pendWF h2 fun _ _ _ h _ => by simp [t₃, t₂, wA, wB] at h
  ⟨pendWF_t₀, h1, h2, h3, commitA.pendWF h3 fun _ _ _ h _ => by simp [t₄, t₃, wA, wB] at h⟩


/-! ## The split as another thread's step, on encoded bytes

From `GetWindow`'s encoded fixture (`τD`: `g` at `0x100` a
multi-threaded ref whose slot the window has exchanged to null, its bytes
`readerOf lW` encoding the heap, the box at `-1`, the discipline `discD'`
holding), the window's check and its commit are other threads' steps
(`OtherStep`), the discipline holding after each (`discE`, `discF`), and
the bytes after the commit still encode the heap (`lF_enc`). -/

namespace Laid

open LeanObjectModelTests.GetWindow (σD τD wD lW discD' hf hf_eq g0)

theorem heap_wD : wD.V.heap = LeanHeap.ofList lW := by
  funext a
  by_cases h1 : a = 0x100
  · subst h1; rfl
  by_cases h2 : a = 0x40
  · subst h2; rfl
  · simp [GetWindow.wD, GetWindow.wC, GetWindow.w, GetWindow.s, GetWindow.l, lW, LeanHeap.set,
      LeanHeap.ofList, List.lookup, h1, beq_false_of_ne h1, beq_false_of_ne h2]

theorem lW_enc : EncodesList A lW (readerOf lW) := by decide

theorem lW_apart : ∀ p ∈ lW, p.1 ≠ 0x40 → 0x40 + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x40 := by decide

theorem apart_wD : wD.V.CountApart 0x40 := by
  show AllocView.CountApart ⟨wD.V.heap, wD.V.pending, wD.V.blocks⟩ 0x40
  rw [heap_wD]; exact ArrayGlobal.countApart_ofList lW_apart (by decide) (by decide)

theorem countWord_wD : CountWordAt A wD.V wD.rd 0x40 := by
  show CountWordAt A ⟨wD.V.heap, wD.V.pending, wD.V.blocks⟩ (readerOf lW) 0x40
  rw [heap_wD]
  exact ArrayGlobal.countWordAt_ofList (o := RelySteps.box (-1)) rfl (by decide)
    (by unfold RcRange; decide) (lW_enc.1 (0x40, RelySteps.box (-1)) (by simp [lW])).rcBytes
    (by decide) lW_apart (by decide) (by decide)

/-- The window's test passed: the getter's new reference held, its
increment pending. -/
def wE : GState :=
  { wD with held := heldOf [(0x40, 2), (0x100, 2)], L := [.incPending 0x40],
            pend := [.refGet 0x100 0x40 .checked (.parked 0x100)] }

def τE : RunState := ⟨wE, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem held_E (q : Nat) :
    heldOf [(0x40, 2), (0x100, 2)] q = heldOf [(0x40, 1), (0x100, 2)] q + if q = 0x40 then 1 else 0 := by
  by_cases e₁ : q = 0x40
  · subst e₁; decide
  · by_cases e₂ : q = 0x100
    · subst e₂; decide
    · simp [heldOf, List.lookup, e₁, beq_false_of_ne e₁, beq_false_of_ne e₂]

/-- **The check on encoded bytes** (`getCheck`). -/
theorem checkE : PendStep A (fun _ => 0) (fun q => if q = 0x40 then 1 else 0) wD wE :=
  .getCheck (x := 0x100) (w := 0x40) (l := .parked 0x100) (o := RelySteps.box (-1))
    (List.mem_singleton_self _) (by decide) List.not_mem_nil (by rw [heap_wD]; rfl) countWord_wD
    (by decide) (by decide) rfl rfl (funext held_E) rfl rfl rfl rfl rfl rfl rfl

theorem heldD (q : Nat) : wD.held q = heldOf [(0x40, 1), (0x100, 2)] q := rfl

/-- **The check is another thread's step** (`OtherStep`): it changes no
object, and the getter's new reference is the box's, which the window
reaches (`GState.OpReach`). -/
theorem otherE : OtherStep A [] (fun _ => False) hf (fun _ => 0) (fun q => if q = 0x40 then 1 else 0)
    τD τE := by
  have hV : wE.V = wD.V := rfl
  have hnc : ∀ x, ¬ wD.Changed wE x := fun x h =>
    h.elim (fun h => h rfl) fun ⟨o, _, hb⟩ => hb fun _ _ _ => rfl
  refine ⟨.pending checkE (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o _ _ hc => absurd hc (hnc x), fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h),
    fun y z _ _ hne => absurd (by simp [τE, wE, GetWindow.τD, GetWindow.wD, GetWindow.wC, GetWindow.w,
      GetWindow.s]) hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [τD, wD, GetWindow.wC, GetWindow.w, GetWindow.s, GState.writers, PendingOp.writer?]), rfl,
    .inr (.inl checkE), fun op hop y hy o ho => ⟨⟨o, ho, rfl, id, fun _ h => h⟩, List.not_mem_nil, fun _ => rfl⟩, fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [τE, wE, τD, wD, GetWindow.wC, GetWindow.w, GetWindow.s]) | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + 0 + hf q ≤ wD.held q
    rw [hf_eq, heldD]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [e₁]
  · rw [GState.markHeld_nil rfl, hf_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [τE, wE, τD, GetWindow.wD, GetWindow.wC, GetWindow.w, GetWindow.s, GState.pendHeld,
          GState.winHeld, PendingOp.parked, PendingOp.winParked, Lender.parkedAt, e₁, e₂]
  · rcases hx with hx | hx
    · exact absurd hx (hnc x)
    · have e : x = 0x40 := by by_cases e : x = 0x40 <;> simp_all
      subst e
      exact .inr (.inr (.inr (.inr (.inr ⟨checkE, _, List.mem_singleton_self _, by decide,
        .root (.inl (by decide))⟩))))
  · rw [show τE.g.V.heap x = τD.g.V.heap x from rfl] at hx; rw [hx] at hy
    exact absurd hy (Nat.lt_irrefl _)
  · rw [show τE.g.V.heap x = τD.g.V.heap x from rfl, ho] at ho'; cases ho'
    exact absurd hlt (Nat.lt_irrefl _)

/-- The discipline after the check (`OtherStep.discipline`). -/
theorem discE : Discipline (fun _ => False) hf τE := (otherE.discipline discD').2.1

/-- The bytes after the commit: `lW` with the box at `-2`. -/
def lF : List (Nat × Obj) := [(0x40, RelySteps.box (-2)), (0x100, g0)]

theorem lF_enc : EncodesList A lF (readerOf lF) := by decide

/-- The add committed: the count at `-2`, the bytes `readerOf lF`. -/
def wF : GState :=
  { wE with V := { wE.V with heap := LeanHeap.ofList lF }, rd := readerOf lF, L := [],
            pend := [.refGet 0x100 0x40 .incd (.parked 0x100)] }

def τF : RunState := ⟨wF, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem heap_wF : wE.V.heap.setRc 0x40 ((RelySteps.box (-1)).1.rc - 1) = LeanHeap.ofList lF := by
  rw [show wE.V.heap = wD.V.heap from rfl, heap_wD]
  funext a
  by_cases h1 : a = 0x40
  · subst h1; rfl
  · simp [LeanHeap.setRc, lW, lF, LeanHeap.ofList, List.lookup, h1, beq_false_of_ne h1]

/-- The commit writes only the box's count word. -/
theorem writesF : WritesOnly (readerOf lW) (readerOf lF) 0x40 4 := by
  intro x hx
  have h1 : (RelySteps.box (-1)).encode.length = 16 := by decide
  have h2 : (RelySteps.box (-2)).encode.length = 16 := by decide
  have hk : ∀ i, i < 16 → 4 ≤ i → (RelySteps.box (-2)).encode[i]? = (RelySteps.box (-1)).encode[i]? := by
    decide
  by_cases hb : 0x40 ≤ x ∧ x < 0x40 + 16
  · simp only [readerOf, lW, lF, List.find?_cons, h1, h2, hb]
    exact hk _ (by omega) (by omega)
  · simp only [readerOf, lW, lF, List.find?_cons, h1, h2, hb, decide_false]

theorem heap_wE : wE.V.heap 0x40 = some (RelySteps.box (-1)) := by
  rw [show wE.V.heap = wD.V.heap from rfl, heap_wD]; rfl

theorem V_wF : wF.V = { wE.V with heap := wE.V.heap.setRc 0x40 ((RelySteps.box (-1)).1.rc - 1) } := by
  rw [heap_wF]; rfl

theorem bytes_wF : BytesAt wF.rd 0x40 (rcBytes ((RelySteps.box (-1)).1.rc - 1)) := by
  rw [show (RelySteps.box (-1)).1.rc - 1 = (RelySteps.box (-2)).1.rc by decide]
  exact (lF_enc.1 (0x40, RelySteps.box (-2)) (by simp [lF])).rcBytes

theorem upd_F : RcUpdate (fun rc => rc - 1) 0x40 wE.V wE.rd wF.V wF.rd :=
  ⟨RelySteps.box (-1), heap_wE, V_wF, writesF, bytes_wF⟩

/-- **The commit on encoded bytes** (`getCommit`): `-1` to `-2`, the
bytes after it encoding the heap (`lF_enc`). -/
theorem commitF : PendStep A (fun _ => 0) (fun _ => 0) wE wF :=
  .getCommit (x := 0x100) (w := 0x40) (l := .parked 0x100) (o := RelySteps.box (-1)) (L₀ := [])
    (List.mem_singleton_self _) (by decide) List.not_mem_nil heap_wE
    (by decide) (by decide) countWord_wD apart_wD upd_F
    (List.Perm.refl _) rfl rfl rfl rfl rfl rfl rfl rfl

theorem heapF_off {x : Nat} (e : x ≠ 0x40) : wF.V.heap x = wE.V.heap x := by
  show LeanHeap.ofList lF x = wD.V.heap x
  rw [heap_wD]
  simp [lF, lW, LeanHeap.ofList, List.lookup, beq_false_of_ne e]

/-- The commit changes the box alone. -/
theorem changedF {x : Nat} (hx : wE.Changed wF x) : x = 0x40 :=
  hx.elim (fun h => Classical.byContradiction fun e => h (heapF_off e)) fun hb =>
    hb.eq_of_writes writesF fun z o hz e => by
      rw [show wE.V.heap = wD.V.heap from rfl, heap_wD] at hz
      have hm := mem_of_lookup (l := lW) hz
      simp only [lW, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact absurd rfl e

theorem heldE (q : Nat) : wE.held q = heldOf [(0x40, 2), (0x100, 2)] q := rfl

/-- **The commit is another thread's step** (`OtherStep`): it changes the
box alone, which the window reaches (`GState.OpReach`: the checked window
parks it), and spends the pending entry. -/
theorem otherF : OtherStep A [] (fun _ => False) hf (fun _ => 0) (fun _ => 0) τE τF := by
  refine ⟨.pending commitF (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hc => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h),
    fun y z _ _ hne => absurd (by simp [τF, wF, τE, wE]) hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [τE, wE, GState.writers, PendingOp.writer?]), rfl,
    .inr (.inl commitF), fun op hop y hy o ho => ?_, fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [τF, wF, τE, wE]) | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + 0 + hf q ≤ wE.held q
    rw [hf_eq, heldE]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [e₁]
  · rw [GState.markHeld_nil rfl, hf_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [τF, wF, τE, wE, GetWindow.wD, GetWindow.wC, GetWindow.w, GetWindow.s, GState.pendHeld,
          GState.winHeld, PendingOp.parked, PendingOp.winParked, Lender.parkedAt, e₁, e₂,
          Ne.symm e₂]
  · have e : x = 0x40 := by
      rcases hx with hx | hx
      · exact changedF hx
      · exact absurd hx (Nat.lt_irrefl 0)
    subst e
    exact .inr (.inr (.inr (.inr (.inr ⟨commitF, _, List.mem_singleton_self _, by decide,
      .root (.inl (by decide))⟩))))
  · by_cases e : x = 0x40
    · subst e
      have : o' = RelySteps.box (-2) := by
        have h := hx; simp only [τF, wF] at h; exact Option.some.inj (h.symm.trans rfl)
      subst this; simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hy
    · rw [show τF.g.V.heap x = τE.g.V.heap x from heapF_off e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x40 := changedF hc
    rw [show τE.g.V.heap 0x40 = some (RelySteps.box (-1)) from heap_wE] at ho; cases ho
    exact absurd hu (by decide)
  · by_cases e : x = 0x40
    · subst e
      rw [show τE.g.V.heap 0x40 = some (RelySteps.box (-1)) from heap_wE] at ho; cases ho
      have : o' = RelySteps.box (-2) := by
        have h := ho'; simp only [τF, wF] at h; exact Option.some.inj (h.symm.trans rfl)
      subst this; simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt
    · rw [show τF.g.V.heap x = τE.g.V.heap x from heapF_off e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)
  · simp only [τE, wE, List.mem_singleton] at hop; subst hop
    simp [PendingOp.keptAt, τF, wF, Lender.nodes] at hy

/-- The discipline after the commit (`OtherStep.discipline`). -/
theorem discF : Discipline (fun _ => False) hf τF := (otherF.discipline discE).2.1

end Laid

end LeanObjectModelTests.GetSplit
