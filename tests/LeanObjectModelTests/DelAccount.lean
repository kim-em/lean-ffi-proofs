/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelSeq
import LeanObjectModelTests.DelPhase

/-!
# Tests for `DelAccount`: the account of the call's split deletion

- **Three equal runs, two spines** (`spines_differ`, `spines_erase_eq`,
  `window_three`, `account_three`, `three_cuts`, `account_three_read`): from `OwnDelSeq`'s cut after the
  call's start on `Y`, reached from entry (`DelPhaseEntry.cutE₃`, the cut
  invariant at the open release),
  the call frees `Y`; another thread starts `Z`'s deletion (a push, the
  call's run moved to `1`) and frees `Z`, leaving three equal empty runs
  with the call's in the middle; the other thread's finish of one of the
  outer two is one merged step, which the sequencing admits as the erase of
  run `0` (the cursor moved to `0`) or of run `2` (the cursor kept at `1`);
  the call then exits at its cursor. The two walks over this one trace have
  different spines, equal once erased; `SeqRD.window_acct` on the trace from
  the open release gives the cut invariant at every cut, so `AccountAt`
  holds over both erased spines at every cut, the exit's included; at the
  cut before the exit the cut invariant holds at both cursors, `del a 0`
  and `del a 1` (`SeqRD.phase` on the two sequencings), and at the exit at
  `idle`.
- **A free, then a reuse of the address** (`address_reused`,
  `address_statement_fails`, `lifetime_statement`, `free_charged`,
  `lifetimes_two`, `account_reuse`): from the same cut, the call frees `Y` at `0x40`;
  another thread allocates the block at `0x40` (`AllocStep.alloc`),
  initializes its count word and adopts it as a fresh box `Y'`
  (`AllocStep.adopt`); the call exits. `Y'`
  is in the final heap at `Y`'s address, so "no address the call frees is
  in the final heap" fails, while "no lifetime the call frees is live at
  the final cut" holds: the free is charged to `⟨0x40, 0⟩`, `Y'`'s lifetime
  is `⟨0x40, 4⟩`. Between the allocation and the adoption the other thread
  initializes the count word to `1` (`AllocStep.init`). Through
  `SeqRD.window_acct` from the open release (`account_reuse`), the account
  holds at the exit cut and its `freeOnce` separates the two lifetimes.
- **A retirement is a death** (`retire_death`, `account_retire`): from the
  same cut, after the call's free of `Y`, another thread retires `Z`
  (`AllocStep.retire`), an `OtherStepT` step the walk admits (`walkK`);
  `Z`'s lifetime `⟨0x80, 0⟩` ends there, `liveAt` `none` after it. Through
  `SeqRD.window_acct` from the open release, the account holds at the exit
  cut and the cut invariant there at `idle`.
- **The hand-off, order 2** (`DelAccountHandoff`: `acctM`, `handoff2`,
  `handoff2_pairs`):
  `DelPhase`'s interleaved run from the call's open release of `R`
  (`DelPhase.cut₀`'s cut, reached from an idle entry by the call's test of
  `R`: `checkR`, `seqCheckR`, `cutEH`), on
  through the pop, the popped child's free and the exit, a `SeqRD` run to
  `idle` (`seqStart`, `seqRest`) with each own step's layout obligations
  (`ob_trM`); `SeqRD.window_acct` on it, its spine pinned to the concrete
  `spM` by `DelWalk.erase_eq` (and `DelWalk.done_prefix`: a walk to the
  exit is no proper prefix of another's trace). Another thread drops `0x100`
  from `-2` to `-1` first, so the call's add exhausts it (`finalMT`, its one
  discharge), pops and frees it: claimed, activated, freed, the free charged
  to `⟨0x100, 0⟩`. `AccountAt` holds at every cut, the exit's included.
- **Counts at the sticky count** (`sticky_counts`): on the same run, from
  the call's test of `0xC0` to its commit, the split increment's landing
  charges `-1` and the commit `+1`; the count word at the commit's cut is
  `rcBytes LEAN_RC_STICKY_DROP`, in range, the test's observed count the
  count at its cut, and in `rawCount` the landing is one reference more,
  the commit one fewer.
- **Per-label effects** (`label_effects`): `OwnDelLoop.effect` at
  `OwnDelRun.runMT`'s loop steps, the frozen skip's `skippedDrop` included.
- **The hand-off, order 1** (`DelAccountHandoff1`: `acctM₁`, `handoff1`):
  the same run to the call's test of `0x100` at `-2`, then the call's
  commit (`-2` to `-1`), the other thread's start of its own deletion at
  `0x100` (a push, the call's run moved to `1`), its free and finish (an
  erase of the earlier run, the cursor back to `0`), the call's free of the
  root and its exit; `SeqRD.window_acct` again. The commit is charged `+1`
  at `0x100`; `0x100`'s lifetime ends at the other thread's free and is not
  in the call's frees, which are the root's alone.
-/

namespace LeanObjectModelTests.DelAccount

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.RelySteps (box setRcBytes)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Three equal runs -/

section Three

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- After the other thread's start of `Z` at `σ₅`: pushed, the call's run
at `1`, the other thread's emptied run of `X` at `2`. -/
def τ₆ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [0x80],
      [⟨some (0x80, 0), [], none⟩, e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After `Z`'s free: three equal empty runs, the call's in the middle. -/
def τ₇ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e, e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the other thread's finish of an outer run: two empty runs. -/
def τ₈ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the call's exit. -/
def τ₉ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

theorem held₄Z : held₄ 0x80 = 1 := by decide

theorem single_le_held₄ (q : Nat) : single 0x80 q ≤ held₄ q := by
  by_cases h : q = 0x80
  · subst h; rw [held₄Z]; simp
  · simp [single, h]

theorem startZ₅ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.start tE 0x80) (single 0x80) (σ₅ rd).g (τ₆ rd).g :=
  .start (a := 0x80) (o := box 1) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by decide) held₄Z (fun _ h => by cases h) (fun _ => rfl) ((wf₂ hV).countWordAt rfl)
    ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h)
    (fun _ => rfl) rfl rfl rfl rfl rfl

theorem envStartZ₅ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x80) (fun _ => 0) (σ₅ rd) (τ₆ rd) :=
  envT (.del (startZ₅ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    single_le_held₄ (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

theorem freeZ₆ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.free 0 tE 0x80) (fun _ => 0) (τ₆ rd).g (τ₇ rd).g :=
  .free (k := 0) (r := ⟨some (0x80, 0), [], none⟩) (o := box 1) rfl rfl rfl rfl rfl
    (((wf₂ hV).1.objAt rfl).delFreeRead 0) ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩
    (fun _ _ => ⟨nofun, nofun⟩) ⟨box 1, 16, rfl, show (0x80, 16) ∈ V₂.blocks by decide, rfl,
      fun _ _ => rfl⟩ rfl rfl rfl rfl rfl

theorem envFreeZ₆ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (τ₆ rd) (τ₇ rd) :=
  envT (.del (freeZ₆ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      refine ⟨(freeZ₆ rd hV).toDelStep, ?_⟩
      have hx : x = 0x80 := by
        rcases h with h | ⟨o, -, hb⟩
        · refine Classical.byContradiction fun hne => h ?_
          show (V₂.heap.erase 0x80) x = V₂.heap x
          simp [LeanHeap.erase, hne]
        · exact absurd (fun _ _ _ => rfl) hb
      subst hx; exact .root List.mem_cons_self)
    fun x o' h => by
      change (V₂.heap.erase 0x80) x = some o' at h
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact h

/-- The other thread's finish of an outer run: one merged step. -/
theorem finOuter (rd : ByteReader) : DelStepAt A (.finish 0 tE) (fun _ => 0) (τ₇ rd).g (τ₈ rd).g :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

theorem envFinOuter (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (τ₇ rd) (τ₈ rd) :=
  envT (.del (finOuter rd).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

/-- The call's exit at either cursor: both leave one empty run. -/
theorem finCall (rd : ByteReader) (j : Nat) (hj : j < 2) : OwnDelFinish A tid j (τ₈ rd) (τ₉ rd) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The one trace from the cut after the call's start. -/
def trThree (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, single 0x80, fun _ => 0, τ₆ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, τ₇ rd⟩, ⟨false, fun _ => 0, fun _ => 0, τ₈ rd⟩,
    ⟨true, fun _ => 0, fun _ => 0, τ₉ rd⟩]

/-- The spine with the outer finish read as the erase of run `0`. -/
def spErase0 : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .push 1, .env (.touch 0) 1, .env (.erase 0) 0, .finish 0]

/-- The spine with the outer finish read as the erase of run `2`. -/
def spErase2 : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .push 1, .env (.touch 0) 1, .env (.erase 2) 1, .finish 1]

theorem rf (s s₁ : RunState) (hp : s.g.pend = []) (hp' : s₁.g.pend = []) (hm : s.g.marks = [])
    (hm' : s₁.g.marks = []) (hr : ∀ r ∈ s.g.dels, r.rel = none) (hr' : ∀ r ∈ s₁.g.dels, r.rel = none) :
    RelFrame tid s s₁ :=
  relFrame hp hp' hm hm' hr hr'

/-- **The walk with the erase of run `0`.** -/
theorem walk0 (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trThree rd) spErase0 :=
  .loop (freeY rd hV) <|
  .env ⟨_, envStartZ₅ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e])) ⟨_, rfl⟩ rfl <|
  .env ⟨_, envFreeZ₆ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e])) ⟨by simp [τ₆], e, rfl⟩ rfl <|
  .env ⟨_, envFinOuter (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e])) ⟨rfl, rfl⟩ rfl <|
  .finish (finCall rd 0 (by decide))

/-- **The walk with the erase of run `2`.** -/
theorem walk2 (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trThree rd) spErase2 :=
  .loop (freeY rd hV) <|
  .env ⟨_, envStartZ₅ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e])) ⟨_, rfl⟩ rfl <|
  .env ⟨_, envFreeZ₆ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e])) ⟨by simp [τ₆], e, rfl⟩ rfl <|
  .env ⟨_, envFinOuter (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e])) ⟨rfl, rfl⟩ rfl <|
  .finish (finCall rd 1 (by decide))

/-- **The two spines differ before erasure**: the edit and the cursor of
the outer finish, and the exit's index. -/
theorem spines_differ : spErase0 ≠ spErase2 := by decide

/-- **And agree once erased.** -/
theorem spines_erase_eq : spErase0.map DelEdge.erase = spErase2.map DelEdge.erase := by decide

/-- The erased-spine corollary at the walk level: both walks end at the
exit, with equal erased spines (`DelWalk.erase_eq`), from cursors holding
the start's run. -/
theorem erase_three (rd : ByteReader) (hV : V₀.WF A rd) :
    true = true ∧ spErase0.map DelEdge.erase = spErase2.map DelEdge.erase :=
  DelWalk.erase_eq (walk0 (Ψ := []) (Q := fun _ => True) (P := fun _ => True) rd hV)
    (walk2 rd hV) (r := ⟨some (0x40, 0), [], none⟩) rfl rfl

end Three

/-! ## Three equal runs, under the cut invariant -/

section ThreeCut

open LeanObjectModelTests.DelPhaseEntry (cutE₃ trE)


/-- The call's start on `Y`, from the open release. -/
def stY (rd : ByteReader) : RunStep := ⟨true, single 0x40, fun _ => 0, σ₄ rd⟩

/-- The writers at the open release, reached from entry: none. -/
theorem endW_E (rd : ByteReader) : GRunS.endW [] (σ₀ rd) (trE rd) = [] := rfl

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The start** (`SeqRD`, one step from the open release). -/
theorem seqY₀ (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x40 (-1) false)) (σ₃ rd) [stY rd]
      (.del 0x40 0) :=
  .own (.inr (.inl ⟨0x40, -1, false, rfl, rfl, startY rd hV⟩))
    (fun _ h => by simp [σ₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₃, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₃, PendingOp.writer?] at hw) (.done _ _ _)

/-- **The three-run trace after it** (`SeqRD`): the call's free, the other
thread's start of `Z` (`push`), its free (`touch 0`), its finish of an
outer run read as `erase 0`, and the call's exit at `0`. -/
theorem seqY₁ (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) (GRunS.endW [] (σ₃ rd) [stY rd]) (.del 0x40 0) (σ₄ rd)
      (trThree rd) (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) <|
  .env (envStartZ₅ rd hV) (.inr ⟨.push, 0x40, 0, 1, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e]), ⟨_, rfl⟩, rfl⟩) <|
  .env (envFreeZ₆ rd hV) (.inr ⟨.touch 0, 0x40, 1, 1, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e]), ⟨by simp [τ₆], e, rfl⟩, rfl⟩) <|
  .env (envFinOuter rd) (.inr ⟨.erase 0, 0x40, 1, 0, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e]), ⟨rfl, rfl⟩, rfl⟩) <|
  .own (.inr (.inr (.inr ⟨0x40, 0, rfl, rfl, rfl, rfl, finCall rd 0 (by decide)⟩)))
    (fun _ h => by simp [τ₈] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, τ₈] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, τ₈] at hw) (.done _ _ _)

/-- The whole trace from the open release. -/
def trY (rd : ByteReader) : List RunStep := stY rd :: trThree rd

/-- The views at its cuts. -/
def viewsY : List AllocView := [V₁, V₁, V₂, V₂, V₃, V₃, V₃]

theorem cut_viewY (rd : ByteReader) : ∀ k, k < 7 → (cutAt (σ₃ rd) (trY rd) k).g.V = viewsY.getD k V₁
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | _ + 7, h => absurd h (by omega)

theorem freeObj_mono (V : AllocView) (a b : Nat) (h : V.heap b = none) : (V.freeObj a).heap b = none := by
  simp only [AllocView.freeObj, LeanHeap.erase]; split
  · rfl
  · exact h

/-- No cut along it gains an object. -/
theorem cut_monoY (rd : ByteReader) (k b : Nat)
    (h : (cutAt (σ₃ rd) (trY rd) k).g.V.heap b = none) :
    (cutAt (σ₃ rd) (trY rd) (k + 1)).g.V.heap b = none := by
  by_cases hk : k < 6
  · rw [cut_viewY rd (k + 1) (by omega)]; rw [cut_viewY rd k (by omega)] at h
    match k, hk with
    | 0, _ | 2, _ | 4, _ | 5, _ => exact h
    | 1, _ | 3, _ => exact freeObj_mono _ _ b h
  · have hl : (trY rd).length = 6 := rfl
    rw [cutAt, List.take_of_length_le (by omega)]; rw [cutAt, List.take_of_length_le (by omega)] at h
    exact h

/-- No writer is in flight along it. -/
theorem cut_nowriterY (rd : ByteReader) :
    ∀ u ∈ σ₃ rd :: (trY rd).map RunStep.post, ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu w
  simp only [trY, stY, trThree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [σ₃, σ₄, σ₅, τ₆, τ₇, τ₈, τ₉]

/-- **The layout obligations at each of the call's steps** (`OwnLayOb`, no
array exempt). -/
theorem ob_trY (rd : ByteReader) :
    ∀ pre post c p u₁, trY rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ₃ rd) pre) u₁ := by
  intro pre post c p u₁ e
  have e₀ : cutAt (σ₃ rd) (trY rd) pre.length = RunStep.last (σ₃ rd) pre := by
    rw [cutAt, e, List.take_left]
  have e₁ : cutAt (σ₃ rd) (trY rd) (pre.length + 1) = u₁ := by
    rw [cutAt, e, List.take_length_add_append, List.take_succ_cons, List.take_zero,
      RunStep.last_append]
  have hmem := RunStep.last_mem_cuts (σ₃ rd) pre (⟨true, c, p, u₁⟩ :: post)
  rw [← e] at hmem
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w hw => absurd hw (cut_nowriterY rd _ hmem w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [← e₀] at h; rw [← e₁, cut_monoY rd _ b h] at h₁; cases h₁

/-- **The window on the three-run trace** (`SeqRD.window_acct` from the
open release reached from entry, `cutE₃`; `DelWalk.erase_eq` pins the
window's spine to `spErase0` once erased): the account at every cut, the
exit's included, over the erased `spErase0`; the cut invariant at the cut
before the exit at the phase `del 0x40` at the window's cursor; and at the
exit at `idle`. -/
theorem window_three {rd : ByteReader} (hV : V₀.WF A rd) :
    (∀ k ≤ 5, AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase0.map DelEdge.erase) k) ∧
      (∃ (i : Nat) (E W : List Nat),
        PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) E W (.del 0x40 i) (τ₈ rd)) ∧
      ∃ E W : List Nat,
        PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) E W (.base .idle) (τ₉ rd) := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, -, hdel, hidle, hacc, -⟩ :=
    SeqRD.window_acct (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
      (W := []) (seqY₀ rd hV) (seqY₁ rd hV) (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
      (fun pre post c' p' u₁ _ _ e _ => ob_trY rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (by have := cutE₃ hV; rwa [endW_E] at this)
  have w0 := walk0 (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at w0; exact hw.done_prefix hd w0 hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨hd, hsp⟩ := hw.erase_eq w0 hr hr
  have hf4 : ∀ e ∈ sp.take 4, e.isFinish = false := by
    intro e he
    have he' : e.erase ∈ (spErase0.map DelEdge.erase).take 4 := by
      rw [← hsp, ← List.map_take]; exact List.mem_map_of_mem he
    rw [← DelEdge.isFinish_erase]
    revert he'; generalize e.erase = e'; intro he'; revert e'; decide
  refine ⟨fun k hk => ?_, ⟨_, _, _, hdel 4 hf4⟩, ⟨_, _, hidle hd⟩⟩
  have hA := hacc k (by simpa [trThree] using hk)
  rwa [hsp] at hA

/-- **The account holds on both spines**: at every cut of the three-run
trace, the exit's included, `AccountAt` holds over the erased `spErase0`,
and so over the erased `spErase2`. -/
theorem account_three {rd : ByteReader} (hV : V₀.WF A rd) :
    ∀ k ≤ 5, AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase0.map DelEdge.erase) k ∧
      AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase2.map DelEdge.erase) k := fun k hk =>
  ⟨(window_three hV).1 k hk, spines_erase_eq ▸ (window_three hV).1 k hk⟩

/-- The trace's first four steps: to the cut before the exit. -/
def trP (rd : ByteReader) : List RunStep := (trThree rd).take 4

/-- **To the cut before the exit, reading the outer finish as the erase of
run `0`** (`SeqRD`): the call's run at `0`. -/
theorem seqP₀ (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A [] (fun _ => False) (fun _ => False) (fun _ => False) tid (fun _ => 0)
      (GRunS.endW [] (σ₃ rd) [stY rd]) (.del 0x40 0) (σ₄ rd) (trP rd) (.del 0x40 0) :=
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) <|
  .env (envStartZ₅ rd hV) (.inr ⟨.push, 0x40, 0, 1, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e]), ⟨_, rfl⟩, rfl⟩) <|
  .env (envFreeZ₆ rd hV) (.inr ⟨.touch 0, 0x40, 1, 1, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e]), ⟨by simp [τ₆], e, rfl⟩, rfl⟩) <|
  .env (envFinOuter rd) (.inr ⟨.erase 0, 0x40, 1, 0, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e]), ⟨rfl, rfl⟩, rfl⟩) <|
  .done _ _ _

/-- **And reading it as the erase of run `2`**: the call's run at `1`. -/
theorem seqP₁ (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A [] (fun _ => False) (fun _ => False) (fun _ => False) tid (fun _ => 0)
      (GRunS.endW [] (σ₃ rd) [stY rd]) (.del 0x40 0) (σ₄ rd) (trP rd) (.del 0x40 1) :=
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) <|
  .env (envStartZ₅ rd hV) (.inr ⟨.push, 0x40, 0, 1, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e]), ⟨_, rfl⟩, rfl⟩) <|
  .env (envFreeZ₆ rd hV) (.inr ⟨.touch 0, 0x40, 1, 1, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e]), ⟨by simp [τ₆], e, rfl⟩, rfl⟩) <|
  .env (envFinOuter rd) (.inr ⟨.erase 2, 0x40, 1, 1, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e]), ⟨rfl, rfl⟩, rfl⟩) <|
  .done _ _ _

/-- The cut invariant at the cut before the exit, from either sequencing
(`SeqRD.phase` from the open release, `cutE₃`). -/
theorem cut_before_exit {rd : ByteReader} (hV : V₀.WF A rd) {i : Nat}
    (hp : SeqRD A [] (fun _ => False) (fun _ => False) (fun _ => False) tid (fun _ => 0)
      (GRunS.endW [] (σ₃ rd) [stY rd]) (.del 0x40 0) (σ₄ rd) (trP rd) (.del 0x40 i)) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (GRunS.endW [] (σ₃ rd) (stY rd :: trP rd)) (.del 0x40 i) (τ₈ rd) := by
  have hF : SeqRD A [] (fun _ => False) (fun _ => False) (fun _ => False) tid (fun _ => 0) []
      (.base (.rel 0x40 (-1) false)) (σ₃ rd) (stY rd :: trP rd) (.del 0x40 i) :=
    (GRunS.SeqOn.append_iff (tr₁ := [stY rd])).mpr ⟨_, seqY₀ rd hV, hp⟩
  have ext : ∀ {pre post : List RunStep} {x : RunStep}, stY rd :: trP rd = pre ++ x :: post →
      trY rd = pre ++ x :: (post ++ (trThree rd).drop 4) := by
    intro pre post x e
    rw [show trY rd = (stY rd :: trP rd) ++ (trThree rd).drop 4 from rfl, e, List.append_assoc,
      List.cons_append]
  exact SeqRD.phase hF (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
    (fun pre post c' p' u₁ _ _ e _ => ob_trY rd pre _ c' p' u₁ (ext e))
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (by have := cutE₃ hV; rwa [endW_E] at this)

/-- **The cut invariant at both cursors and at `idle`**: at the cut before
the exit, with three equal runs, the cut invariant holds at `del 0x40 0`
(the outer finish read as the erase of run `0`) and at `del 0x40 1` (as
the erase of run `2`), so `RecordOKAt`, `RunPublic` and `RunBytes` hold at
both cursors; at the exit it holds at `idle` (`window_three`). -/
theorem three_cuts {rd : ByteReader} (hV : V₀.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
        (GRunS.endW [] (σ₃ rd) (stY rd :: trP rd)) (.del 0x40 0) (τ₈ rd) ∧
      PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) []
        (GRunS.endW [] (σ₃ rd) (stY rd :: trP rd)) (.del 0x40 1) (τ₈ rd) ∧
      (∃ r, (τ₈ rd).g.dels[0]? = some r ∧ RunPublic (τ₈ rd).g r) ∧
      (∃ r, (τ₈ rd).g.dels[1]? = some r ∧ RunPublic (τ₈ rd).g r) ∧
      ∃ E W : List Nat,
        PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) E W (.base .idle) (τ₉ rd) := by
  have c₀ := cut_before_exit hV (seqP₀ rd hV)
  have c₁ := cut_before_exit hV (seqP₁ rd hV)
  obtain ⟨r₀, h₀, p₀, -⟩ := c₀.2.2.2.2.2.2
  obtain ⟨r₁, h₁, p₁, -⟩ := c₁.2.2.2.2.2.2
  exact ⟨c₀, c₁, ⟨r₀, h₀, p₀⟩, ⟨r₁, h₁, p₁⟩, (window_three hV).2.2⟩

/-- **Non-vacuous at the exit and before it**: the account at the last
cut before the exit puts the call's run at some index, and at the exit
cut drains it; the one free is `Y`'s, at its full slot count `0`. -/
theorem account_three_read {rd : ByteReader} (hV : V₀.WF A rd) :
    (∃ j : Nat, (cutAt (σ₄ rd) (trThree rd) 4).g.dels[j]? = some e) ∧
      runOf ⟨some (0x40, 0), [], none⟩ ((spErase2.map DelEdge.erase).take 5) = e ∧
      ∃ o : Obj, (cutAt (σ₄ rd) (trThree rd) 0).g.V.heap 0x40 = some o ∧
        (runOf ⟨some (0x40, 0), [], none⟩ ((spErase2.map DelEdge.erase).take 0)).active =
          some (0x40, (delRefs o.2).length) := by
  obtain ⟨j, hj⟩ := (account_three hV 4 (by decide)).2.run (by decide)
  exact ⟨⟨j, by rw [hj]; rfl⟩, (account_three hV 5 (by decide)).2.drained ⟨.finish 0, by decide, rfl⟩,
    (account_three hV 5 (by decide)).2.freeFull 0 tid 0x40 (by decide) rfl⟩

end ThreeCut

/-! ## A free, then a reuse of the address -/

section Reuse

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- An allocator step of the other threads, with nothing in flight: what it
changes, or produces a reference to, was absent before it or is one the
other threads reach, and an object it adds holds no references. -/
theorem envTA {c p : Nat → Nat} {s s' : RunState}
    (step : EnvStepX A Ψ Q P (fun _ => 0) c p s.g s'.g)
    (hm : s.g.marks = []) (hm' : s'.g.marks = []) (hp : s.g.pend = []) (hp' : s'.g.pend = [])
    (hL : s.g.L = []) (hL' : s'.g.L = []) (hmine : s'.mine = s.mine) (hz : ∀ q, s.mine q = 0)
    (hc : ∀ q, c q ≤ s.g.held q) (htok : ∀ b, ¬ s.mineTok b) (htok' : ∀ b, ¬ s.hfTok b)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hacc : ∀ x, (s.g.Changed s'.g x ∨ 0 < p x) →
      s.g.V.heap x = none ∨ OtherAccessible (fun _ => 0) s x)
    (hgrow : ∀ x o', s'.g.V.heap x = some o' →
      s.g.V.heap x = some o' ∨ (s.g.V.heap x = none ∧ o'.2.refs = []))
    (hcw : s'.callWin = s.callWin := by rfl) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) c p s s' where
  step := step
  notCall q := by
    rw [GState.markHeld_nil hm', hz]; have := hc q; omega
  notPending q := by
    rw [GState.markHeld_nil hm', hz, hL]
    have := hc q; simp only [List.count_nil, GState.pendHeld, hp', List.map_nil, List.sum_nil]; omega
  mine_eq := hmine
  access x hx := (hacc x hx).imp_right .inl
  stores x o' y hx hlt := by
    rcases hgrow x o' hx with h | ⟨-, hr⟩
    · rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · rw [hr] at hlt; simp at hlt
  notHeld x _ _ _ _ := by rw [hz]
  visibleGain x o o' y ho ho' hlt _ _ := by
    rcases hgrow x o' ho' with h | ⟨h, -⟩
    · rw [h] at ho; cases ho; exact absurd hlt (Nat.lt_irrefl _)
    · rw [h] at ho; cases ho
  mineTok_eq := hmt
  hfTok_eq := hht
  tokens b h := by rcases h with h | h; exact absurd h (htok b); exact absurd h (htok' b)
  staleRule _ _ _ _ hne := absurd (by rw [hL, hL']) hne
  reserved _ h := absurd h (GState.not_reserved_nil hm _)
  newReserved _ h := absurd h (GState.not_reserved_nil hm' _)
  writerFrame _ h _ := by simp [GState.writers, hp] at h
  callMarks := by rw [hm, hm']
  pend_eq := .inl (by rw [hp, hp'])
  pendFrame := GState.PendKept.of_nil hp
  callChecks _ := by rw [hp, hp']
  callWriters _ _ := by rw [hp, hp']
  checkAccess _ _ h := by rw [hp, hp'] at h; exact absurd h (Nat.lt_irrefl _)
  callWin := hcw
  callWinRec _ _ _ _ := by rw [hp, hp']
  noCallLoan _ _ := by rw [hp, hp']

/-- The fresh box adopted at `0x40`. -/
abbrev Y' : Obj := LeanObjectModelTests.RelySteps.box 1

/-- The view after another thread's allocation of the block at `0x40`,
`Y`'s freed address. -/
def W₁ : AllocView := { V₂ with pending := (0x40, 16) :: V₂.pending }

/-- The view after its adoption of the block as a fresh box `Y'`. -/
def W₂ : AllocView := W₁.publish 0x40 Y'

/-- The threads' references after the adoption: `Y'`'s one. -/
def held₅ : Nat → Nat := fun q => held₄ q + single 0x40 q - Y'.2.refs.count q

/-- After the allocation: the block's token the other thread's. -/
def ρ₁ (rd : ByteReader) : RunState :=
  ⟨⟨W₁, setRcBytes rd 0, held₄, [], [], [e, e], [(0x40, 16)], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- The bytes after the header's initialization: `Y'`'s count word `1`. -/
def rdY (rd : ByteReader) : ByteReader := setRcBytes (setRcBytes rd 0) 1

/-- After the initialization of the block's count word. -/
def ρᵢ (rd : ByteReader) : RunState :=
  ⟨⟨W₁, rdY rd, held₄, [], [], [e, e], [(0x40, 16)], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the adoption: `Y'` at `0x40`. -/
def ρ₂ (rd : ByteReader) : RunState :=
  ⟨⟨W₂, rdY rd, held₅, [], [], [e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the call's exit at its run `0`. -/
def ρ₃ (rd : ByteReader) : RunState :=
  ⟨⟨W₂, rdY rd, held₅, [], [], [e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

theorem apart₂ : V₂.Apart 0x40 16 := by
  refine ⟨fun a o h => ?_, by decide, by decide⟩
  rw [heap₂] at h
  have := LeanObjectModelTests.GlobalInv.mem_of_lookup h
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> left <;> decide

/-- **Another thread allocates the block at `0x40`** (`AllocStep.alloc`). -/
theorem allocR (rd : ByteReader) : AllocStep A (fun _ => 0) (fun _ => 0) (σ₅ rd).g (ρ₁ rd).g :=
  .alloc (p := 0x40) (n := 16) (by decide) (by decide) apart₂ rfl (fun _ _ => rfl) rfl rfl rfl rfl
    rfl rfl (show 0x40 < 2 ^ 48 by decide) (by decide)

/-- **It initializes the block's count word to `1`** (`AllocStep.init`). -/
theorem initR (rd : ByteReader) : AllocStep A (fun _ => 0) (fun _ => 0) (ρ₁ rd).g (ρᵢ rd).g :=
  .init (p := 0x40) (n := 16) (q := 0x40) (m := 4) (show (0x40, 16) ∈ [(0x40, 16)] by decide)
    (show (0x40, 16) ∈ W₁.pending by decide) (Nat.le_refl _) (by omega) rfl
    (LeanObjectModelTests.RelySteps.setRcBytes_writes _ 1) rfl rfl rfl rfl rfl rfl

/-- **And adopts it as `Y'`** (`AllocStep.adopt`). -/
theorem adoptR (rd : ByteReader) (hV : V₀.WF A rd) :
    AllocStep A (fun q => Y'.2.refs.count q) (single 0x40) (ρᵢ rd).g (ρ₂ rd).g :=
  .adopt (p := 0x40) (o := Y') (show (0x40, Y'.extent) ∈ [(0x40, 16)] by decide)
    (show (0x40, Y'.extent) ∈ W₁.pending by decide) rfl
    (hV.1.objAt (show V₀.heap 0x80 = some Y' from rfl)).2.1 rfl
    (fun q => by simp [Y', LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields]) rfl rfl
    rfl rfl rfl rfl (show ([] : List (Nat × Nat)) = [(0x40, 16)].erase (0x40, Y'.extent) by decide) rfl
    trivial

/-- The allocation, an `OtherStepT` step: no object changes. -/
theorem envAlloc (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₅ rd) (ρ₁ rd) :=
  envTA (.alloc (allocR rd) rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero (fun _ => Nat.zero_le _)
    (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      rcases h with (h | ⟨o, -, hb⟩) | h
      · exact absurd rfl h
      · exact absurd (fun _ _ _ => rfl) hb
      · exact absurd h (Nat.lt_irrefl 0))
    fun _ _ h => .inl h

/-- The initialization, an `OtherStepT` step: its bytes are in the block,
at no object. -/
theorem envInit (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (ρ₁ rd) (ρᵢ rd) :=
  envTA (.alloc (initR rd) rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero (fun _ => Nat.zero_le _)
    (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      refine .inl ?_
      rcases h with (h | hb) | h
      · exact absurd rfl h
      · have hx := GState.ByteChanged.eq_of_writes (y := 0x40) (LeanObjectModelTests.RelySteps.setRcBytes_writes _ 1)
          (fun z o hz _ => (apart₂.1 z o hz).imp (fun h => by omega) id) hb
        subst hx; rfl
      · exact absurd h (Nat.lt_irrefl 0))
    fun _ _ h => .inl h

/-- The adoption, an `OtherStepT` step: it adds `Y'` at the address `Y`
left, and produces its reference. -/
theorem envAdopt (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun q => Y'.2.refs.count q) (single 0x40) (ρᵢ rd) (ρ₂ rd) :=
  envTA (.alloc (adoptR rd hV) rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun q => by simp [Y', LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields])
    (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      refine .inl ?_
      by_cases hx : x = 0x40
      · subst hx; rfl
      · exfalso
        rcases h with (h | ⟨o, -, hb⟩) | h
        · exact h (by simp [ρᵢ, ρ₂, W₂, AllocView.publish, hx])
        · exact hb fun _ _ _ => rfl
        · simp [single, hx] at h)
    fun x o' h => by
      by_cases hx : x = 0x40
      · subst hx
        refine .inr ⟨rfl, ?_⟩
        have : o' = Y' := by simpa [ρ₂, W₂, AllocView.publish] using h.symm
        subst this; decide
      · exact .inl (by simpa [ρᵢ, ρ₂, W₂, AllocView.publish, hx] using h)

/-- The call's exit at its run `0`. -/
theorem finR (rd : ByteReader) : OwnDelFinish A tid 0 (ρ₂ rd) (ρ₃ rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace from the cut after the call's start: its free of `Y`, the
other thread's allocation, header initialization and adoption at `0x40`,
the call's exit. -/
def trR (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, fun _ => 0, fun _ => 0, ρ₁ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, ρᵢ rd⟩,
    ⟨false, fun q => Y'.2.refs.count q, single 0x40, ρ₂ rd⟩, ⟨true, fun _ => 0, fun _ => 0, ρ₃ rd⟩]

/-- Its spine: the allocator steps leave the list. -/
def spR : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .keep 0, .env .keep 0, .env .keep 0, .finish 0]

/-- **The walk.** -/
theorem walkR (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trR rd) spR :=
  .loop (freeY rd hV) <|
  .env ⟨_, envAlloc (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [ρ₁, e])) rfl rfl <|
  .env ⟨_, envInit (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [ρ₁, e]) (by simp [ρᵢ, e])) rfl rfl <|
  .env ⟨_, envAdopt (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [ρᵢ, e]) (by simp [ρ₂, e])) rfl rfl <|
  .finish (finR rd)

/-- **The address is reused**: absent after the call's free of `Y`, and
present again, as `Y'`, in the final heap. -/
theorem address_reused (rd : ByteReader) :
    (cutAt (σ₄ rd) (trR rd) 1).g.V.heap 0x40 = none ∧
      (cutAt (σ₄ rd) (trR rd) (trR rd).length).g.V.heap 0x40 = some Y' :=
  ⟨rfl, rfl⟩

/-- **The address-based statement fails**: "no address the call frees is
in the final heap" is false at `0x40`. -/
theorem address_statement_fails (rd : ByteReader) :
    ¬ ∀ m j i₁ t a' : Nat, spR[m]? = some (DelEdge.loop j (.free i₁ t a')) →
      (cutAt (σ₄ rd) (trR rd) (trR rd).length).g.V.heap a' = none := fun h => by
  have := h 0 0 0 tid 0x40 rfl
  rw [(address_reused rd).2] at this; cases this

/-- **The lifetime statement holds** (`DelWalk.free_lifetimes_ne`): no
lifetime the call frees is live at the final cut. -/
theorem lifetime_statement (rd : ByteReader) (hV : V₀.WF A rd) :
    ∀ m j i₁ t a' : Nat, spR[m]? = some (DelEdge.loop j (.free i₁ t a')) → ∀ b b',
      liveAt (σ₄ rd) (trR rd) a' m = some b →
      liveAt (σ₄ rd) (trR rd) a' (trR rd).length = some b' → b ≠ b' := by
  intro m j i₁ t a' hm b b' hb hb'
  have hlt : m < (trR rd).length := by
    have := (List.getElem?_eq_some_iff.mp hm).1; simpa [spR, trR] using this
  exact (walkR (Ψ := []) (Q := fun _ => True) (P := fun _ => True) rd hV).free_lifetimes_ne hlt hm
    hb hb'

/-- **Two lifetimes at one address**: `Y`'s, present from the trace's
first cut, the one the call's free is charged to, and `Y'`'s, born at
cut `4`. -/
theorem lifetimes_two (rd : ByteReader) :
    lifetimeAt (σ₄ rd) (trR rd) 0x40 0 = some ⟨0x40, 0⟩ ∧
      lifetimeAt (σ₄ rd) (trR rd) 0x40 4 = some ⟨0x40, 4⟩ ∧
      lifetimeAt (σ₄ rd) (trR rd) 0x40 5 = some ⟨0x40, 4⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- **Nothing the call frees is charged to `Y'`**: the one free on the
spine is charged to `Y`'s lifetime `⟨0x40, 0⟩`. -/
theorem free_charged (rd : ByteReader) :
    ∀ m j i₁ t a' : Nat, spR[m]? = some (DelEdge.loop j (.free i₁ t a')) →
      lifetimeAt (σ₄ rd) (trR rd) a' m = some ⟨0x40, 0⟩ := by
  intro m j i₁ t a' hm
  rcases m with _ | _ | _ | _ | _ | m <;> simp [spR] at hm
  obtain ⟨-, -, -, rfl⟩ := hm; rfl

/-- At the reuse: `Y'`'s lifetime is not `Y`'s, though the address is. -/
theorem reuse_ne (rd : ByteReader) :
    lifetimeAt (σ₄ rd) (trR rd) 0x40 0 ≠ lifetimeAt (σ₄ rd) (trR rd) 0x40 4 := by
  rw [(lifetimes_two rd).1, (lifetimes_two rd).2.1]; decide

end Reuse

/-! ## The reuse, under the cut invariant -/

section ReuseCut

open LeanObjectModelTests.DelPhaseEntry (cutE₃)

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The reuse trace after the start** (`SeqRD`): the call's free, the other
thread's allocation, initialization and adoption (each a `keep`), the call's
exit. -/
theorem seqR₁ (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) (GRunS.endW [] (σ₃ rd) [stY rd]) (.del 0x40 0) (σ₄ rd)
      (trR rd) (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) <|
  .env (envAlloc rd) (.inr ⟨.keep, 0x40, 0, 0, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [ρ₁, e]), rfl, rfl⟩) <|
  .env (envInit rd) (.inr ⟨.keep, 0x40, 0, 0, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [ρ₁, e]) (by simp [ρᵢ, e]), rfl, rfl⟩) <|
  .env (envAdopt rd hV) (.inr ⟨.keep, 0x40, 0, 0, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [ρᵢ, e]) (by simp [ρ₂, e]), rfl, rfl⟩) <|
  .own (.inr (.inr (.inr ⟨0x40, 0, rfl, rfl, rfl, rfl, finR rd⟩)))
    (fun _ h => by simp [ρ₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, ρ₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, ρ₂] at hw) (.done _ _ _)

/-- The whole reuse trace from the open release. -/
def trYR (rd : ByteReader) : List RunStep := stY rd :: trR rd

/-- At each of the call's steps no address gains an object (the adoption is
the other thread's). -/
theorem own_monoR (rd : ByteReader) {c p : Nat → Nat} {u₁ : RunState} :
    ∀ k, (trYR rd)[k]? = some ⟨true, c, p, u₁⟩ → ∀ b,
      (cutAt (σ₃ rd) (trYR rd) k).g.V.heap b = none →
      (cutAt (σ₃ rd) (trYR rd) (k + 1)).g.V.heap b = none
  | 0, _, _, h => h
  | 1, _, b, h => freeObj_mono V₁ 0x40 b h
  | 2, hk, _, _ | 3, hk, _, _ | 4, hk, _, _ => by simp [trYR, trR] at hk
  | 5, _, _, h => h
  | _ + 6, hk, _, _ => by simp [trYR, trR] at hk

/-- No writer is in flight along it. -/
theorem cut_nowriterR (rd : ByteReader) :
    ∀ u ∈ σ₃ rd :: (trYR rd).map RunStep.post, ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu w
  simp only [trYR, stY, trR, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [σ₃, σ₄, σ₅, ρ₁, ρᵢ, ρ₂, ρ₃]

/-- **The layout obligations at each of the call's steps** (`OwnLayOb`). -/
theorem ob_trYR (rd : ByteReader) :
    ∀ pre post c p u₁, trYR rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ₃ rd) pre) u₁ := by
  intro pre post c p u₁ e
  have e₀ : cutAt (σ₃ rd) (trYR rd) pre.length = RunStep.last (σ₃ rd) pre := by
    rw [cutAt, e, List.take_left]
  have e₁ : cutAt (σ₃ rd) (trYR rd) (pre.length + 1) = u₁ := by
    rw [cutAt, e, List.take_length_add_append, List.take_succ_cons, List.take_zero,
      RunStep.last_append]
  have hk : (trYR rd)[pre.length]? = some ⟨true, c, p, u₁⟩ := by
    rw [e]; simp
  have hmem := RunStep.last_mem_cuts (σ₃ rd) pre (⟨true, c, p, u₁⟩ :: post)
  rw [← e] at hmem
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w hw => absurd hw (cut_nowriterR rd _ hmem w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [← e₀] at h; rw [← e₁, own_monoR rd _ hk b h] at h₁; cases h₁

/-- **The account across the reuse** (`SeqRD.window_acct` from the open
release, `AccountAt.freeOnce` at the exit cut): the call's free of `Y`, at
edge `0`, is charged to the lifetime born at cut `0`; `Y'` at the same
address at the exit is the lifetime born at cut `4`; and the account
separates them. -/
theorem account_reuse {rd : ByteReader} (hV : V₀.WF A rd) :
    AccountAt (σ₄ rd) (trR rd) 0x40 (spR.map DelEdge.erase) 5 ∧
      liveAt (σ₄ rd) (trR rd) 0x40 0 = some 0 ∧ liveAt (σ₄ rd) (trR rd) 0x40 5 = some 4 ∧
      (0 : Nat) ≠ 4 := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, -, -, -, hacc, -⟩ :=
    SeqRD.window_acct (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
      (W := []) (seqY₀ rd hV) (seqR₁ rd hV) (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
      (fun pre post c' p' u₁ _ _ e _ => ob_trYR rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (by have := cutE₃ hV; rwa [endW_E] at this)
  have wR := walkR (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at wR; exact hw.done_prefix hd wR hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨-, hsp⟩ := hw.erase_eq wR hr hr
  have hA := hacc 5 (by simp [trR])
  rw [hsp] at hA
  exact ⟨hA, rfl, rfl, hA.freeOnce 0 5 tid 0x40 0 4 (by decide) (Nat.le_refl _) rfl rfl rfl⟩

end ReuseCut

/-! ## A retirement is a death -/

section Retire

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- `Z`, at `0x80`. -/
abbrev bZ : Obj := LeanObjectModelTests.RelySteps.box 1

/-- The threads' references after `Z`'s retirement. -/
def held₆ : Nat → Nat := fun q => held₄ q + bZ.2.refs.count q - single 0x80 q

/-- After another thread's retirement of `Z` (`AllocStep.retire`): its
block back to the thread's raw tokens. -/
def κ₁ (rd : ByteReader) : RunState :=
  ⟨⟨V₂.retire 0x80 bZ.extent, setRcBytes rd 0, held₆, [], [], [e, e], [(0x80, bZ.extent)], [], [], []⟩,
    mine₁, fun _ => False, fun _ => False, none⟩

/-- After the call's exit at its run `0`. -/
def κ₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₂.retire 0x80 bZ.extent, setRcBytes rd 0, held₆, [], [], [e], [(0x80, bZ.extent)], [], [], []⟩,
    mine₁, fun _ => False, fun _ => False, none⟩

/-- **Another thread retires `Z`** (`AllocStep.retire`). -/
theorem retireZ (rd : ByteReader) (hV : V₀.WF A rd) :
    AllocStep A (single 0x80) (fun q => bZ.2.refs.count q) (σ₅ rd).g (κ₁ rd).g :=
  .retire (p := 0x80) (o := bZ) rfl rfl (by show 1 ≤ held₄ 0x80; rw [held₄Z]; exact Nat.le_refl 1)
    (show (0x80, bZ.extent) ∈ V₂.blocks by decide) (StaleOnly.nil _) (fun _ h => by cases h) rfl rfl
    rfl rfl rfl rfl rfl rfl ((wf₂ hV).1.objAt rfl)

/-- The retirement, an `OtherStepT` step: it changes `Z` alone, which the
other thread holds. -/
theorem envRetire (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x80) (fun q => bZ.2.refs.count q) (σ₅ rd) (κ₁ rd) :=
  envTA (.alloc (retireZ rd hV) rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero single_le_held₄
    (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      by_cases hx : x = 0x80
      · subst hx
        refine .inr (.root (.inl ?_))
        show mine₁ 0x80 + 0 + GState.parkedHeld _ 0x80 + 0 < held₄ 0x80
        simp [σ₅, mine₁_zero, GState.parkedHeld, GState.markHeld, GState.pendHeld, held₄Z]
      · exfalso
        rcases h with (h | ⟨o, -, hb⟩) | h
        · exact h (by simp [σ₅, κ₁, AllocView.retire, LeanHeap.erase, hx])
        · exact hb fun _ _ _ => rfl
        · simp [bZ, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields] at h)
    fun x o' h => .inl (by
      by_cases hx : x = 0x80
      · subst hx; simp [κ₁, AllocView.retire, LeanHeap.erase] at h
      · simpa [σ₅, κ₁, AllocView.retire, LeanHeap.erase, hx] using h)

/-- The call's exit at its run `0`. -/
theorem finK (rd : ByteReader) : OwnDelFinish A tid 0 (κ₁ rd) (κ₂ rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace from the cut after the call's start: its free of `Y`, the
other thread's retirement of `Z`, the call's exit. -/
def trK (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, single 0x80, fun q => bZ.2.refs.count q, κ₁ rd⟩,
    ⟨true, fun _ => 0, fun _ => 0, κ₂ rd⟩]

/-- **The walk.** -/
theorem walkK (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trK rd)
      [.loop 0 (.free 0 tid 0x40), .env .keep 0, .finish 0] :=
  .loop (freeY rd hV) <|
  .env ⟨_, envRetire (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [κ₁, e])) rfl rfl <|
  .finish (finK rd)

/-- **The retirement ends `Z`'s lifetime**: present, with the lifetime
`⟨0x80, 0⟩`, until the retirement, after which `liveAt` is `none`. -/
theorem retire_death (rd : ByteReader) :
    lifetimeAt (σ₄ rd) (trK rd) 0x80 1 = some ⟨0x80, 0⟩ ∧ liveAt (σ₄ rd) (trK rd) 0x80 2 = none ∧
      liveAt (σ₄ rd) (trK rd) 0x80 3 = none :=
  ⟨rfl, rfl, rfl⟩

end Retire

/-! ## The retirement, under the cut invariant -/

section RetireCut

open LeanObjectModelTests.DelPhaseEntry (cutE₃)

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The retirement trace after the start** (`SeqRD`): the call's free,
the other thread's retirement of `Z` (a `keep`), the call's exit. -/
theorem seqK₁ (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) (GRunS.endW [] (σ₃ rd) [stY rd]) (.del 0x40 0) (σ₄ rd)
      (trK rd) (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) <|
  .env (envRetire rd hV) (.inr ⟨.keep, 0x40, 0, 0, rfl, rfl,
      rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [κ₁, e]), rfl, rfl⟩) <|
  .own (.inr (.inr (.inr ⟨0x40, 0, rfl, rfl, rfl, rfl, finK rd⟩)))
    (fun _ h => by simp [κ₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, κ₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, κ₁] at hw) (.done _ _ _)

/-- The whole retirement trace from the open release. -/
def trYK (rd : ByteReader) : List RunStep := stY rd :: trK rd

/-- At each of the call's steps no address gains an object. -/
theorem own_monoK (rd : ByteReader) {c p : Nat → Nat} {u₁ : RunState} :
    ∀ k, (trYK rd)[k]? = some ⟨true, c, p, u₁⟩ → ∀ b,
      (cutAt (σ₃ rd) (trYK rd) k).g.V.heap b = none →
      (cutAt (σ₃ rd) (trYK rd) (k + 1)).g.V.heap b = none
  | 0, _, _, h => h
  | 1, _, b, h => freeObj_mono V₁ 0x40 b h
  | 2, hk, _, _ => by simp [trYK, trK] at hk
  | 3, _, _, h => h
  | _ + 4, hk, _, _ => by simp [trYK, trK] at hk

/-- No writer is in flight along it. -/
theorem cut_nowriterK (rd : ByteReader) :
    ∀ u ∈ σ₃ rd :: (trYK rd).map RunStep.post, ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu w
  simp only [trYK, stY, trK, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [σ₃, σ₄, σ₅, κ₁, κ₂]

/-- **The layout obligations at each of the call's steps** (`OwnLayOb`). -/
theorem ob_trYK (rd : ByteReader) :
    ∀ pre post c p u₁, trYK rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ₃ rd) pre) u₁ := by
  intro pre post c p u₁ e
  have e₀ : cutAt (σ₃ rd) (trYK rd) pre.length = RunStep.last (σ₃ rd) pre := by
    rw [cutAt, e, List.take_left]
  have e₁ : cutAt (σ₃ rd) (trYK rd) (pre.length + 1) = u₁ := by
    rw [cutAt, e, List.take_length_add_append, List.take_succ_cons, List.take_zero,
      RunStep.last_append]
  have hk : (trYK rd)[pre.length]? = some ⟨true, c, p, u₁⟩ := by
    rw [e]; simp
  have hmem := RunStep.last_mem_cuts (σ₃ rd) pre (⟨true, c, p, u₁⟩ :: post)
  rw [← e] at hmem
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w hw => absurd hw (cut_nowriterK rd _ hmem w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [← e₀] at h; rw [← e₁, own_monoK rd _ hk b h] at h₁; cases h₁

/-- **The account across the retirement** (`SeqRD.window_acct` from the
open release): the account holds at the exit cut, and the cut invariant
there at `idle`, with `Z`'s lifetime ended at the retirement. -/
theorem account_retire {rd : ByteReader} (hV : V₀.WF A rd) :
    AccountAt (σ₄ rd) (trK rd) 0x40
        ([.loop 0 (.free 0 tid 0x40), .env .keep 0, .finish 0].map DelEdge.erase) 3 ∧
      (∃ E W : List Nat,
        PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) E W (.base .idle) (κ₂ rd)) ∧
      liveAt (σ₄ rd) (trK rd) 0x80 3 = none := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, -, -, hidle, hacc, -⟩ :=
    SeqRD.window_acct (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
      (W := []) (seqY₀ rd hV) (seqK₁ rd hV) (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
      (fun pre post c' p' u₁ _ _ e _ => ob_trYK rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (by have := cutE₃ hV; rwa [endW_E] at this)
  have wK := walkK (Ψ := []) (Q := fun _ => False) (P := fun _ => False) rd hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at wK; exact hw.done_prefix hd wK hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨hd, hsp⟩ := hw.erase_eq wK hr hr
  have hA := hacc 3 (by simp [trK])
  rw [hsp] at hA
  exact ⟨hA, ⟨_, _, hidle hd⟩, rfl⟩

end RetireCut

end LeanObjectModelTests.DelAccount

/-! ## The hand-off, order 2: the other thread drops first -/

namespace LeanObjectModelTests.DelAccountHandoff

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun LeanObjectModelTests.DelRecord LeanObjectModelTests.DelPhase

private abbrev A : AddrProfile := .aarch64_va48

/-- The call's start, and the steps after `DelPhase`'s pop: the popped
child's free and the exit. -/
def stStart (rd : ByteReader) : RunStep := ⟨true, single 0x400, fun _ => 0, σ (m₁ rd)⟩
def stFreeL (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₁₂ rd)⟩
def stFinL (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₁₃ rd)⟩

/-- The trace after the start: the skips and the test at `0xC0`, the split
increment, the commit, the test of `0x100` at `-2`, the other thread's
drop of it to `-1`, the exhausting add, the root's free, the pop, the
child's free and the exit. -/
def trRest (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ (m₂ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₃ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (m₄ rd)⟩, stChk rd, stLand rd, stCommit rd, stCheckL rd,
    stDropL rd, stFinalL rd, stFreeR rd, stPopL rd, stFreeL rd, stFinL rd]

/-- The whole trace from the open release. -/
def trM (rd : ByteReader) : List RunStep := stStart rd :: trRest rd

section Run
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- **The start** (`SeqRD`, one step). -/
theorem seqStart {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) [stStart rd]
      (.del 0x400 0) :=
  .own (.inr (.inl ⟨0x400, -1, false, rfl, rfl, ownStartM hV⟩)) (fun _ h => by simp [σ, m₀] at h)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₀, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₀, PendingOp.writer?] at hw) (.done _ _ _)

/-- The root's free, the pop, the child's free and the exit. -/
theorem tlEnd {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₉ rd))
      [stFreeR rd, stPopL rd, stFreeL rd, stFinL rd] (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (freeR hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₉] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₉] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₉] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (popL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₁₀] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₀] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (freeL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₁₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₁] at hw) <|
  .own (.inr (.inr (.inr ⟨0x400, 0, rfl, rfl, rfl, rfl,
      .finish finishL ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)))
    (fun _ h => by simp [σ, m₁₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁₂] at hw) (.done _ _ _)

/-- **The rest of the run, to the exit** (`SeqRD`). -/
theorem seqRest {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) (GRunS.endW [] (σ (m₀ rd)) [stStart rd]) (.del 0x400 0)
      (σ (m₁ rd)) (trRest rd) (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw) <|
  tlChk hV <| tlLand hV <| tlDrop hV <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (finalL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₈] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₈] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₈] at hw) (tlEnd hV)

end Run

/-- The views at the trace's cuts. -/
def views : List AllocView := [Va, Va, Va, Va, Va, Va, Vb, Va, Va, Vd, Vd, Ve, Ve, Vf, Vf]

theorem cut_view (rd : ByteReader) : ∀ k, k < 15 → (cutAt (σ (m₀ rd)) (trM rd) k).g.V = views.getD k Va
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

/-- No view along the trace gains an object. -/
theorem views_mono : ∀ k, k < 14 → ∀ b, (views.getD k Va).heap b = none → (views.getD (k + 1) Va).heap b = none := by
  have hE : ∀ b, Vd.heap b = none → Ve.heap b = none := fun b h => by
    simp only [Ve, AllocView.freeObj, LeanHeap.erase]; split
    · rfl
    · exact h
  have hF : ∀ b, Ve.heap b = none → Vf.heap b = none := fun b h => by
    simp only [Vf, AllocView.freeObj, LeanHeap.erase]; split
    · rfl
    · exact h
  intro k hk b h
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact HM_none h
  | 10, _ => exact hE b h
  | 11, _ => exact h
  | 12, _ => exact hF b h
  | 13, _ => exact h

theorem cut_mono (rd : ByteReader) (k b : Nat)
    (h : (cutAt (σ (m₀ rd)) (trM rd) k).g.V.heap b = none) :
    (cutAt (σ (m₀ rd)) (trM rd) (k + 1)).g.V.heap b = none := by
  by_cases hk : k < 14
  · rw [cut_view rd (k + 1) (by omega)]; rw [cut_view rd k (by omega)] at h
    exact views_mono k hk b h
  · have hl : (trM rd).length = 14 := rfl
    rw [cutAt, List.take_of_length_le (by omega)]; rw [cutAt, List.take_of_length_le (by omega)] at h
    exact h

/-- No writer is in flight along the trace. -/
theorem cut_nowriter (rd : ByteReader) :
    ∀ u ∈ σ (m₀ rd) :: (trM rd).map RunStep.post, ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu w
  simp only [trM, trRest, stStart, stChk, stLand, stCommit, stCheckL, stDropL, stFinalL, stFreeR,
    stPopL, stFreeL, stFinL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp [σ, m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃, q₁]

/-- **The layout obligations at each of the call's steps** (`OwnLayOb`, no
array exempt): no cut gains an object, and no writer is in flight. -/
theorem ob_trM (rd : ByteReader) :
    ∀ pre post c p u₁, trM rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ (m₀ rd)) pre) u₁ := by
  intro pre post c p u₁ e
  have e₀ : cutAt (σ (m₀ rd)) (trM rd) pre.length = RunStep.last (σ (m₀ rd)) pre := by
    rw [cutAt, e, List.take_left]
  have e₁ : cutAt (σ (m₀ rd)) (trM rd) (pre.length + 1) = u₁ := by
    rw [cutAt, e, List.take_length_add_append, List.take_succ_cons, List.take_zero,
      RunStep.last_append]
  have hmem := RunStep.last_mem_cuts (σ (m₀ rd)) pre (⟨true, c, p, u₁⟩ :: post)
  rw [← e] at hmem
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_, fun w hw => absurd hw (cut_nowriter rd _ hmem w),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [← e₀] at h; rw [← e₁, cut_mono rd _ b h] at h₁; cases h₁

section Walk
variable {Ψ : RetPolicy} {Q P : Nat → Prop}

/-- The spine: the call's labels, and `keep` edits at the other thread's
three steps. -/
def spM : List DelEdge :=
  [.loop 0 (.skip 0 tid 0x400 0 0x40 0), .loop 0 (.skip 0 tid 0x400 1 0x80 SD),
    .loop 0 (.check 0 tid 0x400 2 0xC0 SD1), .env .keep 0, .env .keep 0,
    .loop 0 (.commit 0 tid 0x400 2 0xC0), .loop 0 (.check 0 tid 0x400 3 0x100 (-2)), .env .keep 0,
    .loop 0 (.finalMT 0 tid 0x400 3 0x100), .loop 0 (.free 0 tid 0x400), .loop 0 (.pop 0 tid 0x100),
    .loop 0 (.free 0 tid 0x100), .finish 0]

/-- **The walk over the trace after the start.** -/
theorem walkM {rd : ByteReader} (hV : Va.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ (m₁ rd)) (trRest rd) spM :=
  .loop (loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl) <|
  .env ⟨_, envChk (cw := fun _ => False) hV⟩ (fun _ => ⟨by simp [σ, q₁, m₄], rfl, rfl⟩) rfl rfl <|
  .env ⟨_, envLand (cw := fun _ => False) hV⟩ (fun _ => ⟨by simp [σ, q₁, m₄, m₅], rfl, rfl⟩) rfl rfl <|
  .loop (loopM rfl rfl rfl (commitS hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkL hV) rfl rfl rfl rfl) <|
  .env ⟨_, envDropL (cw := fun _ => False) hV⟩ (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl <|
  .loop (loopM rfl rfl rfl (finalL hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeR hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (popL hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (freeL hV) rfl rfl rfl rfl) <|
  .finish (.finish finishL ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end Walk

/-! ## The open release, reached from entry -/

/-- At entry: no release in flight, the call holding the root `R`. -/
def mE (rd : ByteReader) : GState :=
  ⟨Va, rd, heldOf ((0x400, 1) :: hA), [], [], [], [], [], [], []⟩

/-- The call's one reference at entry, to `R`. -/
def mineE : Nat → Nat := heldOf [(0x400, 1)]

/-- The entry state. -/
def σE (rd : ByteReader) : RunState := ⟨mE rd, mineE, fun _ => False, fun _ => False, none⟩

theorem mineE_eq (q : Nat) : mineE q = single 0x400 q := by
  by_cases h : q = 0x400
  · subst h; decide
  · have hb : (q == 0x400) = false := beq_false_of_ne h
    simp [mineE, heldOf, List.lookup, hb, single, h]

theorem mineE_le (q : Nat) : mineE q ≤ heldOf ((0x400, 1) :: hA) q := by
  by_cases h : q = 0x400
  · subst h; decide
  · rw [mineE_eq]; simp [single, h]

/-- **The discipline at entry**: no release in flight, the call holding
`R`, the other threads the children. -/
theorem discEH (rd : ByteReader) : Discipline (fun _ => False) (fun _ => 0) (σE rd) where
  noCallLoan _ h := by simp [σE, mE] at h
  inv := ⟨globalCount_of_check (l := lM (-1) SD1 (-2)) (hl := (0x400, 1) :: hA) (L := []) (D := [])
    (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => mineE_le q
  committed q := by
    rw [GState.markHeld_nil rfl]
    show mineE q + 0 + 0 + 0 + 0 ≤ heldOf ((0x400, 1) :: hA) q
    have := mineE_le q
    omega
  pendWF := ⟨fun a => by simp [σE, mE, GState.pendAcq], fun op h => by simp [σE, mE] at h,
    List.nodup_nil, fun _ h => (nomatch h), fun _ h => nomatch h⟩
  pendPublic := GState.pendPublic_of_marks
  winNotQ _ _ _ _ h := by simp [σE, mE] at h
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (lM (-1) SD1 (-2))
  threadLocal := (RunState.threadLocal_of_ofList (s := σE fun _ => none) (hf := fun _ => 0)
    (lM (-1) SD1 (-2))).of_eq
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σE, mE])
  pendingEdge := .of_noWriters rfl fun _ _ => by simp [σE, mE]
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

/-- **The cut invariant at entry** (`PhaseCut.of_idle`), no array exempt. -/
theorem cutEH₀ {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] [] (.base .idle) (σE rd) :=
  PhaseCut.of_idle ((DisciplineS.iff_nil rfl).mpr (discEH rd))
    (RunState.LaidE.nil_iff.mpr (RunState.Laid.of_laid hV.laid)) (fun _ h => nomatch h)
    ⟨List.nodup_nil, by simp [σE, mE], by simp [σE, mE], by simp [σE, mE, Va, VM]⟩

/-- **The call's test of `R` at `-1`** (`OwnRel.check`): the release opens,
at `DelPhase`'s opening cut. -/
theorem checkR {rd : ByteReader} (hV : Va.WF A rd) :
    OwnRel A tid (fun _ => 0) [] (.check 0x400 (-1)) (fun _ => 0) (fun _ => 0) (σE rd) (σ (m₀ rd)) :=
  .check (o := R (-1)) (by decide) (by simp [GState.releasers, σE, mE]) List.not_mem_nil rfl rfl
    (hV.countWordAt rfl) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (show 1 ≤ mineE 0x400 by decide) (funext fun q => by show 0 = mineE q - single 0x400 q; rw [mineE_eq]; omega)
    (.root (.inl (by simp [σE, mineE, heldOf]))) (GState.callIdle_nil rfl)
    (fun _ h => by simp [GState.writers, σE, mE] at h) rfl rfl rfl rfl

/-- The test's step. -/
def stCheckR (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (m₀ rd)⟩

/-- **From entry to the open release** (`SeqRD`, one step). -/
theorem seqCheckR {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base .idle) (σE rd) [stCheckR rd]
      (.base (.rel 0x400 (-1) false)) :=
  .own (.inl ⟨.idle, .rel 0x400 (-1) false, rfl, rfl, .inr (.inl ⟨0x400, -1, false, rfl, rfl, checkR hV⟩)⟩)
    (fun _ h => by simp [σE, mE] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σE, mE] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σE, mE] at hw) (.done _ _ _)

/-- **The cut invariant at the open release, from entry** (`SeqRD.phase`):
`DelPhase.cut₀`'s cut, reached by the call's test from an idle entry. -/
theorem cutEH {rd : ByteReader} (hV : Va.WF A rd) :
    PhaseCut A (fun _ => False) (fun _ => False) tid (fun _ => 0) [] []
      (.base (.rel 0x400 (-1) false)) (σ (m₀ rd)) := by
  have := SeqRD.phase (Ψ := []) (Q₀ := fun _ => False) (seqCheckR hV) (fun _ h => h)
    (fun _ h => h.elim) (fun _ => [])
    (fun pre post c p s₁ _ _ e _ => by
      rcases pre with _ | ⟨st, pre⟩
      · simp only [stCheckR, List.nil_append, List.cons.injEq, RunStep.mk.injEq] at e
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := e
        refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_,
          fun w h => by simp [RunStep.last, σE, mE] at h, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        change Va.heap b = none at h
        change Va.heap b = some o at h₁
        rw [h] at h₁; cases h₁
      · simp [stCheckR] at e)
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutEH₀ hV)
  exact this

/-- **The window's account on this trace** (`SeqRD.window_acct`, its
spine pinned to `spM` by `DelWalk.erase_eq`): the frees are the root
followed by the activations, the claims a permutation of the activations,
and `AccountAt` holds at every cut, the exit's included. -/
theorem acctM {rd : ByteReader} (hV : Va.WF A rd) :
    (spineActs (spM.map DelEdge.erase)).filterMap DelAct.freeOf? =
        0x400 :: (spineActs (spM.map DelEdge.erase)).filterMap DelAct.activates? ∧
      ((spineActs (spM.map DelEdge.erase)).filterMap DelAct.claims?).Perm
        ((spineActs (spM.map DelEdge.erase)).filterMap DelAct.activates?) ∧
      ∀ k ≤ 13, AccountAt (σ (m₁ rd)) (trRest rd) 0x400 (spM.map DelEdge.erase) k := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, -, -, -, hacc, hexit⟩ :=
    SeqRD.window_acct (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
      (seqStart hV) (seqRest hV) (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
      (fun pre post c' p' u₁ _ _ e _ => ob_trM rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutEH hV)
  have wM := walkM (Ψ := []) (Q := fun _ => False) (P := fun _ => False) hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at wM; exact hw.done_prefix hd wM hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨hd, hsp⟩ := hw.erase_eq wM hr hr
  subst hd
  rw [← hsp]
  exact ⟨(hexit rfl).1, (hexit rfl).2, fun k hk => hacc k (by simp [trRest]; omega)⟩

/-- **Order 2, the account read off**: `0x100` is claimed once, by the
exhausting add (`finalMT`, the one discharge of it), activated by the pop,
and freed; the free is charged to its lifetime from the trace's first cut,
`⟨0x100, 0⟩`. -/
theorem handoff2 {rd : ByteReader} (hV : Va.WF A rd) :
    (spineActs (spM.map DelEdge.erase)).filterMap DelAct.claims? = [0x100] ∧
      (spineActs (spM.map DelEdge.erase)).filterMap DelAct.activates? = [0x100] ∧
      (spineActs (spM.map DelEdge.erase)).filterMap DelAct.freeOf? = [0x400, 0x100] ∧
      spM.countP (fun e => match e with | .loop _ (.finalMT _ _ _ _ w) => w == 0x100 | _ => false) = 1 ∧
      spM[11]? = some (.loop 0 (.free 0 tid 0x100)) ∧
      lifetimeAt (σ (m₁ rd)) (trRest rd) 0x100 11 = some ⟨0x100, 0⟩ := by
  refine ⟨by decide, by decide, by rw [(acctM hV).1]; decide, by decide, rfl, rfl⟩

/-- **Order 2, the pairing and the slots read off** (`AccountAt.paired`,
`slots`, `freeFull` at the exit cut): the exhausting add, label `5`, is
right after the call's test of `0x100` at the same source and slot, though
the other thread's drop lies between them on the spine; the discharged
slots are the root's four, all freed with it (the popped child has none);
the root's free finds it present with its four slots. -/
theorem handoff2_pairs {rd : ByteReader} (hV : Va.WF A rd) :
    (spineActs (spM.map DelEdge.erase))[4]?.bind DelAct.checks? = some (tid, 0x400, 3, 0x100) ∧
      (spineActs (spM.map DelEdge.erase)).filterMap DelAct.discharges? = expandSlots [(0x400, 4)] ∧
      ∃ o : Obj, (cutAt (σ (m₁ rd)) (trRest rd) 9).g.V.heap 0x400 = some o ∧ (delRefs o.2).length = 4 := by
  have hA := (acctM hV).2.2 13 (by decide)
  have htake : (spM.map DelEdge.erase).take 13 = spM.map DelEdge.erase := rfl
  obtain ⟨j', hj, hc⟩ := hA.paired 5 tid 0x400 3 0x100 (by rw [htake]; rfl)
  obtain rfl : j' = 4 := by omega
  refine ⟨by rwa [htake] at hc, ?_, ?_⟩
  · have := hA.slots
    rw [htake] at this
    rw [this]; decide
  · obtain ⟨o, ho, hact⟩ := hA.freeFull 9 tid 0x400 (by decide) rfl
    have h4 : (runOf ⟨some (0x400, 0), [], none⟩ ((spM.map DelEdge.erase).take 9)).active =
        some (0x400, 4) := by decide
    rw [h4] at hact
    simp only [Option.some.injEq, Prod.mk.injEq] at hact
    exact ⟨o, ho, hact.2.symm⟩

/-- **Counts at the sticky count** (`AccountAt.counts`, from the call's
test of `0xC0` to its commit): the interval's change at `0xC0` is the sum
of its edges' charges: the test's `0`, the other thread's passed test's
`0`, its landing's `-1` (`LEAN_RC_STICKY_DROP + 1` to
`LEAN_RC_STICKY_DROP`), and the commit's own `+1`, back to
`LEAN_RC_STICKY_DROP + 1`. In `m_rc` (`AccountAt.countWord`), the count
at the commit's cut is in the 32-bit range and the count word of `0xC0`
there is `rcBytes LEAN_RC_STICKY_DROP`; the call's test observed
`LEAN_RC_STICKY_DROP + 1`, the count at its cut (`AccountAt.observed`); in
`rawCount` (`AccountAt.counts_raw`, the invariant's reading, `0xC0` being
off the deletion set), the landing is one reference more and the commit
one fewer. -/
theorem sticky_counts {rd : ByteReader} (hV : Va.WF A rd) :
    rcAt (σ (m₁ rd)) (trRest rd) 0xC0 6 - rcAt (σ (m₁ rd)) (trRest rd) 0xC0 2 =
        ((List.range' 2 (6 - 2)).map (edgeDelta (σ (m₁ rd)) (trRest rd) (spM.map DelEdge.erase) 0xC0)).sum ∧
      (List.range' 2 (6 - 2)).map (edgeDelta (σ (m₁ rd)) (trRest rd) (spM.map DelEdge.erase) 0xC0) =
        [0, 0, -1, 1] ∧
      rcAt (σ (m₁ rd)) (trRest rd) 0xC0 5 = SD ∧
      RcRange (rcAt (σ (m₁ rd)) (trRest rd) 0xC0 5) ∧
      BytesAt (cutAt (σ (m₁ rd)) (trRest rd) 5).g.rd 0xC0 (rcBytes SD) ∧
      rcAt (σ (m₁ rd)) (trRest rd) 0xC0 2 = SD1 ∧
      ∃ n₄ n₅ n₆ : Nat, rawCount (rcAt (σ (m₁ rd)) (trRest rd) 0xC0 4) = some n₄ ∧
        rawCount (rcAt (σ (m₁ rd)) (trRest rd) 0xC0 5) = some n₅ ∧
        rawCount (rcAt (σ (m₁ rd)) (trRest rd) 0xC0 6) = some n₆ ∧
        (n₅ : Int) - n₄ = 1 ∧ (n₆ : Int) - n₅ = -1 := by
  have hp : ∀ n, 2 ≤ n → n ≤ 6 → ((cutAt (σ (m₁ rd)) (trRest rd) n).g.V.heap 0xC0).isSome := by
    intro n h₁ h₂
    match n, h₁, h₂ with
    | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ => rfl
  have h₄ : rcAt (σ (m₁ rd)) (trRest rd) 0xC0 4 = SD1 := rfl
  have h₅ : rcAt (σ (m₁ rd)) (trRest rd) 0xC0 5 = SD := rfl
  have h₆ : rcAt (σ (m₁ rd)) (trRest rd) 0xC0 6 = SD1 := rfl
  have r₄ : rawCount (rcAt (σ (m₁ rd)) (trRest rd) 0xC0 4) = some (-SD1).toNat := by
    rw [h₄]; exact rawCount_neg (by decide) (by decide)
  have r₅ : rawCount (rcAt (σ (m₁ rd)) (trRest rd) 0xC0 5) = some (-SD).toNat := by
    rw [h₅]; exact rawCount_neg (by decide) (by decide)
  have r₆ : rawCount (rcAt (σ (m₁ rd)) (trRest rd) 0xC0 6) = some (-SD1).toNat := by
    rw [h₆]; exact rawCount_neg (by decide) (by decide)
  have hcw := ((acctM hV).2.2 6 (by decide)).countWord 5 0 0xC0 (.commit 0 tid 0x400 2 0xC0)
    (by decide) rfl rfl
  refine ⟨((acctM hV).2.2 6 (by decide)).counts 2 (by decide) 0xC0 hp, ?_, h₅, hcw.1, ?_,
    ((acctM hV).2.2 6 (by decide)).observed 2 0 0xC0 SD1 (.check 0 tid 0x400 2 0xC0 SD1)
      (by decide) rfl rfl, _, _, _, r₄, r₅, r₆, ?_, ?_⟩
  · simp only [List.range', List.map_cons, List.map_nil, edgeDelta]
    rfl
  · have := hcw.2
    rw [h₅] at this; exact this
  · have := ((acctM hV).2.2 5 (by decide)).counts_raw (m := 4) (by decide)
      (fun n h₁ h₂ => hp n (by omega) (by omega)) (by rw [h₄]; decide) (by rw [h₅]; decide) r₄ r₅
    rw [this]; rfl
  · have := ((acctM hV).2.2 6 (by decide)).counts_raw (m := 5) (by decide)
      (fun n h₁ h₂ => hp n (by omega) (by omega)) (by rw [h₅]; decide) (by rw [h₆]; decide) r₅ r₆
    rw [this]; rfl

/-- **Per-label effects** (`OwnDelLoop.effect` at `OwnDelRun.runMT`'s loop
steps): each next state's ledger, view and deletion set are the label's
`lAfter`, `viewAfter` and `dAfter` of the state before, here: the skip at
the persistent child adds its `stale` entry alone, the skip at the frozen
child a `skippedDrop` before it; the commit moves `0xC0`'s count by `+1`;
the exhausting add puts `0x100` on the deletion set; the root's free
removes it from the heap, the deletion set and the ledger's sources; the
pop and the test leave all three. -/
theorem label_effects {rd : ByteReader} (hV : Va.WF A rd) :
    (m₂ rd).L = (m₁ rd).L ++ [.stale 0x400 0x40] ∧
      (m₃ rd).L = (m₂ rd).L ++ [.skippedDrop 0x80, .stale 0x400 0x80] ∧
      (m₄ rd).L = (m₃ rd).L ∧ (m₄ rd).V = (m₃ rd).V ∧ (m₄ rd).D = (m₃ rd).D ∧
      (m₆ rd).V.heap.rcOf 0xC0 = (m₅ rd).V.heap.rcOf 0xC0 + 1 ∧
      (m₉ rd).D = 0x100 :: (m₈ rd).D ∧
      (m₁₀ rd).V.heap 0x400 = none ∧ (m₁₀ rd).D = (m₉ rd).D.erase 0x400 ∧
      (m₁₀ rd).L = (m₉ rd).L.filter (fun x => x.src ≠ some 0x400) ∧
      (m₁₁ rd).V = (m₁₀ rd).V ∧ (m₁₁ rd).D = (m₁₀ rd).D ∧ (m₁₁ rd).L = (m₁₀ rd).L := by
  obtain ⟨_, hS, hF, hC, -, hCm, -, -, hFin, hFr, hP, -, -⟩ := runMT hV
  obtain ⟨-, -, -, -, -, hLS, -⟩ := hS.effect
  obtain ⟨-, -, -, -, -, hLF, -⟩ := hF.effect
  obtain ⟨-, -, -, hVC, hDC, hLC, -⟩ := hC.effect
  obtain ⟨-, -, -, hVCm, -, -, -⟩ := hCm.effect
  obtain ⟨-, -, -, -, hDFin, -, -⟩ := hFin.effect
  obtain ⟨-, -, -, hVFr, hDFr, hLFr, -⟩ := hFr.effect
  obtain ⟨-, -, -, hVP, hDP, hLP, -⟩ := hP.effect
  simp only [σ] at hLS hLF hVC hDC hLC hVCm hDFin hVFr hDFr hLFr hVP hDP hLP
  refine ⟨?_, ?_, hLC, hVC, hDC, ?_, hDFin, ?_, hDFr, hLFr, hVP, hDP, hLP⟩
  · rw [hLS]; rfl
  · rw [hLF]; rfl
  · rw [hVCm]; rfl
  · rw [hVFr]; simp [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase]

end LeanObjectModelTests.DelAccountHandoff

/-! ## The hand-off, order 1: the call commits first -/

namespace LeanObjectModelTests.DelAccountHandoff1

open LeanObjectModel LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.OwnDelRun LeanObjectModelTests.DelRecord LeanObjectModelTests.DelPhase
open LeanObjectModelTests.DelAccountHandoff (stStart seqStart cutEH)

private abbrev A : AddrProfile := .aarch64_va48

/-- The other thread. -/
abbrev tU : Nat := 3

/-- The empty run. -/
def e₀ : DelRun := ⟨none, [], none⟩

/-- The views after the other thread's free of `0x100`, then the call's of
the root. -/
def VU : AllocView := Vd.freeObj 0x100
def VU' : AllocView := VU.freeObj 0x400

/-- The bytes after the other thread's start: `0x100`'s count word `0`. -/
def rdU (rd : ByteReader) : ByteReader := wr (rd₄ rd) 0x100 (rcBytes 0)

/-- After the call's commit at `0x100`: `-2` to `-1`, the root's slots
done. -/
def ω₈ (rd : ByteReader) : GState :=
  ⟨Vd, rd₄ rd, heldOf hB, L₄, [0x400], [⟨some (0x400, 4), [], none⟩], [], [], [], []⟩
/-- After the other thread's start at `0x100`, at `-1` (a push). -/
def ω₉ (rd : ByteReader) : GState :=
  ⟨Vd, rdU rd, heldOf hC, L₄, [0x100, 0x400], [⟨some (0x100, 0), [], none⟩, ⟨some (0x400, 4), [], none⟩],
    [], [], [], []⟩
/-- After its free of `0x100`. -/
def ω₁₀ (rd : ByteReader) : GState :=
  ⟨VU, rdU rd, heldOf hC, L₄, [0x400], [e₀, ⟨some (0x400, 4), [], none⟩], [], [], [], []⟩
/-- After its finish (`erase 0`, the call's run back at `0`). -/
def ω₁₁ (rd : ByteReader) : GState :=
  ⟨VU, rdU rd, heldOf hC, L₄, [0x400], [⟨some (0x400, 4), [], none⟩], [], [], [], []⟩
/-- After the call's free of the root. -/
def ω₁₂ (rd : ByteReader) : GState := ⟨VU', rdU rd, heldOf hC, L₅, [], [e₀], [], [], [], []⟩
/-- After the call's exit. -/
def ω₁₃ (rd : ByteReader) : GState := ⟨VU', rdU rd, heldOf hC, L₅, [], [], [], [], [], []⟩

/-- `decide` on a goal about these states, their fields unfolded. -/
syntax "wdec" : tactic
macro_rules
  | `(tactic| wdec) => `(tactic| first
    | (dsimp only [m₇, ω₈, ω₉, ω₁₀, ω₁₁, ω₁₂, ω₁₃, σ, e₀, VU, VU']; decide)
    | decide)

section Steps
variable {rd : ByteReader} (hV : Va.WF A rd)
include hV

/-- **The call commits at `0x100`** (`commit`): `-2` to `-1`, one landed. -/
theorem commitL : DelStepAt A (.commit 0 tid 0x400 3 0x100) (fun _ => 0) (m₇ rd) (ω₈ rd) :=
  .commit (r := ⟨some (0x400, 3), [], some (tid, 0x100)⟩) (o := R (-1)) (ow := box (-2)) rfl rfl rfl
    rfl (by wdec) rfl (by wdec) (by wdec) (cwM ((hW₃ hV).countWordAt rfl) (by decide))
    (apartM (hW₃ hV) rfl)
    (rcUpd (o := box (-2)) rfl rfl
      (by show VM (-1) SD1 (-1) = (⟨(HM (-1) SD1 (-2)).setRc 0x100 (-1), [], blocksM⟩ : AllocView)
          rw [setRc_3]; rfl))
    rfl rfl rfl rfl rfl

/-- **The other thread starts its deletion at `0x100`** (`start`, a push):
its drop of its reference at `-1`. -/
theorem startU : DelStepAt A (.start tU 0x100) (single 0x100) (ω₈ rd) (ω₉ rd) :=
  .start (a := 0x100) (o := box (-1)) rfl (by wdec) (fun _ _ => ⟨nofun, nofun⟩) (by decide)
    (by wdec) (by wdec) (fun x => List.count_eq_zero.2 (by simp [ω₈, L₄, L₃, L₂])) (cwM ((hW₄ hV).countWordAt rfl) (by decide))
    ⟨16, by wdec⟩ rfl (wr_rc _ _ _) (fun _ => wr_at _ _ _) (fun h => absurd h (by decide))
    (funext fun q => by show heldOf hC q = heldOf hB q - single 0x100 q; rw [held_dropL q]; rfl) rfl rfl rfl rfl

omit hV in
theorem rdU_eq {x : Nat} (h : 0x100 + 4 ≤ x) : rdU rd x = rd₄ rd x :=
  wr_writes _ _ _ x (.inr (by rw [show (rcBytes 0).length = 4 by decide]; exact h))

/-- **It frees `0x100`**, childless. -/
theorem freeU : DelStepAt A (.free 0 tU 0x100) (fun _ => 0) (ω₉ rd) (ω₁₀ rd) := by
  have hO := (hW₄ hV).1.objAt (show (VM 0 SD1 (-1)).heap 0x100 = some (box (-1)) from rfl)
  exact .free (k := 0) (r := ⟨some (0x100, 0), [], none⟩) (o := box (-1)) rfl rfl rfl rfl rfl
    (by
      unfold DelFreeRead
      refine ⟨hO.2.1, fun _ => fun i hi => ?_, trivial⟩
      show rdU rd _ = _
      rw [rdU_eq (by unfold Layout.offOther; omega)]; exact hO.topBytes i hi)
    ⟨16, by wdec⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨box (-1), 16, rfl, by wdec, rfl, fun _ _ => rfl⟩ rfl (by wdec) (by wdec) rfl rfl

omit hV in
/-- **It finishes its deletion** (`erase 0`). -/
theorem finU : DelStepAt A (.finish 0 tU) (fun _ => 0) (ω₁₀ rd) (ω₁₁ rd) :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The call frees the root**, its slots done. -/
theorem freeR₁ : DelStepAt A (.free 0 tid 0x400) (fun _ => 0) (ω₁₁ rd) (ω₁₂ rd) :=
  .free (k := 4) (r := ⟨some (0x400, 4), [], none⟩) (o := R (-1)) rfl rfl rfl rfl (by wdec)
    (by unfold DelFreeRead; exact ⟨wfR hV, fun h => absurd h (by decide), trivial⟩)
    ⟨40, by wdec⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨R (-1), 40, rfl, by wdec, rfl, fun _ _ => rfl⟩ rfl (by wdec) (by wdec) rfl rfl

omit hV in
/-- **The call's exit.** -/
theorem finR₁ : DelStepAt A (.finish 0 tid) (fun _ => 0) (ω₁₂ rd) (ω₁₃ rd) :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

end Steps

section Env
variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- Another thread's step with nothing in flight and the ledger kept: what
it changes is reached by the other threads or, for a deletion's step, from
an object being deleted, and it only shrinks the heap. -/
theorem envTL {c : Nat → Nat} {s s' : RunState}
    (step : EnvStepX A Ψ Q P (fun _ => 0) c (fun _ => 0) s.g s'.g)
    (hm : s.g.marks = []) (hm' : s'.g.marks = []) (hp : s.g.pend = []) (hp' : s'.g.pend = [])
    (hLL : s'.g.L = s.g.L) (hinc : ∀ q, s.g.L.count (.incPending q) = 0)
    (hmine : s'.mine = s.mine) (hz : ∀ q, s.mine q = 0)
    (hc : ∀ q, c q ≤ s.g.held q) (htok : ∀ b, ¬ s.mineTok b) (htok' : ∀ b, ¬ s.hfTok b)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hacc : ∀ x, s.g.Changed s'.g x →
      OtherAccessible (fun _ => 0) s x ∨ (DelStep A c s.g s'.g ∧ DelAccess s x))
    (hshrink : ∀ x o', s'.g.V.heap x = some o' → s.g.V.heap x = some o')
    (hcw : s'.callWin = s.callWin := by rfl) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) c (fun _ => 0) s s' where
  step := step
  notCall q := by
    rw [GState.markHeld_nil hm', hz]; have := hc q; omega
  notPending q := by
    rw [GState.markHeld_nil hm', hz]
    have := hc q
    simp only [GState.pendHeld, GState.winHeld, hp, hp', hLL, hinc q, List.map_nil, List.sum_nil]
    omega
  mine_eq := hmine
  access x hx := by
    rcases hx with hx | hx
    · rcases hacc x hx with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact absurd hx (Nat.lt_irrefl 0)
  stores x o' y hx hlt := by
    rw [hshrink x o' hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ _ := by rw [hz]
  visibleGain x o o' y ho ho' hlt _ _ := by
    rw [hshrink x o' ho'] at ho; cases ho; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := hmt
  hfTok_eq := hht
  tokens b h := by rcases h with h | h; exact absurd h (htok b); exact absurd h (htok' b)
  staleRule _ _ _ _ hne := absurd (by rw [hLL]) hne
  reserved _ h := absurd h (GState.not_reserved_nil hm _)
  newReserved _ h := absurd h (GState.not_reserved_nil hm' _)
  writerFrame _ h _ := by simp [GState.writers, hp] at h
  callMarks := by rw [hm, hm']
  pend_eq := .inl (by rw [hp, hp'])
  pendFrame := GState.PendKept.of_nil hp
  callChecks _ := by rw [hp, hp']
  callWriters _ _ := by rw [hp, hp']
  checkAccess _ _ h := by rw [hp, hp'] at h; exact absurd h (Nat.lt_irrefl _)
  callWin := hcw
  callWinRec _ _ _ _ := by rw [hp, hp']
  noCallLoan _ _ := by rw [hp, hp']

theorem incL₄ (q : Nat) : L₄.count (.incPending q) = 0 :=
  List.count_eq_zero.2 (by simp [L₄, L₃, L₂])

/-- Only `0x100` changes at the other thread's start: its count word. -/
theorem changed_start {rd : ByteReader} {x : Nat} (h : (ω₈ rd).Changed (ω₉ rd) x) : x = 0x100 := by
  rcases h with h | h
  · exact absurd rfl h
  · exact h.eq_of_writes (wr_rc _ _ _) fun z o hz hne =>
      apart_100 z o (by rw [← heapM_ne_100 (-1) hne]; exact hz) hne

/-- **The other thread's start, an `OtherStepT` step**: it changes
`0x100`'s count word, which it holds. -/
theorem envStartU {rd : ByteReader} (hV : Va.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x100) (fun _ => 0) (σ (ω₈ rd)) (σ (ω₉ rd)) := by
  have hst : EnvStepX A Ψ Q P (fun _ => 0) (single 0x100) (fun _ => 0) (σ (ω₈ rd)).g (σ (ω₉ rd)).g :=
    .del (startU hV).toDelStep rfl rfl rfl rfl
  have hacc : ∀ x, (σ (ω₈ rd)).g.Changed (σ (ω₉ rd)).g x →
      OtherAccessible (fun _ => 0) (σ (ω₈ rd)) x ∨
        (DelStep A (single 0x100) (σ (ω₈ rd)).g (σ (ω₉ rd)).g ∧ DelAccess (σ (ω₈ rd)) x) := by
    intro x h
    obtain rfl := changed_start h
    refine .inl (.root (.inl ?_))
    show 0 + 0 + GState.parkedHeld (ω₈ rd) 0x100 + L₄.count (.incPending 0x100) < heldOf hB 0x100
    rw [incL₄]; simp only [GState.parkedHeld, GState.markHeld, GState.pendHeld, ω₈]; decide
  exact envTL (s := σ (ω₈ rd)) (s' := σ (ω₉ rd)) hst rfl rfl rfl rfl rfl incL₄ (by simp only [σ])
    (fun _ => rfl) single_le_hB (fun _ h => h) (fun _ h => h) (by simp only [σ]) (by simp only [σ]) hacc
    (fun _ _ h => h) (by simp only [σ])

/-- **Its free of `0x100`, an `OtherStepT` step**: of an object being
deleted. -/
theorem envFreeU {rd : ByteReader} (hV : Va.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ (ω₉ rd)) (σ (ω₁₀ rd)) :=
  envTL (.del (freeU hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl incL₄ rfl (fun _ => rfl)
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      have hx : x = 0x100 := by
        rcases h with h | ⟨o, -, hb⟩
        · refine Classical.byContradiction fun hne => h ?_
          show (Vd.heap.erase 0x100) x = Vd.heap x
          simp [LeanHeap.erase, hne]
        · exact absurd (fun _ _ _ => rfl) hb
      subst hx; exact .inr ⟨(freeU hV).toDelStep, .root List.mem_cons_self⟩)
    fun x o' h => by
      change (Vd.heap.erase 0x100) x = some o' at h
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact h

/-- **Its finish, an `OtherStepT` step**: it changes no object. -/
theorem envFinU {rd : ByteReader} :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ (ω₁₀ rd)) (σ (ω₁₁ rd)) :=
  envTL (.del finU.toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl incL₄ rfl (fun _ => rfl)
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (GState.not_changed rfl rfl x)) fun _ _ h => h

end Env

/-- The steps after the call's test of `0x100`: its commit, the other
thread's start, free and finish at `0x100`, the call's free of the root and
its exit. -/
def stCommitL (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (ω₈ rd)⟩
def stStartU (rd : ByteReader) : RunStep := ⟨false, single 0x100, fun _ => 0, σ (ω₉ rd)⟩
def stFreeU (rd : ByteReader) : RunStep := ⟨false, fun _ => 0, fun _ => 0, σ (ω₁₀ rd)⟩
def stFinU (rd : ByteReader) : RunStep := ⟨false, fun _ => 0, fun _ => 0, σ (ω₁₁ rd)⟩
def stFreeR₁ (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (ω₁₂ rd)⟩
def stFinR₁ (rd : ByteReader) : RunStep := ⟨true, fun _ => 0, fun _ => 0, σ (ω₁₃ rd)⟩

/-- The trace after the start. -/
def trRest₁ (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ (m₂ rd)⟩, ⟨true, fun _ => 0, fun _ => 0, σ (m₃ rd)⟩,
    ⟨true, fun _ => 0, fun _ => 0, σ (m₄ rd)⟩, stChk rd, stLand rd, stCommit rd, stCheckL rd,
    stCommitL rd, stStartU rd, stFreeU rd, stFinU rd, stFreeR₁ rd, stFinR₁ rd]

/-- The whole trace from the open release. -/
def trM₁ (rd : ByteReader) : List RunStep := stStart rd :: trRest₁ rd

section Run
variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- From the commit at `0x100` to the exit. -/
theorem tlEnd₁ {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x400 0) (σ (m₇ rd))
      [stCommitL rd, stStartU rd, stFreeU rd, stFinU rd, stFreeR₁ rd, stFinR₁ rd] (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (commitL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₇] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₇] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₇] at hw) <|
  .env (envStartU hV) (.inr ⟨.push, 0x400, 0, 1, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ⟨_, rfl⟩, rfl⟩) <|
  .env (envFreeU hV) (.inr ⟨.touch 0, 0x400, 1, 1, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
    ⟨by simp [σ, ω₉], _, rfl⟩, rfl⟩) <|
  .env envFinU (.inr ⟨.erase 0, 0x400, 1, 0, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (freeR₁ hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, ω₁₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, ω₁₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, ω₁₁] at hw) <|
  .own (.inr (.inr (.inr ⟨0x400, 0, rfl, rfl, rfl, rfl,
      .finish finR₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)))
    (fun _ h => by simp [σ, ω₁₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, ω₁₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, ω₁₂] at hw) (.done _ _ _)

/-- **The rest of the run, to the exit** (`SeqRD`). -/
theorem seqRest₁ {rd : ByteReader} (hV : Va.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) (GRunS.endW [] (σ (m₀ rd)) [stStart rd]) (.del 0x400 0)
      (σ (m₁ rd)) (trRest₁ rd) (.base .idle) :=
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₁] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₁] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₂] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₂] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₃] at hw) <|
  tlChk hV <| tlLand hV <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (commitS hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₅] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₅] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₅] at hw) <|
  .own (.inr (.inr (.inl ⟨0x400, 0, _, rfl, rfl, rfl, rfl, loopM rfl rfl rfl (checkL hV) rfl rfl rfl rfl⟩)))
    (fun _ h => by simp [σ, m₆] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₆] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ, m₆] at hw) (tlEnd₁ hV)

end Run

/-- The views at the trace's cuts. -/
def views₁ : List AllocView := [Va, Va, Va, Va, Va, Va, Vb, Va, Va, Vd, Vd, VU, VU, VU', VU']

theorem cut_view₁ (rd : ByteReader) :
    ∀ k, k < 15 → (cutAt (σ (m₀ rd)) (trM₁ rd) k).g.V = views₁.getD k Va
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

theorem views_mono₁ : ∀ k, k < 14 → ∀ b, (views₁.getD k Va).heap b = none →
    (views₁.getD (k + 1) Va).heap b = none := by
  have hE : ∀ b, Vd.heap b = none → VU.heap b = none := fun b h => by
    simp only [VU, AllocView.freeObj, LeanHeap.erase]; split
    · rfl
    · exact h
  have hF : ∀ b, VU.heap b = none → VU'.heap b = none := fun b h => by
    simp only [VU', AllocView.freeObj, LeanHeap.erase]; split
    · rfl
    · exact h
  intro k hk b h
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact HM_none h
  | 10, _ => exact hE b h
  | 11, _ => exact h
  | 12, _ => exact hF b h
  | 13, _ => exact h

theorem cut_mono₁ (rd : ByteReader) (k b : Nat)
    (h : (cutAt (σ (m₀ rd)) (trM₁ rd) k).g.V.heap b = none) :
    (cutAt (σ (m₀ rd)) (trM₁ rd) (k + 1)).g.V.heap b = none := by
  by_cases hk : k < 14
  · rw [cut_view₁ rd (k + 1) (by omega)]; rw [cut_view₁ rd k (by omega)] at h
    exact views_mono₁ k hk b h
  · have hl : (trM₁ rd).length = 14 := rfl
    rw [cutAt, List.take_of_length_le (by omega)]; rw [cutAt, List.take_of_length_le (by omega)] at h
    exact h

theorem cut_nowriter₁ (rd : ByteReader) :
    ∀ u ∈ σ (m₀ rd) :: (trM₁ rd).map RunStep.post, ∀ w, PendingOp.writer w ∉ u.g.pend := by
  intro u hu w
  simp only [trM₁, trRest₁, stStart, stChk, stLand, stCommit, stCheckL, stCommitL, stStartU, stFreeU,
    stFinU, stFreeR₁, stFinR₁, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp [σ, m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, ω₈, ω₉, ω₁₀, ω₁₁, ω₁₂, ω₁₃, q₁]

theorem ob_trM₁ (rd : ByteReader) :
    ∀ pre post c p u₁, trM₁ rd = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnLayOb A (fun _ => 0) [] [] (RunStep.last (σ (m₀ rd)) pre) u₁ := by
  intro pre post c p u₁ e
  have e₀ : cutAt (σ (m₀ rd)) (trM₁ rd) pre.length = RunStep.last (σ (m₀ rd)) pre := by
    rw [cutAt, e, List.take_left]
  have e₁ : cutAt (σ (m₀ rd)) (trM₁ rd) (pre.length + 1) = u₁ := by
    rw [cutAt, e, List.take_length_add_append, List.take_succ_cons, List.take_zero,
      RunStep.last_append]
  have hmem := RunStep.last_mem_cuts (σ (m₀ rd)) pre (⟨true, c, p, u₁⟩ :: post)
  rw [← e] at hmem
  refine ⟨(fun _ h => nomatch h), fun b o h h₁ => ?_,
    fun w hw => absurd hw (cut_nowriter₁ rd _ hmem w), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rw [← e₀] at h; rw [← e₁, cut_mono₁ rd _ b h] at h₁; cases h₁

section Walk
variable {Ψ : RetPolicy} {Q P : Nat → Prop}

/-- The spine: the call's labels; the other thread's push, its touch of
the run it pushed and its erase of it. -/
def spM₁ : List DelEdge :=
  [.loop 0 (.skip 0 tid 0x400 0 0x40 0), .loop 0 (.skip 0 tid 0x400 1 0x80 SD),
    .loop 0 (.check 0 tid 0x400 2 0xC0 SD1), .env .keep 0, .env .keep 0,
    .loop 0 (.commit 0 tid 0x400 2 0xC0), .loop 0 (.check 0 tid 0x400 3 0x100 (-2)),
    .loop 0 (.commit 0 tid 0x400 3 0x100), .env .push 1, .env (.touch 0) 1, .env (.erase 0) 0,
    .loop 0 (.free 0 tid 0x400), .finish 0]

/-- **The walk over the trace after the start.** -/
theorem walkM₁ {rd : ByteReader} (hV : Va.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ (m₁ rd)) (trRest₁ rd) spM₁ :=
  .loop (loopM rfl rfl rfl (skipP hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (skipF hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkS hV) rfl rfl rfl rfl) <|
  .env ⟨_, envChk (cw := fun _ => False) hV⟩ (fun _ => ⟨by simp [σ, q₁, m₄], rfl, rfl⟩) rfl rfl <|
  .env ⟨_, envLand (cw := fun _ => False) hV⟩ (fun _ => ⟨by simp [σ, q₁, m₄, m₅], rfl, rfl⟩) rfl rfl <|
  .loop (loopM rfl rfl rfl (commitS hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (checkL hV) rfl rfl rfl rfl) <|
  .loop (loopM rfl rfl rfl (commitL hV) rfl rfl rfl rfl) <|
  .env ⟨_, envStartU (cw := fun _ => False) hV⟩ (fun _ => ⟨rfl, rfl, rfl⟩) ⟨_, rfl⟩ rfl <|
  .env ⟨_, envFreeU (cw := fun _ => False) hV⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
    ⟨by simp [σ, ω₉], _, rfl⟩ rfl <|
  .env ⟨_, envFinU (cw := fun _ => False)⟩ (fun _ => ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl⟩ rfl <|
  .loop (loopM rfl rfl rfl (freeR₁ hV) rfl rfl rfl rfl) <|
  .finish (.finish finR₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end Walk

/-- **The window's account on this trace** (`SeqRD.window_acct`, its spine
pinned to `spM₁` by `DelWalk.erase_eq`). -/
theorem acctM₁ {rd : ByteReader} (hV : Va.WF A rd) :
    (spineActs (spM₁.map DelEdge.erase)).filterMap DelAct.freeOf? =
        0x400 :: (spineActs (spM₁.map DelEdge.erase)).filterMap DelAct.activates? ∧
      ((spineActs (spM₁.map DelEdge.erase)).filterMap DelAct.claims?).Perm
        ((spineActs (spM₁.map DelEdge.erase)).filterMap DelAct.activates?) ∧
      ∀ k ≤ 13, AccountAt (σ (m₁ rd)) (trRest₁ rd) 0x400 (spM₁.map DelEdge.erase) k := by
  obtain ⟨-, hr, d, tr₁, tr₂, sp, etr, hw, hend, -, -, -, hacc, hexit⟩ :=
    SeqRD.window_acct (Ψ := []) (Q₀ := fun _ => False) (Q := fun _ => False) (P := fun _ => False)
      (seqStart hV) (seqRest₁ hV) (fun _ h => h) (fun _ h => h.elim) (fun _ => [])
      (fun pre post c' p' u₁ _ _ e _ => ob_trM₁ rd pre post c' p' u₁ e)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (cutEH hV)
  have wM := walkM₁ (Ψ := []) (Q := fun _ => False) (P := fun _ => False) hV
  have h₂ : tr₂ = [] := by
    rcases hend with ⟨-, h₂⟩ | ⟨hd, -⟩
    · exact h₂
    · rw [etr] at wM; exact hw.done_prefix hd wM hr hr
  subst h₂
  rw [List.append_nil] at etr; subst etr
  obtain ⟨hd, hsp⟩ := hw.erase_eq wM hr hr
  subst hd
  rw [← hsp]
  exact ⟨(hexit rfl).1, (hexit rfl).2, fun k hk => hacc k (by simp [trRest₁]; omega)⟩

/-- **Order 1, the account read off**: the call's one commit at `0x100`
is charged `+1` (`-2` to `-1`, `AccountAt.counts` over its edge); the call
frees the root alone, claims and activates nothing; `0x100`'s lifetime
`⟨0x100, 0⟩`, present until the other thread's free of it, is not in the
call's frees. -/
theorem handoff1 {rd : ByteReader} (hV : Va.WF A rd) :
    (spineActs (spM₁.map DelEdge.erase)).filterMap DelAct.freeOf? = [0x400] ∧
      (spineActs (spM₁.map DelEdge.erase)).filterMap DelAct.claims? = [] ∧
      (spineActs (spM₁.map DelEdge.erase)).filterMap DelAct.activates? = [] ∧
      spM₁.countP (fun e => match e with | .loop _ (.commit _ _ _ _ w) => w == 0x100 | _ => false) = 1 ∧
      rcAt (σ (m₁ rd)) (trRest₁ rd) 0x100 8 - rcAt (σ (m₁ rd)) (trRest₁ rd) 0x100 7 =
        edgeDelta (σ (m₁ rd)) (trRest₁ rd) (spM₁.map DelEdge.erase) 0x100 7 ∧
      edgeDelta (σ (m₁ rd)) (trRest₁ rd) (spM₁.map DelEdge.erase) 0x100 7 = 1 ∧
      lifetimeAt (σ (m₁ rd)) (trRest₁ rd) 0x100 9 = some ⟨0x100, 0⟩ ∧
      liveAt (σ (m₁ rd)) (trRest₁ rd) 0x100 10 = none := by
  refine ⟨by rw [(acctM₁ hV).1]; decide, by decide, by decide, by decide, ?_, rfl, rfl, rfl⟩
  have := ((acctM₁ hV).2.2 8 (by decide)).counts 7 (by decide) 0x100 fun n h₁ h₂ => by
    match n, h₁, h₂ with
    | 7, _, _ | 8, _, _ => rfl
  simpa using this

end LeanObjectModelTests.DelAccountHandoff1
