/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySkips
public import LeanObjectModel.OwnStepS

/-!
# The call's own split drop, direct release groundwork (OPSPLIT 3, OP3-5 S1b)

The runtime's `lean_dec_ref_cold` (object.cpp:469-476) tests the
never-freed band (`lean_is_never_freed`) and then does its `fetch_add`,
so another thread's retain may move the count between the two. The rely
already models another thread's drop that way: a passed test parks one
reference in a `.release t a` record (`PendStepX.relCheck`,
EnvStepX.lean:333), whose add later lands (`PendStepX.relCommit`, 339);
at `-1` the rely instead closes the record (`PendStepX.relAbort`, 346)
and the object is freed by a separate whole drop or deletion. Here the
call's own drop of a multi-threaded count gets the same split, as a step
of the call's, except that at `-1` the record's erasure and the free are
one step (`final`):
- `RelAct`, **what a release step of the call's does**: open its record
  on `a` at the count `rcT` it read (`check a rcT`), land a nonfinal add
  (`commit a`), or land at `-1` and free (`final a`). The target and the
  observed count are indices, so a later relation can select them;
- `OwnRel A tid hf W act c p s s₁`, **the call's release step**, at the
  live writer index `W`: `check` is `relCheck` at `t = tid` with the
  observed count `rcT` and one of the call's references moved into the
  record (`mine - single a`, `held` fixed); `commit` is `relCommit` at
  `t = tid`, consuming exactly the record `.release tid a`; `final` erases
  that record and runs `lean_dec_ref_cold`'s free path in one step
  (`DecRefCold` at `-1`, its domain `DropPreGlobal` with the record's unit
  as `own := single a`), `mine` fixed. Every arm starts from a state where
  the call marks nothing (`CallIdle`), and runs with the call's get window
  closed before and after it (`noWin`, with the frame `callWin`): inside `lean_st_ref_get`'s window
  (src/runtime/io.cpp at the pin 4b0b4e96, lines 1531-1547, between the
  exchanges at 1539 and 1542) the call's thread runs only `inc(val)`, no
  release;
- `callRel tid g q`, the references the call's release records park;
- `RelFrame tid s s₁`, **another thread's edge leaves the call's releases
  alone**: for every target, the number of the call's release records,
  of deletions with `rel = some (tid, a)` and of failed markings'
  cleanup drops with `rel = some (tid, a)` are each unchanged;
- `ClosedEntry tid g`, **no release of the call's in flight**: `tid` is
  none of the three producers' releaser (`GState.releasers`).

Proved (not trusted): the check and the commit are `PendStepX` steps
(`OwnRel.check_pendStepX`, `OwnRel.commit_pendStepX`); the final's view,
bytes and ledger are `PrimX.decRefCold`'s (`OwnRel.final_primX`; the arm
also erases the record, which no `PrimX` step does); the accounting at
the check and the commit (the final's is in its fields: `held - single a`,
`mine` fixed) (`OwnRel.check_mine`, `check_pendHeld`, `check_callRel`,
`commit_held`, `commit_pendHeld`, `commit_callRel`); the check and the
commit keep the global invariant, the operations' well-formedness, every
undercountable bound and `DisciplineS.committed`'s sum
(`check_inv`, `commit_inv`, `check_pendWF`, `commit_pendWF`,
`check_keepsBound`, `commit_keepsBound`, `check_committed`,
`commit_committed`; the final's invariant is a field, `final_inv`); every arm keeps `CallIdle` and the counts of the
thread's increment checks (`OwnRel.idle`, `OwnRel.staleCheck_count`), so a
release step beside an open increment check of the call's fails
`GRunS.Seq`'s `seqCheck` guard (`OwnRel.not_seqCheck`); no check without
a reference of the call's (`OwnRel.check_mine_pos`), no landing without
the record (`OwnRel.commit_rec`, `OwnRel.final_rec`); an edge opening or
spending a release record of the call's, or tagging a deletion or a
cleanup for it, breaks `RelFrame` (`RelFrame.not_open`, `not_spend`,
`not_delTag`, `not_markTag`, and for the in-place tags of
`DelStep.scanCheck` and `MarkCleanup.spendCheck`, `not_delSet`,
`not_markSet`); and the
raw availability of each arm under its own-step premises
(`OwnRel.check_avail`, `commit_avail`, `final_avail`: the landing's
`RcUpdate` and the final's `DecRefCold` outcome supplied, as the merged
global theorems take them).

Not proved here: `DisciplineS` preservation for the new arms
(OP3-5-REL-DISC, STATUS). That, the phase-indexed edges over
`GRunS.SeqOn`, the opening certificate, the final's adapter to the atomic
drop, the embeddings and sequenced progress are OP3-5-REL's next part
(S1b′, STATUS).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- **What a release step of the call's does** (trusted, docs/TRUST.md;
OPSPLIT 3, OP3-5): open its record on `a` at the count `rcT` its test
read, land a nonfinal add, or land at `-1` and free. -/
inductive RelAct where
  | check (a : Nat) (rcT : Int)
  | commit (a : Nat)
  | final (a : Nat)
  deriving DecidableEq, Repr

/-- **The references the call's release records park** (trusted,
docs/TRUST.md): `PendingOp.parked` summed over the `.release tid _`
records in flight, with multiplicity. -/
def callRel (tid : Nat) (g : GState) (q : Nat) : Nat :=
  ((g.pend.filter fun op => match op with
    | .release t _ => t == tid
    | _ => false).map fun op => op.parked q).sum

/-- **The call's release step** (trusted, docs/TRUST.md; OPSPLIT 3,
OP3-5): the module docstring. `W` is the live writer index. -/
inductive OwnRel (A : AddrProfile) (tid : Nat) (hf : Nat → Nat) (W : List Nat) :
    RelAct → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop
  | check {s s₁ : RunState} {a : Nat} {rcT : Int} {o : Obj}
      (bound : tid < threadBound) (free : tid ∉ s.g.releasers) (notD : a ∉ s.g.D)
      (obj : s.g.V.heap a = some o) (obs : o.1.rc = rcT) (word : CountWordAt A s.g.V s.g.rd a)
      (lo : Layout.rcStickyDrop < rcT) (hi : rcT < 0)
      (V : s₁.g.V = s.g.V) (rd : s₁.g.rd = s.g.rd) (held : s₁.g.held = s.g.held)
      (L : s₁.g.L = s.g.L) (D : s₁.g.D = s.g.D) (dels : s₁.g.dels = s.g.dels)
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv) (marks : s₁.g.marks = s.g.marks)
      (pend : s₁.g.pend = .release tid a :: s.g.pend)
      (owned : 1 ≤ s.mine a) (mine : s₁.mine = fun q => s.mine q - single a q)
      (access : CallAccessible hf s a) (idle : s.g.CallIdle)
      (noWriter : ∀ w ∈ s.g.writers, w.dst ∉ W)
      (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok)
      (callWin : s₁.callWin = s.callWin) (noWin : s.callWin = none) :
      OwnRel A tid hf W (.check a rcT) (fun _ => 0) (fun _ => 0) s s₁
  | commit {s s₁ : RunState} {a : Nat} {o : Obj}
      (rec : .release tid a ∈ s.g.pend) (heldA : 1 ≤ s.g.held a) (notD : a ∉ s.g.D)
      (obj : s.g.V.heap a = some o) (lo : Layout.rcStuckSt < o.1.rc) (hi : o.1.rc < -1)
      (word : CountWordAt A s.g.V s.g.rd a) (apart : s.g.V.CountApart a)
      (update : RcUpdate (fun rc => rc + 1) a s.g.V s.g.rd s₁.g.V s₁.g.rd)
      (held : s₁.g.held = fun q => s.g.held q - single a q)
      (L : s₁.g.L = s.g.L) (D : s₁.g.D = s.g.D) (dels : s₁.g.dels = s.g.dels)
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv) (marks : s₁.g.marks = s.g.marks)
      (pend : s₁.g.pend = s.g.pend.erase (.release tid a))
      (mine : s₁.mine = s.mine) (idle : s.g.CallIdle)
      (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok)
      (callWin : s₁.callWin = s.callWin) (noWin : s.callWin = none) :
      OwnRel A tid hf W (.commit a) (single a) (fun _ => 0) s s₁
  | final {s s₁ : RunState} {a : Nat} {o : Obj} {L₂ : List InFlight}
      (rec : .release tid a ∈ s.g.pend) (obj : s.g.V.heap a = some o) (rc : o.1.rc = -1)
      (pre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
      (cold : DecRefCold a s.g.V s.g.rd (.ok (s₁.g.V, s₁.g.rd)))
      (skipsAt : ∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ s.g.V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome)
      (skips : DropSkips s.g.V.heap s₁.g.V.heap a L₂) (L : s₁.g.L = s.g.L ++ L₂)
      (held : s₁.g.held = fun q => s.g.held q - single a q) (inv : s₁.g.Inv)
      (D : s₁.g.D = s.g.D) (dels : s₁.g.dels = s.g.dels)
      (raw : s₁.g.raw = s.g.raw) (resv : s₁.g.resv = s.g.resv) (marks : s₁.g.marks = s.g.marks)
      (pend : s₁.g.pend = s.g.pend.erase (.release tid a))
      (mine : s₁.mine = s.mine) (idle : s.g.CallIdle)
      (mineTok : s₁.mineTok = s.mineTok) (hfTok : s₁.hfTok = s.hfTok)
      (callWin : s₁.callWin = s.callWin) (noWin : s.callWin = none) :
      OwnRel A tid hf W (.final a) (single a) (fun _ => 0) s s₁

/-- **Another thread's edge leaves the call's releases alone** (trusted,
docs/TRUST.md): for every target `a`, the call's release records on it,
the deletions releasing it for `tid` and the failed markings' cleanup
drops releasing it for `tid` are each as many after as before. -/
def RelFrame (tid : Nat) (s s₁ : RunState) : Prop :=
  ∀ a, s₁.g.pend.count (.release tid a) = s.g.pend.count (.release tid a) ∧
    s₁.g.dels.countP (fun r => decide (r.rel = some (tid, a))) =
      s.g.dels.countP (fun r => decide (r.rel = some (tid, a))) ∧
    s₁.g.marks.countP (fun r => decide (r.rel = some (tid, a))) =
      s.g.marks.countP (fun r => decide (r.rel = some (tid, a)))

/-- **No release of the call's in flight** (trusted, docs/TRUST.md): `tid`
is no thread's release, deletion's or cleanup's releaser. -/
def ClosedEntry (tid : Nat) (g : GState) : Prop := tid ∉ g.releasers

namespace OwnRel

variable {tid : Nat} {hf : Nat → Nat} {W : List Nat} {c p : Nat → Nat} {s s₁ : RunState}

/-- The call's check is `PendStepX.relCheck` at `t = tid`. -/
theorem check_pendStepX {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    PendStepX A c p s.g s₁.g := by
  cases h with
  | check bound free notD obj obs word lo hi V rd held L D dels raw resv marks pend =>
    subst obs
    exact .relCheck bound free notD obj word lo hi V rd held L D dels raw resv marks pend

/-- The call's nonfinal landing is `PendStepX.relCommit` at `t = tid`. -/
theorem commit_pendStepX {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁) :
    PendStepX A c p s.g s₁.g := by
  cases h with
  | commit rec heldA notD obj lo hi word apart update held L D dels raw resv marks pend =>
    exact .relCommit rec heldA notD obj lo hi word apart update held L D dels raw resv marks pend

/-- The call's final landing's heap and ledger are `PrimX.decRefCold`'s. -/
theorem final_primX {a : Nat} (h : OwnRel A tid hf W (.final a) c p s s₁) :
    PrimX A c p s.g s₁.g.V s₁.g.rd s₁.g.L := by
  cases h with
  | final _ obj rc pre cold skipsAt skips L =>
    rw [L]
    exact .decRefCold pre (fun o' ho' => by rw [obj] at ho'; cases ho'; exact .inr (by omega))
      cold skipsAt skips

/-- No check without a reference of the call's to its target. -/
theorem check_mine_pos {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    1 ≤ s.mine a := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owned => exact owned

/-- No nonfinal landing without the call's record on its target. -/
theorem commit_rec {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁) :
    .release tid a ∈ s.g.pend := by
  cases h with
  | commit rec => exact rec

/-- No final landing without the call's record on its target. -/
theorem final_rec {a : Nat} (h : OwnRel A tid hf W (.final a) c p s s₁) :
    .release tid a ∈ s.g.pend := by
  cases h with
  | final rec => exact rec

/-- Every release step of the call's starts from a state where the call
marks nothing, and keeps it so. -/
theorem idle {act : RelAct} (h : OwnRel A tid hf W act c p s s₁) : s.g.CallIdle ∧ s₁.g.CallIdle := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ marks _ _ _ _ idle =>
    exact ⟨idle, fun r hr => idle r (marks ▸ hr)⟩
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ marks _ _ idle =>
    exact ⟨idle, fun r hr => idle r (marks ▸ hr)⟩
  | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ marks _ _ idle =>
    exact ⟨idle, fun r hr => idle r (marks ▸ hr)⟩

/-- Every release step of the call's keeps the count of each increment
check of any thread in flight. -/
theorem staleCheck_count {act : RelAct} (h : OwnRel A tid hf W act c p s s₁) (t b : Nat) :
    s₁.g.pend.count (.staleCheck t b) = s.g.pend.count (.staleCheck t b) := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => rw [pend, List.count_cons]; simp
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    rw [pend, List.count_erase]; simp
  | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    rw [pend, List.count_erase]; simp

/-- **A release step beside an open increment check of the call's fails
`GRunS.Seq`'s `seqCheck` guard**: the check's count is not lowered. -/
theorem not_seqCheck {act : RelAct} (h : OwnRel A tid hf W act c p s s₁) {b : Nat}
    (hb : 0 < s.g.pend.count (.staleCheck tid b)) :
    ¬ ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
      s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a) := fun hc => by
  have := hc b hb
  rw [h.staleCheck_count] at this
  exact Nat.lt_irrefl _ this

/-- The check moves one of the call's references to its target into the
record. -/
theorem check_mine {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    s₁.mine a + 1 = s.mine a ∧ ∀ q, q ≠ a → s₁.mine q = s.mine q := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owned mine =>
    rw [mine]
    refine ⟨?_, fun q hq => ?_⟩
    · show s.mine a - single a a + 1 = s.mine a
      have h1 : single a a = 1 := by simp [single]
      omega
    · show s.mine q - single a q = s.mine q
      have h0 : single a q = 0 := by simp [single, hq]
      omega

/-- The check's record parks one reference to its target. -/
theorem check_pendHeld {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁)
    (q : Nat) : s₁.g.pendHeld q = s.g.pendHeld q + single a q := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    unfold GState.pendHeld
    rw [pend, List.map_cons, List.sum_cons,
      show PendingOp.parked (.release tid a) q = single a q from rfl, Nat.add_comm]

/-- The check's record is the call's: `callRel` gains its reference. -/
theorem check_callRel {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁)
    (q : Nat) : callRel tid s₁.g q = callRel tid s.g q + single a q := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    unfold callRel
    rw [pend]
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
    rw [show PendingOp.parked (.release tid a) q = single a q from rfl, Nat.add_comm]

/-- The nonfinal landing spends the record's reference. -/
theorem commit_held {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁) :
    s₁.g.held a + 1 = s.g.held a ∧ s₁.mine = s.mine := by
  cases h with
  | commit _ heldA _ _ _ _ _ _ _ held _ _ _ _ _ _ _ mine =>
    rw [held]
    refine ⟨?_, mine⟩
    show s.g.held a - single a a + 1 = s.g.held a
    have h1 : single a a = 1 := by simp [single]
    omega

/-- The nonfinal landing closes the call's record: `callRel` loses its
reference. -/
theorem commit_callRel {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁) (q : Nat) :
    callRel tid s₁.g q + single a q = callRel tid s.g q := by
  have hm := h.commit_rec
  cases h with
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    unfold callRel
    rw [pend, (((List.perm_cons_erase hm).filter _).map _).sum_nat]
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
    rw [show PendingOp.parked (.release tid a) q = single a q from rfl, Nat.add_comm]

/-- The nonfinal landing closes the call's record: the parked references
lose its reference. -/
theorem commit_pendHeld {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁) (q : Nat) :
    s₁.g.pendHeld q + single a q = s.g.pendHeld q := by
  have hm := h.commit_rec
  cases h with
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    unfold GState.pendHeld
    have := ((List.perm_cons_erase hm).map fun op => op.parked q).sum_nat
    rw [pend]
    simp only [List.map_cons, List.sum_cons] at this
    rw [this, show PendingOp.parked (.release tid a) q = single a q from rfl, Nat.add_comm]

/-- The check's count bounds: the test read a count in the band where
`lean_dec_ref_cold` does its `fetch_add` (above `LEAN_RC_STICKY_DROP`,
negative). -/
theorem check_range {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    ∃ o, s.g.V.heap a = some o ∧ o.1.rc = rcT ∧ Layout.rcStickyDrop < rcT ∧ rcT < 0 := by
  cases h with
  | check _ _ _ obj obs _ lo hi => exact ⟨_, obj, obs, lo, hi⟩

/-- **A check keeps the global invariant.** -/
theorem check_inv {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁)
    (hinv : s.g.Inv) : s₁.g.Inv :=
  h.check_pendStepX.toPendStep.inv hinv

/-- **A nonfinal landing keeps the global invariant.** -/
theorem commit_inv {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁) (hinv : s.g.Inv) :
    s₁.g.Inv :=
  h.commit_pendStepX.toPendStep.inv hinv

/-- A final landing establishes the global invariant (a field of the arm,
derived in `final_avail`). -/
theorem final_inv {a : Nat} (h : OwnRel A tid hf W (.final a) c p s s₁) : s₁.g.Inv := by
  cases h with
  | final _ _ _ _ _ _ _ _ _ inv => exact inv

/-- **A check keeps the operations in flight well formed.** -/
theorem check_pendWF {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁)
    (hw : s.g.PendingWF) : s₁.g.PendingWF := by
  have hp : s₁.g.pend = .release tid a :: s.g.pend := by
    cases h with
    | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => exact pend
  exact h.check_pendStepX.toPendStep.pendWF hw fun x w l e _ => by
    rw [hp] at e; cases e

/-- **A nonfinal landing keeps the operations in flight well formed.** -/
theorem commit_pendWF {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁)
    (hw : s.g.PendingWF) : s₁.g.PendingWF := by
  have hp : s₁.g.pend = s.g.pend.erase (.release tid a) := by
    cases h with
    | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => exact pend
  exact h.commit_pendStepX.toPendStep.pendWF hw fun x w l e _ => by
    have := congrArg List.length e
    rw [hp] at this
    have := List.length_erase_le (l := s.g.pend) (a := .release tid a)
    simp only [List.length_cons] at *
    omega

/-- **A check keeps every undercountable bound.** -/
theorem check_keepsBound {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁) :
    s.g.KeepsBound s₁.g :=
  h.check_pendStepX.toPendStep.keepsBound

/-- **A nonfinal landing keeps every undercountable bound.** -/
theorem commit_keepsBound {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁) :
    s.g.KeepsBound s₁.g :=
  h.commit_pendStepX.toPendStep.keepsBound

/-- **A check keeps the references committed within `held`**
(`DisciplineS.committed`'s sum): the call's reference and the record's
cancel. -/
theorem check_committed {a : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check a rcT) c p s s₁)
    (hc : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q) (q : Nat) :
    s₁.mine q + hf q + s₁.g.markHeld q + s₁.g.pendHeld q + s₁.g.L.count (.incPending q) ≤
      s₁.g.held q := by
  have hph := h.check_pendHeld q
  have hm := h.check_mine
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ held L _ _ _ _ marks =>
    have hmk : s₁.g.markHeld q = s.g.markHeld q := by unfold GState.markHeld; rw [marks]
    rw [hmk, hph, L, held]
    have := hc q
    by_cases e : q = a
    · have h1 : single a q = 1 := by simp [single, e]
      have := hm.1
      rw [← e] at this
      omega
    · have h0 : single a q = 0 := by simp [single, e]
      have := hm.2 q e
      omega

/-- **A nonfinal landing keeps the references committed within `held`**:
the record's reference leaves both. -/
theorem commit_committed {a : Nat} (h : OwnRel A tid hf W (.commit a) c p s s₁)
    (hc : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q) (q : Nat) :
    s₁.mine q + hf q + s₁.g.markHeld q + s₁.g.pendHeld q + s₁.g.L.count (.incPending q) ≤
      s₁.g.held q := by
  have hph := h.commit_pendHeld q
  cases h with
  | commit _ _ _ _ _ _ _ _ _ held L _ _ _ _ marks _ mine =>
    have hmk : s₁.g.markHeld q = s.g.markHeld q := by unfold GState.markHeld; rw [marks]
    rw [hmk, L, held, mine]
    have := hc q
    show _ ≤ s.g.held q - single a q
    omega

/-- **A check is available** under its own-step premises: `relCheck`'s,
a reference of the call's to the target, the target reachable by the
call, no marking of the call's, and no writer whose destination is in
the live index. -/
theorem check_avail {s : RunState} {a : Nat} {o : Obj} (bound : tid < threadBound)
    (free : tid ∉ s.g.releasers) (notD : a ∉ s.g.D) (obj : s.g.V.heap a = some o)
    (word : CountWordAt A s.g.V s.g.rd a) (lo : Layout.rcStickyDrop < o.1.rc) (hi : o.1.rc < 0)
    (owned : 1 ≤ s.mine a) (access : CallAccessible hf s a) (idle : s.g.CallIdle)
    (noWriter : ∀ w ∈ s.g.writers, w.dst ∉ W) (noWin : s.callWin = none) :
    OwnRel A tid hf W (.check a o.1.rc) (fun _ => 0) (fun _ => 0) s
      ⟨{ s.g with pend := .release tid a :: s.g.pend }, fun q => s.mine q - single a q,
        s.mineTok, s.hfTok, s.callWin⟩ :=
  .check bound free notD obj rfl word lo hi rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl owned rfl
    access idle noWriter rfl rfl rfl noWin

/-- **A nonfinal landing is available** at the call's record, under
`relCommit`'s landing premises (the reference's ownership, `1 ≤ held a`
and `a ∉ D`, supplied), its count update supplied. -/
theorem commit_avail {s : RunState} {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (rec : .release tid a ∈ s.g.pend) (heldA : 1 ≤ s.g.held a) (notD : a ∉ s.g.D)
    (obj : s.g.V.heap a = some o) (lo : Layout.rcStuckSt < o.1.rc) (hi : o.1.rc < -1)
    (word : CountWordAt A s.g.V s.g.rd a) (apart : s.g.V.CountApart a)
    (update : RcUpdate (fun rc => rc + 1) a s.g.V s.g.rd V' rd') (idle : s.g.CallIdle)
    (noWin : s.callWin = none) :
    OwnRel A tid hf W (.commit a) (single a) (fun _ => 0) s
      ⟨{ s.g with V := V', rd := rd', held := (fun q => s.g.held q - single a q),
                  pend := s.g.pend.erase (.release tid a) }, s.mine, s.mineTok, s.hfTok, s.callWin⟩ :=
  .commit rec heldA notD obj lo hi word apart update rfl rfl rfl rfl rfl rfl rfl rfl rfl idle rfl rfl rfl noWin

/-- **A final landing is available** at the call's record on a target at
`-1`, in the atomic drop's domain with the record's unit as the drop's
reference, the cold drop's outcome supplied: its skips and the invariant
after it are `DropPreGlobal.decRefCold_skips`'. -/
theorem final_avail {s : RunState} {a : Nat} {o : Obj} {V' : AllocView} {rd' : ByteReader}
    (rec : .release tid a ∈ s.g.pend) (obj : s.g.V.heap a = some o) (rc : o.1.rc = -1)
    (pre : DropPreGlobal A s.g.held (single a) s.g.L s.g.D a s.g.V s.g.rd)
    (cold : DecRefCold a s.g.V s.g.rd (.ok (V', rd'))) (idle : s.g.CallIdle)
    (noWin : s.callWin = none) :
    ∃ L₂, OwnRel A tid hf W (.final a) (single a) (fun _ => 0) s
      ⟨{ s.g with V := V', rd := rd', held := (fun q => s.g.held q - single a q),
                  L := s.g.L ++ L₂, pend := s.g.pend.erase (.release tid a) }, s.mine, s.mineTok,
        s.hfTok, s.callWin⟩ := by
  have hroot : ∀ o', s.g.V.heap a = some o' → o'.1.rc = 1 ∨ o'.1.rc < 0 :=
    fun o' ho' => by rw [obj] at ho'; cases ho'; exact .inr (by omega)
  obtain ⟨L₂, hsk, hat, hinv, -⟩ := pre.decRefCold_skips hroot cold
  exact ⟨L₂, .final rec obj rc pre cold hat hsk rfl rfl hinv rfl rfl rfl rfl rfl rfl rfl idle rfl rfl rfl noWin⟩

end OwnRel

/-- **An edge that spends a release record of the call's breaks
`RelFrame`.** -/
theorem RelFrame.not_spend {tid a : Nat} {s s₁ : RunState} (hm : .release tid a ∈ s.g.pend)
    (h : s₁.g.pend = s.g.pend.erase (.release tid a)) : ¬ RelFrame tid s s₁ := fun hf => by
  have := (hf a).1
  rw [h, List.count_erase_self] at this
  have := List.count_pos_iff.mpr hm
  omega

/-- **An edge that starts a deletion releasing for the call breaks
`RelFrame`.** -/
theorem RelFrame.not_delTag {tid a : Nat} {s s₁ : RunState} {d : DelRun}
    (hd : d.rel = some (tid, a)) (h : s₁.g.dels = d :: s.g.dels) : ¬ RelFrame tid s s₁ :=
  fun hf => by
  have := (hf a).2.1
  rw [h] at this
  simp [hd] at this

/-- **An edge that tags a failed marking's cleanup for the call breaks
`RelFrame`.** -/
theorem RelFrame.not_markTag {tid a : Nat} {s s₁ : RunState} {r : Marking}
    (hr : r.rel = some (tid, a)) (h : s₁.g.marks = r :: s.g.marks) : ¬ RelFrame tid s s₁ :=
  fun hf => by
  have := (hf a).2.2
  rw [h] at this
  simp [hr] at this

/-- **An edge that tags an existing deletion to release for the call
breaks `RelFrame`** (`DelStep.scanCheck`'s `List.set`). -/
theorem RelFrame.not_delSet {tid a i : Nat} {s s₁ : RunState} {d d' : DelRun}
    (hi : s.g.dels[i]? = some d) (hd : d.rel ≠ some (tid, a)) (hd' : d'.rel = some (tid, a))
    (h : s₁.g.dels = s.g.dels.set i d') : ¬ RelFrame tid s s₁ := fun hf => by
  have := (hf a).2.1
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [h, List.countP_set hlt, he] at this
  simp [hd, hd'] at this

/-- **An edge that tags an existing failed marking's cleanup to release
for the call breaks `RelFrame`** (`MarkCleanup.spendCheck`'s
`List.set`). -/
theorem RelFrame.not_markSet {tid a i : Nat} {s s₁ : RunState} {r r' : Marking}
    (hi : s.g.marks[i]? = some r) (hr : r.rel ≠ some (tid, a)) (hr' : r'.rel = some (tid, a))
    (h : s₁.g.marks = s.g.marks.set i r') : ¬ RelFrame tid s s₁ := fun hf => by
  have := (hf a).2.2
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [h, List.countP_set hlt, he] at this
  simp [hr, hr'] at this

/-- **An edge that opens a release of the call's breaks `RelFrame`.** -/
theorem RelFrame.not_open {tid a : Nat} {s s₁ : RunState}
    (h : s₁.g.pend = .release tid a :: s.g.pend) : ¬ RelFrame tid s s₁ := fun hf => by
  have := (hf a).1
  rw [h, List.count_cons_self] at this
  omega

/-- `ClosedEntry` is the absence of the call's release record, deletion
release and cleanup release. -/
theorem ClosedEntry.not_rel {tid a : Nat} {g : GState} (h : ClosedEntry tid g) :
    .release tid a ∉ g.pend := fun hm =>
  h (List.mem_append_left _ (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)))

end LeanObjectModel
