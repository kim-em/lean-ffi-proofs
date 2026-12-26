/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelPhase

/-!
# The call's own deletion edges along an interleaved run: their frame at the moving cursor (DEL-INTERLEAVED-CMP)

Not trusted (docs/TRUST.md, *Not trusted*): one definition read off the
merged step relation, and lemmas over it; no definition of a step or a run
changed.

The call's split deletion runs at index `i` of the deletion list, and
another thread's edge moves that index by its edit (`DelsEdit.cursor`).
This file states what each of the call's own deletion edges changes, at
whatever index its run is at, and follows the run along a `SeqRD` trace:

- **The bytes an own step may write** (`DelAct.WritesAt`, tied to the step
  relation by `DelStepAt.rd_off`): the root's count word at a labelled start
  whose root count is not `1` (at `1` nothing; the call's own start,
  `OwnDelStart`, is at `-1`), the
  child's count word at `plainLive` and `commit`, the child's six-byte link
  at `finalST` and `finalMT`, the freed object's block at `free`; nothing
  at `skip`, `check`, `pop` and `finish`.
- **The frame of one own edge at the run's index** (`OwnDelLoop.frameAt`,
  `OwnDelStart.frameAt`, `OwnDelFinish.frameAt`): what is kept, the
  deletion list changed only at the run (pushed at the start, set in the
  loop, erased at the exit), the heap at most at one object, the ledger
  extended by at most two entries, each a `stale` edge from one `b` to one
  `w` or a skipped drop of that `w`, at every label but `free`; or, at a
  `free` label, its object, with a heap entry and a block before the step
  and the run's active source, freed and the ledger filtered by it as a
  source. The
  loop frame is coarse otherwise: it does not tie `b` and `w` to the label's
  active object and child, nor relate the run before and after.
- **The run along the trace** (`SeqRD.delCursor`, `SeqRD.ownFrame`): after
  another thread's edge, given with its step (`OtherStepT`) and its frame on
  the call's releases (`RelFrame`), the phase's
  index is the cursor of an edit the edge admits (`EnvE_RDAt`), which need
  not be the other thread's action's, and the run there is the call's run
  before it; each own edge at phase
  `del a i` is a loop step or the exit at `i`.
- **The landing after a passed test** (`OwnDelLoop.landing`,
  `landing_not_decRef`): with the record open on the slot's child, the run's
  active source holding it at that slot, the call's next step is the
  `fetch_add(1)` of `dec` after its sticky test (object.cpp:347-349): `commit`, the count `rc` it meets in
  `(LEAN_RC_STUCK_ST, -1)` becoming `rc + 1`, or `finalMT` at `-1`. There
  is no retest, so at a count at or below `LEAN_RC_STICKY_DROP` the add is
  not a fresh `decRef`, which would leave the count.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The bytes an own step may write -/

/-- **The bytes a deletion step of label `act` may write** (not trusted):
read off `DelStepAt`'s byte premises (`DelStepAt.rd_off`). The start's root
count word unless the root's count in `V` is `1` (`lean_dec_ref_cold`'s
test `lean_internal_get_rc(o) != 1`, object.cpp:472, skips the
`fetch_add`, and the start keeps every byte); `plainLive`'s and
`commit`'s child count word; `finalST`'s and `finalMT`'s six-byte link at
the child; `free`'s block of the freed object in
the view `V`; nothing at `skip`, `check`, `pop` and `finish`. -/
def DelAct.WritesAt : DelAct → AllocView → Nat → Prop
  | .start _ a, V, x => (∃ o, V.heap a = some o ∧ o.1.rc ≠ 1) ∧ a ≤ x ∧ x < a + 4
  | .plainLive _ _ _ _ w, _, x => w ≤ x ∧ x < w + 4
  | .commit _ _ _ _ w, _, x => w ≤ x ∧ x < w + 4
  | .finalST _ _ _ _ w, _, x => w ≤ x ∧ x < w + 6
  | .finalMT _ _ _ _ w, _, x => w ≤ x ∧ x < w + 6
  | .free _ _ a, V, x => ∃ n, (a, n) ∈ V.blocks ∧ a ≤ x ∧ x < a + n
  | .skip .., _, _ => False
  | .check .., _, _ => False
  | .pop .., _, _ => False
  | .finish .., _, _ => False

/-- **A deletion step writes only its region**: every byte off
`act.WritesAt` is kept. -/
theorem DelStepAt.rd_off {act : DelAct} {c : Nat → Nat} {s s' : GState}
    (h : DelStepAt A act c s s') {x : Nat} (hx : ¬ act.WritesAt s.V x) : s'.rd x = s.rd x := by
  cases h with
  | @start _ _ _ _ o ho _ _ _ _ _ _ _ _ _ hw _ h1 =>
    by_cases hrc : o.1.rc = 1
    · rw [h1 hrc]
    · simp only [DelAct.WritesAt] at hx
      exact hw x (by
        refine Classical.byContradiction fun hn => hx ⟨⟨o, ho, hrc⟩, ?_⟩
        omega)
  | plainLive _ _ _ _ _ _ _ _ _ hup =>
    simp only [DelAct.WritesAt] at hx
    obtain ⟨_, _, _, hw, -⟩ := hup
    exact hw x (by omega)
  | finalST _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw =>
    simp only [DelAct.WritesAt] at hx
    exact hw x (by omega)
  | skip _ _ _ _ _ _ _ _ _ _ _ _ _ hrd => rw [hrd]
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd => rw [hrd]
  | commit _ _ _ _ _ _ _ _ _ _ hup =>
    simp only [DelAct.WritesAt] at hx
    obtain ⟨_, _, _, hw, -⟩ := hup
    exact hw x (by omega)
  | finalMT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw =>
    simp only [DelAct.WritesAt] at hx
    exact hw x (by omega)
  | @free _ _ _ _ b _ _ _ _ _ _ _ _ _ _ _ hfree =>
    obtain ⟨-, n, -, hb, -, hw⟩ := hfree
    simp only [DelAct.WritesAt, not_exists, not_and] at hx
    refine hw x ?_
    by_cases h1 : b ≤ x
    · exact .inr (Nat.le_of_not_lt (hx n hb h1))
    · exact .inl (Nat.lt_of_not_le h1)
  | pop _ _ _ _ _ _ hrd => rw [hrd]
  | finish _ _ hrd => rw [hrd]

/-! ## The frame of one own edge at the run's index -/

/-- **What a loop step at the run's index `i` keeps and changes** (not
trusted), a coarse frame at any index: `held`, the pending blocks, the
operations in flight, the raw and reserved blocks, the call's references and
tokens kept, the markings unmarked; the deletion list set at `i` only; at
every label but `free`, the heap kept or one object's count set, the blocks
kept, `D` gaining at most one object, and at most two ledger entries added,
each a `stale` edge from one `b` to one `w` or a skipped drop of that `w`;
at a `free` label, its object `b`, with a heap entry and a block before the
step and the active source of the run at `i` with every slot scanned, freed (its
blocks dropped, `D.erase b`: at most one occurrence removed) and the
ledger filtered by it as a source; and every byte off the step's region kept. It does not relate the
run before and after (`OwnDelLoop.frameStep` does, at index `0`), nor tie
`b` and `w` to the label's active object and child: the per-label effects
are the accounting's. -/
theorem OwnDelLoop.frameAt {tid i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) :
    s₁.g.held = s.g.held ∧ s₁.g.V.pending = s.g.V.pending ∧ s₁.g.pend = s.g.pend ∧
      s₁.g.raw = s.g.raw ∧ s₁.g.resv = s.g.resv ∧
      s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D) ∧
      s₁.mine = s.mine ∧ s₁.mineTok = s.mineTok ∧ s₁.hfTok = s.hfTok ∧
      (∃ x, s₁.g.dels = s.g.dels.set i x) ∧
      ((((∀ i' t' b, act ≠ .free i' t' b) ∧ s₁.g.V.blocks = s.g.V.blocks) ∧
          (s₁.g.V.heap = s.g.V.heap ∨ ∃ w f, s₁.g.V.heap = s.g.V.heap.setRc w f) ∧
          ((s₁.g.D = s.g.D) ∨ ∃ w, s₁.g.D = w :: s.g.D) ∧
          ∃ b w, ∃ added, s₁.g.L = s.g.L ++ added ∧ added.length ≤ 2 ∧
            ∀ y ∈ added, y = .stale b w ∨ y = .skippedDrop w) ∨
        ∃ b o, (∃ i' t', act = .free i' t' b) ∧ s.g.V.heap b = some o ∧
          (∃ n, (b, n) ∈ s.g.V.blocks) ∧
          (∃ r k, s.g.dels[i]? = some r ∧ r.active = some (b, k) ∧ k = (delRefs o.2).length) ∧
          s₁.g.V.heap = s.g.V.heap.erase b ∧
          s₁.g.V.blocks = s.g.V.blocks.filter (fun q => q.1 ≠ b) ∧ s₁.g.D = s.g.D.erase b ∧
          s₁.g.L = s.g.L.filter (fun y => y.src ≠ some b)) ∧
      ∀ x, ¬ act.WritesAt s.g.V x → s₁.g.rd x = s.g.rd x := by
  obtain ⟨hat, -, hloop, hstep, ⟨hp, hraw, hresv, hm, hmine, hmt, hft⟩⟩ := h
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  refine ⟨?_, ?_, hp, hraw, hresv, hm, hmine, hmt, hft, ?_, ?_, fun x hx => hstep.rd_off hx⟩
  · cases hstep <;> first | assumption | simp [DelAct.isLoop] at hloop
  · cases hstep with
    | start => simp [DelAct.isLoop] at hloop
    | finish => simp [DelAct.isLoop] at hloop
    | plainLive _ _ _ _ _ _ _ _ _ hup =>
      obtain ⟨_, _, e, -⟩ := hup; rw [e]
    | commit _ _ _ _ _ _ _ _ _ _ hup =>
      obtain ⟨_, _, e, -⟩ := hup; rw [e]
    | free _ _ _ _ _ _ _ _ hfree =>
      obtain ⟨_, _, _, _, e, -⟩ := hfree; rw [e]; rfl
    | finalST _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]
    | finalMT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]
    | skip _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]
    | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV => rw [hV]
    | pop _ _ _ _ _ hV => rw [hV]
  · cases hstep with
    | start => simp [DelAct.isLoop] at hloop
    | finish => simp [DelAct.isLoop] at hloop
    | plainLive _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
    | finalST _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
    | skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
    | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
    | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
    | finalMT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
    | free _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
    | pop _ _ _ _ _ _ _ _ _ _ hdl =>
      simp only [DelAct.idx] at hat; subst hat; exact ⟨_, hdl⟩
  · cases hstep with
    | start => simp [DelAct.isLoop] at hloop
    | finish => simp [DelAct.isLoop] at hloop
    | @plainLive _ _ _ _ b _ w _ _ _ _ _ _ _ _ _ _ _ _ hup _ hD hL =>
      obtain ⟨_, _, e, -⟩ := hup
      exact .inl ⟨⟨(fun _ _ _ h => by cases h), by rw [e]⟩, .inr ⟨w, _, by rw [e]⟩, .inl hD, b, w, [.stale b w], hL, by simp,
        fun y hy => .inl (List.mem_singleton.mp hy)⟩
    | @commit _ _ _ _ b _ w _ _ _ _ _ _ _ _ _ _ _ _ _ hup _ hD hL =>
      obtain ⟨_, _, e, -⟩ := hup
      exact .inl ⟨⟨(fun _ _ _ h => by cases h), by rw [e]⟩, .inr ⟨w, _, by rw [e]⟩, .inl hD, b, w, [.stale b w], hL, by simp,
        fun y hy => .inl (List.mem_singleton.mp hy)⟩
    | @finalST _ _ _ _ b _ w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ _ hD hL =>
      exact .inl ⟨⟨(fun _ _ _ h => by cases h), by rw [hV]⟩, .inl (by rw [hV]), .inr ⟨w, hD⟩, b, w, [.stale b w], hL, by simp,
        fun y hy => .inl (List.mem_singleton.mp hy)⟩
    | @finalMT _ _ _ _ b _ w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ _ hD hL =>
      exact .inl ⟨⟨(fun _ _ _ h => by cases h), by rw [hV]⟩, .inl (by rw [hV]), .inr ⟨w, hD⟩, b, w, [.stale b w], hL, by simp,
        fun y hy => .inl (List.mem_singleton.mp hy)⟩
    | @skip _ _ _ _ b _ w _ o ow _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ hD hL =>
      refine .inl ⟨⟨(fun _ _ _ h => by cases h), by rw [hV]⟩, .inl (by rw [hV]), .inl hD, b, w,
        (if (rawCount ow.1.rc).isSome then [.skippedDrop w] else []) ++ [.stale b w],
        by rw [hL, List.append_assoc], by split <;> simp, fun y hy => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · split at hy
        · exact .inr (List.mem_singleton.mp hy)
        · cases hy
      · exact .inl hy
    | @check _ _ _ _ b _ w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ hL hD =>
      exact .inl ⟨⟨(fun _ _ _ h => by cases h), by rw [hV]⟩, .inl (by rw [hV]), .inl hD, b, w, [],
        by rw [hL, List.append_nil],
        by simp, fun y hy => by cases hy⟩
    | @pop _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ hL hD =>
      exact .inl ⟨⟨(fun _ _ _ h => by cases h), by rw [hV]⟩, .inl (by rw [hV]), .inl hD, 0, 0, [],
        by rw [hL, List.append_nil],
        by simp, fun y hy => by cases hy⟩
    | @free _ _ _ _ b k r o hr ha _ ho hk _ _ _ hfree _ hD hL =>
      simp only [DelAct.idx] at hat; subst hat
      obtain ⟨_, n, _, hn, e, -⟩ := hfree
      exact .inr ⟨b, o, ⟨_, _, rfl⟩, ho, ⟨n, hn⟩, ⟨r, k, hr, ha, hk⟩, by rw [e]; rfl,
        by rw [e]; rfl, hD, hL⟩

/-- **What the start keeps and changes** (not trusted): the run pushed at
the front of the deletion list, the root on `D`, the root's reference
consumed (`held`) and its release record (`pend`), the view and the ledger
kept, every byte off the root's count word kept. -/
theorem OwnDelStart.frameAt {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) :
    s₁.g.dels = ⟨some (a, 0), [], none⟩ :: s.g.dels ∧ s₁.g.D = a :: s.g.D ∧
      s₁.g.held = (fun q => s.g.held q - single a q) ∧
      s₁.g.pend = s.g.pend.erase (.release tid a) ∧ s₁.g.V = s.g.V ∧ s₁.g.L = s.g.L ∧
      s₁.g.raw = s.g.raw ∧ s₁.g.resv = s.g.resv ∧
      s₁.mine = s.mine ∧ s₁.mineTok = s.mineTok ∧ s₁.hfTok = s.hfTok ∧
      ∀ x, (x < a ∨ a + 4 ≤ x) → s₁.g.rd x = s.g.rd x := by
  obtain ⟨-, -, -, -, hstep, -, hraw, hresv, hpend, hmine, hmt, hft⟩ := h
  cases hstep with
  | start _ _ _ _ _ _ _ _ _ hV hw _ _ hheld hL hD hdl =>
    exact ⟨hdl, hD, hheld, hpend, hV, hL, hraw, hresv, hmine, hmt, hft, hw⟩

/-- **What the exit keeps and changes** (not trusted): the call's empty
run erased at its index, everything else of the global state kept but the
markings, unmarked. -/
theorem OwnDelFinish.frameAt {tid i : Nat} {s s₁ : RunState} (h : OwnDelFinish A tid i s s₁) :
    s.g.dels[i]? = some ⟨none, [], none⟩ ∧ s₁.g.dels = s.g.dels.eraseIdx i ∧
      s₁.g.V = s.g.V ∧ s₁.g.rd = s.g.rd ∧ s₁.g.held = s.g.held ∧ s₁.g.L = s.g.L ∧
      s₁.g.D = s.g.D ∧ s₁.g.pend = s.g.pend ∧ s₁.g.raw = s.g.raw ∧ s₁.g.resv = s.g.resv ∧
      s₁.g.marks = s.g.marks.map (Marking.unmark s₁.g.D) ∧
      s₁.mine = s.mine ∧ s₁.mineTok = s.mineTok ∧ s₁.hfTok = s.hfTok := by
  obtain ⟨hstep, ⟨hp, hraw, hresv, hm, hmine, hmt, hft⟩⟩ := h
  cases hstep with
  | finish hr hV hrd hheld hL hD hdl =>
    exact ⟨hr, hdl, hV, hrd, hheld, hL, hD, hp, hraw, hresv, hm, hmine, hmt, hft⟩

/-! ## The run along the trace -/

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **Another thread's edge moves the call's run with its cursor** (not
trusted): a `SeqRD` trace from a cut at phase `del a i` whose run at `i` is
`r`, starting with another thread's edge: the edge's step (`OtherStepT`)
and its frame on the call's releases (`RelFrame`), and, the rest of the
edge's `EnvE_RDAt` premise, the phase after the edge is
`del a i₁` for the cursor `i₁` of an edit the edge admits (`EnvE_RDAt`), the
run at `i₁` after it is `r`, and the rest of the trace is a `SeqRD` trace
from there. The edit is the one the sequencing relation carries, which need
not be the edit of the other thread's action: with three consecutive equal
empty runs, the call's in the middle, erasing the first or the last leaves
the same list at different cursors, and the trace's phase fixes which one.
Splitting a trace at any cut (`GRunS.SeqOn.append_iff`) applies it at every
edge of another thread's. -/
theorem SeqRD.delCursor {W : List Nat} {φₑ : PhaseRD} {u u₁ : RunState} {post : List RunStep}
    {c p : Nat → Nat} {a i : Nat} {r : DelRun}
    (h : SeqRD A Ψ Q₀ Q P tid hf W (.del a i) u (⟨false, c, p, u₁⟩ :: post) φₑ)
    (hr : u.g.dels[i]? = some r) :
    OtherStepT A Ψ Q P tid (· ∈ W) hf c p u u₁ ∧ RelFrame tid u u₁ ∧
    ∃ (e : DelsEdit) (i₁ : Nat), e.cursor i = some i₁ ∧ e.Apply u.g.dels u₁.g.dels ∧
      u₁.g.dels[i₁]? = some r ∧ SeqRD A Ψ Q₀ Q P tid hf (u₁.g.keepW W) (.del a i₁) u₁ post φₑ := by
  cases h with
  | env hst frame rest =>
    rcases frame with ⟨ψ, ψ₁, e, -⟩ | ⟨ed, a', j, i₁, e1, rfl, hrf, happ, hc⟩
    · cases e
    · cases e1
      exact ⟨hst, hrf, ed, i₁, hc, happ, DelsEdit.cursor_run hr happ hc, rest⟩

/-- **An own edge at phase `del a i` is a loop step or the exit at `i`**
(not trusted): a `SeqRD` trace from a cut at phase `del a i` starting with
an own edge: the edge is the call's deletion loop step at `i`, the phase
kept, whose frame is `OwnDelLoop.frameAt`, or its exit at `i`, to `idle`,
whose frame is `OwnDelFinish.frameAt`; the rest of the trace is a `SeqRD`
trace from there. -/
theorem SeqRD.ownFrame {W : List Nat} {φₑ : PhaseRD} {u u₁ : RunState} {post : List RunStep}
    {c p : Nat → Nat} {a i : Nat}
    (h : SeqRD A Ψ Q₀ Q P tid hf W (.del a i) u (⟨true, c, p, u₁⟩ :: post) φₑ) :
    (∃ act, OwnDelLoop A tid i act u u₁ ∧
        SeqRD A Ψ Q₀ Q P tid hf (u.g.callW W u₁.g) (.del a i) u₁ post φₑ) ∨
      (OwnDelFinish A tid i u u₁ ∧
        SeqRD A Ψ Q₀ Q P tid hf (u.g.callW W u₁.g) (.base .idle) u₁ post φₑ) := by
  cases h with
  | own step _ _ _ rest =>
    rcases step with ⟨ψ, ψ₁, e, -⟩ | ⟨a', rcT, t, e, -⟩ | ⟨a', j, act, e, rfl, -, -, hl⟩ |
        ⟨a', j, e, rfl, -, -, hfin⟩
    · cases e
    · cases e
    · cases e; exact .inl ⟨act, hl, rest⟩
    · cases e; exact .inr ⟨hfin, rest⟩

/-! ## The landing after a passed test -/

/-- **With the record open, the call's next step is the add** (not
trusted): at the run's index `i`, its record open on the slot's child `w`
(`r.rel = some (t, w)`), the run's active source `a` at slot `k`, its object
`o` holding `w` at `k` (the slot the landing discharges), a loop step at `a`
and `k` is `commit`, at a count `rc` of `w` in
`(LEAN_RC_STUCK_ST, -1)` becoming `rc + 1` (`RcUpdate`), or `finalMT` at
`-1`, `w` taken onto `D`: the `fetch_add(1)` after `dec`'s sticky test
(object.cpp:347-349), with no retest between. Every other loop arm asks no
record open. -/
theorem OwnDelLoop.landing {tid i t w : Nat} {act : DelAct} {r : DelRun} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (hr : s.g.dels[i]? = some r) (hrel : r.rel = some (t, w)) :
    ∃ a k o, r.active = some (a, k) ∧ s.g.V.heap a = some o ∧ (delRefs o.2)[k]? = some w ∧
    ((∃ i' t' ow, act = .commit i' t' a k w ∧ s.g.V.heap w = some ow ∧
        Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < -1 ∧
        RcUpdate (fun rc => rc + 1) w s.g.V s.g.rd s₁.g.V s₁.g.rd) ∨
      (∃ i' t' ow, act = .finalMT i' t' a k w ∧ s.g.V.heap w = some ow ∧ ow.1.rc = -1 ∧
        s₁.g.V = s.g.V ∧ s₁.g.D = w :: s.g.D)) := by
  obtain ⟨hat, -, hloop, hstep, -⟩ := h
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  have hrun : ∀ {r' : DelRun}, s.g.dels[i]? = some r' → r' = r := fun h' =>
    Option.some.inj (h'.symm.trans hr)
  cases hstep with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | plainLive hr' _ hn =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr', hrel] at hn; cases hn
  | finalST hr' _ hn =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr', hrel] at hn; cases hn
  | skip hr' _ hn =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr', hrel] at hn; cases hn
  | check hr' _ hn =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr', hrel] at hn; cases hn
  | free hr' _ hn =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr', hrel] at hn; cases hn
  | pop hr' _ hn =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr', hrel] at hn; cases hn
  | @commit _ _ i' t' b k w' r' o ow hr' ha hw ho hsl hwo hlo hhi _ _ hup =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr'] at ha
    rw [hrun hr', hrel] at hw
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    exact ⟨b, k, o, ha, ho, hsl, .inl ⟨_, _, ow, rfl, hwo, hlo, hhi, hup⟩⟩
  | @finalMT _ _ i' t' b k w' r' o ow hr' ha hw ho hsl _ hwo _ h1 _ _ _ _ _ _ hV _ _ _ hD =>
    simp only [DelAct.idx] at hat; subst hat
    rw [hrun hr'] at ha
    rw [hrun hr', hrel] at hw
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    exact ⟨b, k, o, ha, ho, hsl, .inr ⟨_, _, ow, rfl, hwo, h1, hV, hD⟩⟩

/-- **The add is not a fresh drop at or below `LEAN_RC_STICKY_DROP`**: at
such a count `decRef` does not return `rc + 1` (it leaves the count,
`decRef_skip`). The landing after a passed test (`OwnDelLoop.landing`)
makes a count in `(LEAN_RC_STUCK_ST, -1)` `rc + 1`, so on
`(LEAN_RC_STUCK_ST, LEAN_RC_STICKY_DROP]` it is no fresh drop. -/
theorem landing_not_decRef {rc : Int} (hrc : rc ≤ Layout.rcStickyDrop) :
    decRef rc ≠ some (rc + 1) := by
  have hs : Layout.rcStickyDrop < 0 := by decide
  rw [decRef_skip (by omega) (.inr hrc)]
  intro e; have := Option.some.inj e; omega

end LeanObjectModel
