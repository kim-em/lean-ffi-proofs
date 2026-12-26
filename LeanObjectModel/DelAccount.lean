/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelFrame

/-!
# The account of the call's split deletion along an interleaved run (DEL-CMP-ACCOUNT)

Not trusted (docs/TRUST.md, *Not trusted*): projections of the merged step
relation and of a run's cuts, and lemmas over them; no definition of a step
or a run changed.

Along a trace through one window of the call's split deletion, the call's
own steps and the other threads' form a spine (`DelWalk`), unique once its
run indices are erased (`DelWalk.erase_eq`). The account at each cut
(`AccountAt`) is read off the erased spine and the cuts; it holds at every
cut of the walk (`DelWalk.account`), and the window theorem
(`SeqRD.window_acct`) gives the walk, the cut invariant at its cuts and the
account from a `SeqRD` trace whose first edge is the start.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## A loop label is determined by the pre-state -/

/-- At one pre-state, two loop labels at the same run and thread are equal:
the arms are separated by the run's active slot, its open record, the slot
against the source's reference count, and the child's current count
(`DelChildObs` reads the current count). The post-states play no part. -/
theorem DelStepAt.label_unique {act act' : DelAct} {c c' : Nat → Nat}
    {s s₁ s₂ : GState} (h : DelStepAt A act c s s₁) (h' : DelStepAt A act' c' s s₂)
    (hi : act.idx = act'.idx) (ht : act.tid = act'.tid)
    (hl : act.isLoop = true) (hl' : act'.isLoop = true) : act = act' := by
  cases h <;> cases h' <;> simp only [DelAct.idx, DelAct.tid, DelAct.isLoop] at hi ht hl hl' <;>
    (try contradiction) <;> subst hi ht <;> simp_all [DelChildObs] <;> omega

/-- The call's loop label at its run is determined by the pre-state. -/
theorem OwnDelLoop.label_unique {tid i : Nat} {act act' : DelAct}
    {s s₁ s₂ : RunState} (h : OwnDelLoop A tid i act s s₁) (h' : OwnDelLoop A tid i act' s s₂) :
    act = act' := by
  cases h with
  | step at_ by_ loop d _ =>
    cases h' with
    | step at_' by_' loop' d' _ =>
      exact d.label_unique d' (at_.trans at_'.symm) (by_.trans by_'.symm) loop loop'

/-- A label with its run index erased (`0`): what two spines realizing one
trace at different cursors agree on. -/
def DelAct.eraseIdx : DelAct → DelAct
  | .start t a => .start t a
  | .plainLive _ t a k w => .plainLive 0 t a k w
  | .finalST _ t a k w => .finalST 0 t a k w
  | .skip _ t a k w rc => .skip 0 t a k w rc
  | .check _ t a k w rc => .check 0 t a k w rc
  | .commit _ t a k w => .commit 0 t a k w
  | .finalMT _ t a k w => .finalMT 0 t a k w
  | .free _ t a => .free 0 t a
  | .pop _ t x => .pop 0 t x
  | .finish _ t => .finish 0 t

/-- **At one pre-state, two loop labels by one thread at indices holding the
same run agree but for the index.** -/
theorem DelStepAt.label_unique_run {act act' : DelAct} {c c' : Nat → Nat}
    {s s₁ s₂ : GState} (h : DelStepAt A act c s s₁) (h' : DelStepAt A act' c' s s₂)
    (hrun : s.dels[act.idx]? = s.dels[act'.idx]?) (ht : act.tid = act'.tid)
    (hl : act.isLoop = true) (hl' : act'.isLoop = true) : act.eraseIdx = act'.eraseIdx := by
  cases h <;> cases h' <;> simp only [DelAct.idx, DelAct.tid, DelAct.isLoop, DelAct.eraseIdx]
    at hrun ht hl hl' ⊢ <;> (try contradiction) <;> subst ht <;> simp_all [DelChildObs] <;> omega

/-- The call's loop labels at two indices holding the same run agree but for
the index. -/
theorem OwnDelLoop.label_unique_run {tid i i' : Nat} {act act' : DelAct} {s s₁ s₂ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (h' : OwnDelLoop A tid i' act' s s₂)
    (hrun : s.g.dels[i]? = s.g.dels[i']?) : act.eraseIdx = act'.eraseIdx := by
  cases h with
  | step at_ by_ loop d _ =>
    cases h' with
    | step at_' by_' loop' d' _ =>
      subst at_ at_'
      exact d.label_unique_run d' hrun (by_.trans by_'.symm) loop loop'

/-- At one pre-state, the call's exit and a loop step at indices holding the
same run exclude each other: the exit's run is empty, and every loop label
has an active object or a worklist entry. -/
theorem OwnDelFinish.not_loop {tid i i' : Nat} {act : DelAct} {s s₁ s₂ : RunState}
    (h : OwnDelFinish A tid i s s₁) (h' : OwnDelLoop A tid i' act s s₂)
    (hrun : s.g.dels[i]? = s.g.dels[i']?) : False := by
  obtain ⟨hr, -⟩ := h.frameAt
  rw [hr] at hrun
  cases h' with
  | step at_ _ loop d _ =>
    subst at_
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at d
    cases d with
    | start => simp [DelAct.isLoop] at loop
    | finish => simp [DelAct.isLoop] at loop
    | plainLive hr' ha | finalST hr' ha | skip hr' ha | check hr' ha | commit hr' ha
    | finalMT hr' ha | free hr' ha =>
      simp only [DelAct.idx] at hrun; rw [hr'] at hrun; cases hrun; cases ha
    | pop hr' _ _ ht =>
      simp only [DelAct.idx] at hrun; rw [hr'] at hrun; cases hrun; cases ht

/-! ## The exact effect of one loop step -/

/-- The count of the object at `w` in `H` (`0` when absent). -/
def LeanHeap.rcOf (H : LeanHeap) (w : Nat) : Int := ((H w).map (·.1.rc)).getD 0

/-- The run after a loop label, from the run before. -/
def DelAct.runAfter : DelAct → DelRun → DelRun
  | .plainLive _ _ a k _, r | .skip _ _ a k _ _, r | .commit _ _ a k _, r =>
    ⟨some (a, k + 1), r.todo, none⟩
  | .finalST _ _ a k w, r | .finalMT _ _ a k w, r => ⟨some (a, k + 1), w :: r.todo, none⟩
  | .check _ tid _ _ w _, r => ⟨r.active, r.todo, some (tid, w)⟩
  | .free .., r => ⟨none, r.todo, none⟩
  | .pop _ _ t, r => ⟨some (t, 0), r.todo.tail, none⟩
  | .start .., r | .finish .., r => r

/-- The view after a loop label: the child's count moved at `plainLive`
(`- 1`) and `commit` (`+ 1`), the object freed at `free`, else kept. -/
def DelAct.viewAfter : DelAct → AllocView → AllocView
  | .plainLive _ _ _ _ w, V => { V with heap := V.heap.setRc w (V.heap.rcOf w - 1) }
  | .commit _ _ _ _ w, V => { V with heap := V.heap.setRc w (V.heap.rcOf w + 1) }
  | .free _ _ a, V => V.freeObj a
  | _, V => V

/-- The deletion set after a loop label. -/
def DelAct.dAfter : DelAct → List Nat → List Nat
  | .finalST _ _ _ _ w, D | .finalMT _ _ _ _ w, D => w :: D
  | .free _ _ a, D => D.erase a
  | _, D => D

/-- The ledger after a loop label, at the heap before it. -/
def DelAct.lAfter : DelAct → LeanHeap → List InFlight → List InFlight
  | .plainLive _ _ a _ w, _, L | .commit _ _ a _ w, _, L | .finalST _ _ a _ w, _, L
  | .finalMT _ _ a _ w, _, L => L ++ [.stale a w]
  | .skip _ _ a _ w _, H, L =>
    L ++ (if ((H w).bind fun ow => rawCount ow.1.rc).isSome then [.skippedDrop w] else []) ++
      [.stale a w]
  | .free _ _ a, _, L => L.filter (fun x => x.src ≠ some a)
  | _, _, L => L

/-- **The exact effect of a loop step** on the run at its index, the view,
the deletion set, the ledger and `held`, as functions of the label and the
pre-state. -/
theorem DelStepAt.effect {act : DelAct} {c : Nat → Nat} {s s₁ : GState}
    (h : DelStepAt A act c s s₁) (hl : act.isLoop = true) :
    ∃ r, s.dels[act.idx]? = some r ∧ s₁.dels = s.dels.set act.idx (act.runAfter r) ∧
      s₁.V = act.viewAfter s.V ∧ s₁.D = act.dAfter s.D ∧ s₁.L = act.lAfter s.V.heap s.L ∧
      s₁.held = s.held := by
  cases h with
  | start => simp [DelAct.isLoop] at hl
  | finish => simp [DelAct.isLoop] at hl
  | plainLive hr _ _ _ _ _ _ _ _ hup hh hD hL hdl =>
    obtain ⟨o', ho', e, -⟩ := hup
    exact ⟨_, hr, hdl, by rw [e]; simp [DelAct.viewAfter, LeanHeap.rcOf, ho'], hD, hL, hh⟩
  | commit hr _ _ _ _ _ _ _ _ _ hup hh hD hL hdl =>
    obtain ⟨o', ho', e, -⟩ := hup
    exact ⟨_, hr, hdl, by rw [e]; simp [DelAct.viewAfter, LeanHeap.rcOf, ho'], hD, hL, hh⟩
  | finalST hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ hh hD hL hdl =>
    exact ⟨_, hr, hdl, hV, hD, hL, hh⟩
  | finalMT hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ _ hh hD hL hdl =>
    exact ⟨_, hr, hdl, hV, hD, hL, hh⟩
  | skip hr _ _ _ _ _ hw _ _ _ _ _ hV _ hh hD hL hdl =>
    exact ⟨_, hr, hdl, hV, hD, by rw [hL]; simp [DelAct.lAfter, hw], hh⟩
  | check hr _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ hh hL hD hdl =>
    exact ⟨_, hr, hdl, hV, hD, hL, hh⟩
  | free hr _ _ _ _ _ _ _ hfree hh hD hL hdl =>
    obtain ⟨_, _, _, _, e, -⟩ := hfree
    exact ⟨_, hr, hdl, e, hD, hL, hh⟩
  | pop hr _ _ ht _ hV _ hh hL hD hdl =>
    exact ⟨_, hr, by rw [hdl]; simp [DelAct.runAfter, DelAct.idx, ht], hV, hD, hL, hh⟩

/-- The call's loop step at its run `i`: `DelStepAt.effect` at `i`. -/
theorem OwnDelLoop.effect {tid i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) :
    ∃ r, s.g.dels[i]? = some r ∧ s₁.g.dels = s.g.dels.set i (act.runAfter r) ∧
      s₁.g.V = act.viewAfter s.g.V ∧ s₁.g.D = act.dAfter s.g.D ∧
      s₁.g.L = act.lAfter s.g.V.heap s.g.L ∧ s₁.g.held = s.g.held := by
  cases h with
  | step at_ _ loop d _ => subst at_; exact d.effect loop

/-! ## No step replaces a present object -/

/-- **Another thread's step keeps a surviving object allocator-backed, or
its heap changes are at absent addresses or exclusive objects** (not
trusted), at the step's endpoints alone: either every object present
before and after the step and allocator-backed before is allocator-backed
after (`GState.BackingKept`), or the step is an `assumed` one whose blocks
are kept and each of whose heap changes is at an absent address or at an
object exclusive to the stepping thread (`GlobalExclusive`). Neither is an
allocation history, and the second says nothing of byte changes.

What "allocator-backed after" pins (`AllocBacked`): for a body `array`,
`sarray`, `string`, `closure`, or `sealed` of a kind other than `.thunk` and
`.ref`, a block at `x` of exactly the survivor's extent after the step,
`(x, o'.extent) ∈ blocks`; for a body `ctor`, `sealed .thunk` or
`sealed .ref`, only that some block is recorded at `x`, `∃ n, (x, n) ∈
blocks`, of any size. The second is weaker: it says nothing of the block's
size against the object. Neither form states `o'.extent = o.extent`.

This is the checked support of `liveAt`'s identity, which is heap-presence
identity: a `some → some` heap entry carries its lifetime. A state pair
cannot tell an in-place change from a free and a reallocation at the same
address within one step, so the identity itself is a definition, and this
theorem proves only what the endpoints show. That a `some → some` entry is
one object is the trusted reading of the step definitions (their rows,
docs/TRUST.md): each model edge is read at its endpoints as the runtime's
step (or, as at an ensure's copying branch, its summary of several), and no
arm frees and reallocates at one address. For an `assumed` edge that
reading is the trusted interpretation of the edge alone: its kept blocks
and exclusive changes do not establish the history, nor does
`BackingKept` for the other arms. The arms' premises that support it: an adopted
object's address is absent before (`AllocView.publish`, `AllocStep.adopt`'s
heap premise); a copy's result, and an ensure's on its copying branch,
lies on fresh storage apart from the input view
(`AllocView.FreshBlock.heap_none`, Runtime.lean), so it is absent before
the old object is dropped, while an ensure of an already exclusive object
returns its input address and view; the copying branch is one model edge
summarizing several runtime actions, so the identity is read at the model
edge's endpoints, not per runtime action. Which actions it summarizes
depends on the kind: the object-array copy of a nonexclusive input
allocates, increments each element and drops the input
(`lean_copy_expand_array`, object.cpp:2424-2456 at v4.38.0-rc1, the
increments at 2440-2444), while the string and scalar-array copies allocate,
copy bytes and drop the input with no element increments (`lean_copy_string`,
object.cpp:1768-1782; `lean_copy_sarray`, 2249-2269); the freshness argument
above applies to all three;
and the other changes at a
present address are in place (counts, `write`, `slot`, `update`,
`PendStepX`'s stores, `assumed` at an exclusive object). The proof reads the
step through its legacy image (`EnvStepX.legacy`): `EnvStepP`'s dichotomy
(`EnvStepP.backingKept_or_assumed`), a retired check record keeping the view,
and a writer's partial landing (`WriterLand.backStep`). -/
theorem EnvStepX.no_replace {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat}
    {s s' : GState} (h : EnvStepX A Ψ Q P hf c p s s') :
    s.BackingKept s' ∨
      s'.V.blocks = s.V.blocks ∧ ∃ own : Nat → Nat, (∀ q, own q ≤ s.held q) ∧
        ∀ x, s'.V.heap x ≠ s.V.heap x →
          s.V.heap x = none ∨ GlobalExclusive s.V.heap s.held own s.L x := by
  rcases h.legacy with hP | ⟨g₂, t, a, hP, -, -, -, e, -⟩ | ⟨t, w, a, k, -, hl⟩
  · exact hP.backingKept_or_assumed
  · have hV : s'.V = g₂.V := by rw [e]
    rcases hP.backingKept_or_assumed with hk | ⟨hb, own, hown, hx⟩
    · exact .inl fun x o o' ho ho' hb => by rw [hV] at ho' ⊢; exact hk x o o' ho ho' hb
    · exact .inr ⟨by rw [hV]; exact hb, own, hown, fun x hne => hx x (by rwa [hV] at hne)⟩
  · exact .inl hl.backStep.1

/-- `EnvStepX.no_replace` at another thread's split edge. -/
theorem OtherStepT.no_replace {Ψ : RetPolicy} {Q P : Nat → Prop} {t : Nat} {cw : Nat → Prop}
    {hf c p : Nat → Nat} {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s') :
    s.g.BackingKept s'.g ∨
      s'.g.V.blocks = s.g.V.blocks ∧ ∃ own : Nat → Nat, (∀ q, own q ≤ s.g.held q) ∧
        ∀ x, s'.g.V.heap x ≠ s.g.V.heap x →
          s.g.V.heap x = none ∨ GlobalExclusive s.g.V.heap s.g.held own s.g.L x :=
  h.step.no_replace

/-- A loop label's view adds no object and keeps every survivor's
allocation: only `free` removes one, and the counts it moves are in place. -/
theorem DelAct.viewAfter_keep (act : DelAct) (V : AllocView) :
    (∀ x, ((act.viewAfter V).heap x).isSome → (V.heap x).isSome) ∧
      ∀ x o o', V.heap x = some o → (act.viewAfter V).heap x = some o' →
        AllocBacked V x o → AllocBacked (act.viewAfter V) x o' := by
  have setRc_keep : ∀ (w : Nat) (r : Int),
      (∀ x, ((V.heap.setRc w r) x).isSome → (V.heap x).isSome) ∧
        ∀ x o o', V.heap x = some o → (V.heap.setRc w r) x = some o' →
          AllocBacked V x o → AllocBacked { V with heap := V.heap.setRc w r } x o' := by
    intro w r
    refine ⟨fun x hx => ?_, fun x o o' ho ho' hb => ?_⟩
    · simp only [LeanHeap.setRc] at hx; split at hx <;> simp_all
    · simp only [LeanHeap.setRc] at ho'
      split at ho'
      · rename_i e; subst e; rw [ho] at ho'; simp only [Option.map_some, Option.some.injEq] at ho'
        subst ho'
        obtain ⟨hd, b⟩ := o
        exact AllocBacked.transfer hb rfl (by cases b <;> rfl) fun _ h => h
      · rw [ho] at ho'; cases ho'; exact AllocBacked.transfer hb rfl rfl fun _ h => h
  cases act with
  | plainLive _ _ _ _ w => exact setRc_keep w _
  | commit _ _ _ _ w => exact setRc_keep w _
  | free _ _ a =>
    refine ⟨fun x hx => ?_, fun x o o' ho ho' hb => ?_⟩
    · simp only [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase] at hx
      split at hx <;> simp_all
    · simp only [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase] at ho' ⊢
      split at ho'
      · cases ho'
      · rename_i hxa; rw [ho] at ho'; cases ho'
        exact AllocBacked.transfer hb rfl rfl fun n hn => List.mem_filter.mpr ⟨hn, by simpa using hxa⟩
  | _ => exact ⟨fun _ h => h, fun x o o' ho ho' hb => by
      simp only [DelAct.viewAfter] at ho' ⊢; rw [ho] at ho'; cases ho'; exact hb⟩

/-- **The call's loop step adds no object and keeps every survivor's
allocation** (`DelStepAt.effect`, `DelAct.viewAfter_keep`). -/
theorem OwnDelLoop.no_replace {tid i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) :
    (∀ x, (s₁.g.V.heap x).isSome → (s.g.V.heap x).isSome) ∧ s.g.BackingKept s₁.g := by
  obtain ⟨-, -, -, hV, -⟩ := h.effect
  obtain ⟨hadd, hkeep⟩ := act.viewAfter_keep s.g.V
  exact ⟨fun x hx => hadd x (by rw [← hV]; exact hx),
    fun x o o' ho ho' hb => by rw [hV] at ho' ⊢; exact hkeep x o o' ho ho' hb⟩

/-! ## The own start and exit add no object -/

/-- The call's deletion start keeps the view (`OwnDelStart.frameAt`). -/
theorem OwnDelStart.view_eq {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) : s₁.g.V = s.g.V :=
  h.frameAt.2.2.2.2.1

/-- The call's deletion exit keeps the view (`OwnDelFinish.frameAt`). -/
theorem OwnDelFinish.view_eq {tid i : Nat} {s s₁ : RunState} (h : OwnDelFinish A tid i s s₁) :
    s₁.g.V = s.g.V :=
  h.frameAt.2.2.1

/-! ## The spine of the call's deletion along a trace -/

/-- One edge of the call's deletion's spine: a loop step at the cursor with
its label, the exit at the cursor, or another thread's edge with the edit
the sequencing relation carries and the cursor after it. -/
inductive DelEdge where
  | loop (i : Nat) (act : DelAct)
  | finish (i : Nat)
  | env (e : DelsEdit) (i₁ : Nat)
  deriving DecidableEq, Repr

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **The call's deletion along a trace, from cursor `i`, with its spine**
(not trusted): each own edge a loop step at the cursor (`OwnDelLoop`) or
the exit there (`OwnDelFinish`), which ends the walk (`done = true`); each
other thread's edge its step (`OtherStepT`), its frame on the call's
releases (`RelFrame`) and an edit it admits with the cursor after it. The
walk may stop before the exit (`done = false`). The spine records what
`SeqRD` carries only in `Prop`: the cursor at each edge and the edit. -/
inductive DelWalk (A : AddrProfile) (Ψ : RetPolicy) (Q P : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) : Bool → Nat → RunState → List RunStep → List DelEdge → Prop
  | stop {i : Nat} {s : RunState} : DelWalk A Ψ Q P tid hf false i s [] []
  | finish {i : Nat} {c p : Nat → Nat} {s s₁ : RunState} :
      OwnDelFinish A tid i s s₁ →
      DelWalk A Ψ Q P tid hf true i s [⟨true, c, p, s₁⟩] [.finish i]
  | loop {d : Bool} {i : Nat} {act : DelAct} {c p : Nat → Nat} {s s₁ : RunState}
      {tr : List RunStep} {sp : List DelEdge} :
      OwnDelLoop A tid i act s s₁ → DelWalk A Ψ Q P tid hf d i s₁ tr sp →
      DelWalk A Ψ Q P tid hf d i s (⟨true, c, p, s₁⟩ :: tr) (.loop i act :: sp)
  | env {d : Bool} {i i₁ : Nat} {e : DelsEdit} {c p : Nat → Nat} {s s₁ : RunState}
      {tr : List RunStep} {sp : List DelEdge} :
      (∃ cw, OtherStepT A Ψ Q P tid cw hf c p s s₁) → RelFrame tid s s₁ →
      e.Apply s.g.dels s₁.g.dels → e.cursor i = some i₁ →
      DelWalk A Ψ Q P tid hf d i₁ s₁ tr sp →
      DelWalk A Ψ Q P tid hf d i s (⟨false, c, p, s₁⟩ :: tr) (.env e i₁ :: sp)

/-! ## Cuts and allocation lifetimes -/

/-- The state at cut `k` of a trace from `s`: cut `0` is `s`, cut `k + 1`
the state after the trace's step `k`. -/
def cutAt (s : RunState) (tr : List RunStep) (k : Nat) : RunState :=
  RunStep.last s (tr.take k)

/-- An allocation lifetime: an address and the cut at which the object now
there appeared in the heap (`0`: present at the trace's first cut). -/
structure DelLifetime where
  addr : Nat
  birth : Nat
  deriving DecidableEq, Repr

/-- The birth cut of the object at `x` at cut `k`, read off heap presence
alone: `none` when `x` is absent at `k`; a `none → some` change between
cuts `k` and `k + 1` is a birth at `k + 1`; `some → some` carries the
lifetime. -/
def liveAt (s : RunState) (tr : List RunStep) (x : Nat) : Nat → Option Nat
  | 0 => if ((cutAt s tr 0).g.V.heap x).isSome then some 0 else none
  | k + 1 =>
    match (cutAt s tr k).g.V.heap x, (cutAt s tr (k + 1)).g.V.heap x with
    | _, none => none
    | none, some _ => some (k + 1)
    | some _, some _ => liveAt s tr x k

/-- The lifetime at `x` at cut `k`, when `x` is present. -/
def lifetimeAt (s : RunState) (tr : List RunStep) (x k : Nat) : Option DelLifetime :=
  (liveAt s tr x k).map (⟨x, ·⟩)

theorem liveAt_isSome {s : RunState} {tr : List RunStep} {x : Nat} :
    ∀ k, (liveAt s tr x k).isSome = ((cutAt s tr k).g.V.heap x).isSome
  | 0 => by simp only [liveAt]; split <;> simp_all
  | k + 1 => by
    simp only [liveAt]
    split
    · simp_all
    · simp_all
    · rename_i h₀ h₁; rw [liveAt_isSome k, h₀, h₁]; rfl

/-- Present at two consecutive cuts, the lifetime is carried. -/
theorem liveAt_succ_of_present {s : RunState} {tr : List RunStep} {x k : Nat}
    (h₀ : ((cutAt s tr k).g.V.heap x).isSome) (h₁ : ((cutAt s tr (k + 1)).g.V.heap x).isSome) :
    liveAt s tr x (k + 1) = liveAt s tr x k := by
  obtain ⟨o₀, e₀⟩ := Option.isSome_iff_exists.mp h₀
  obtain ⟨o₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  simp only [liveAt, e₀, e₁]

/-- **Between cuts `j ≤ k` at which `x` is present throughout, the lifetime
is constant.** -/
theorem liveAt_stable {s : RunState} {tr : List RunStep} {x j : Nat} :
    ∀ {k}, j ≤ k → (∀ m, j ≤ m → m ≤ k → ((cutAt s tr m).g.V.heap x).isSome) →
      liveAt s tr x k = liveAt s tr x j
  | 0, hjk, _ => by rw [Nat.le_zero.mp hjk]
  | k + 1, hjk, hp => by
    rcases Nat.lt_or_eq_of_le hjk with hlt | heq
    · rw [liveAt_succ_of_present (hp k (by omega) (by omega)) (hp (k + 1) hjk (Nat.le_refl _))]
      exact liveAt_stable (by omega) fun m h₁ h₂ => hp m h₁ (by omega)
    · rw [heq]

/-! ## The run along the spine -/

/-- The run after one spine edge: a loop label's `runAfter`; another
thread's edge and the exit keep it. -/
def DelEdge.runStep : DelEdge → DelRun → DelRun
  | .loop _ act, r => act.runAfter r
  | _, r => r

/-- The cursor after one spine edge. -/
def DelEdge.cursorStep : DelEdge → Nat → Nat
  | .env _ i₁, _ => i₁
  | _, i => i

/-- Whether a spine edge is the exit. -/
def DelEdge.isFinish : DelEdge → Bool
  | .finish _ => true
  | _ => false

/-- A spine edge with its indices erased: a loop label's run index, the
exit's index, and another thread's edit and cursor. -/
def DelEdge.erase : DelEdge → DelEdge
  | .loop _ act => .loop 0 act.eraseIdx
  | .finish _ => .finish 0
  | .env _ _ => .env .keep 0

/-- The run after a spine prefix, from the run `r`. -/
def runOf (r : DelRun) (sp : List DelEdge) : DelRun := sp.foldl (fun r e => e.runStep r) r

/-- The cursor after a spine prefix, from the cursor `i`. -/
def cursorOf (i : Nat) (sp : List DelEdge) : Nat := sp.foldl (fun i e => e.cursorStep i) i

theorem runAfter_eraseIdx (act : DelAct) (r : DelRun) : act.eraseIdx.runAfter r = act.runAfter r := by
  cases act <;> rfl

/-- **A `SeqRD` trace in the call's deletion has a spine** (not trusted):
from a cut at phase `del a i` whose run at `i` exists, the trace splits into
a walk with its spine and a remainder: the walk covers the whole trace
without reaching the exit, or ends at the exit, after which the remainder
is a `SeqRD` trace from `idle`. Each prefix of the walk before the exit is
a `SeqRD` trace to the phase `del a` at the spine's cursor, and the whole
walk, if it reaches the exit, one to `idle`. -/
theorem SeqRD.walk {φₑ : PhaseRD} {a : Nat} :
    ∀ {i : Nat} {s : RunState} {tr : List RunStep} {W : List Nat},
      SeqRD A Ψ Q₀ Q P tid hf W (.del a i) s tr φₑ → (∃ r, s.g.dels[i]? = some r) →
      ∃ (d : Bool) (tr₁ tr₂ : List RunStep) (sp : List DelEdge), tr = tr₁ ++ tr₂ ∧
        DelWalk A Ψ Q P tid hf d i s tr₁ sp ∧
        ((d = false ∧ tr₂ = []) ∨
          (d = true ∧ SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s tr₁) (.base .idle) (RunStep.last s tr₁)
            tr₂ φₑ)) ∧
        (∀ k, (∀ e ∈ sp.take k, e.isFinish = false) →
          SeqRD A Ψ Q₀ Q P tid hf W (.del a i) s (tr₁.take k) (.del a (cursorOf i (sp.take k)))) ∧
        (d = true → SeqRD A Ψ Q₀ Q P tid hf W (.del a i) s tr₁ (.base .idle))
  | i, s, [], _, _, _ =>
    ⟨false, [], [], [], rfl, .stop, .inl ⟨rfl, rfl⟩, fun _ _ => by rw [List.take_nil, List.take_nil]; exact .done _ _ _,
      fun h => nomatch h⟩
  | i, s, ⟨false, c, p, s₁⟩ :: tr, W, h, ⟨r, hr⟩ => by
    obtain ⟨φₘ, hh, hrest⟩ := (GRunS.SeqOn.append_iff (tr₁ := [⟨false, c, p, s₁⟩]) (tr₂ := tr)).mp h
    obtain ⟨hst, hrf, e, i₁, hc, happ, hr₁, rest₀⟩ := SeqRD.delCursor hh hr
    cases rest₀
    obtain ⟨d, tr₁, tr₂, sp, htr, hw, hend, hpre, hdone⟩ := SeqRD.walk hrest ⟨r, hr₁⟩
    refine ⟨d, ⟨false, c, p, s₁⟩ :: tr₁, tr₂, .env e i₁ :: sp, by rw [htr]; rfl,
      .env ⟨_, hst⟩ hrf happ hc hw, hend, fun k hk => ?_, fun hd =>
        (GRunS.SeqOn.append_iff (tr₁ := [⟨false, c, p, s₁⟩])).mpr ⟨_, hh, hdone hd⟩⟩
    cases k with
    | zero => exact .done _ _ _
    | succ k =>
      have := hpre k fun e he => hk e (List.mem_cons_of_mem _ he)
      exact (GRunS.SeqOn.append_iff (tr₁ := [⟨false, c, p, s₁⟩])).mpr ⟨_, hh, this⟩
  | i, s, ⟨true, c, p, s₁⟩ :: tr, W, h, ⟨r, hr⟩ => by
    obtain ⟨φₘ, hh, hrest⟩ := (GRunS.SeqOn.append_iff (tr₁ := [⟨true, c, p, s₁⟩]) (tr₂ := tr)).mp h
    rcases SeqRD.ownFrame hh with ⟨act, hl, rest₀⟩ | ⟨hfin, rest₀⟩
    · cases rest₀
      obtain ⟨r', hr', hdl, -⟩ := hl.effect
      have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr').1
      obtain ⟨d, tr₁, tr₂, sp, htr, hw, hend, hpre, hdone⟩ :=
        SeqRD.walk hrest ⟨_, by show s₁.g.dels[i]? = _; rw [hdl, List.getElem?_set_self hlt]⟩
      refine ⟨d, ⟨true, c, p, s₁⟩ :: tr₁, tr₂, .loop i act :: sp, by rw [htr]; rfl,
        .loop hl hw, hend, fun k hk => ?_, fun hd =>
          (GRunS.SeqOn.append_iff (tr₁ := [⟨true, c, p, s₁⟩])).mpr ⟨_, hh, hdone hd⟩⟩
      cases k with
      | zero => exact .done _ _ _
      | succ k =>
        have := hpre k fun e he => hk e (List.mem_cons_of_mem _ he)
        exact (GRunS.SeqOn.append_iff (tr₁ := [⟨true, c, p, s₁⟩])).mpr ⟨_, hh, this⟩
    · cases rest₀
      refine ⟨true, [⟨true, c, p, s₁⟩], tr, [.finish i], rfl, .finish hfin, .inr ⟨rfl, hrest⟩,
        fun k hk => ?_, fun _ => hh⟩
      cases k with
      | zero => exact .done _ _ _
      | succ k => simp [DelEdge.isFinish] at hk

/-- **The call's run is the spine's fold** (not trusted): at every cut of a
walk before its exit, the run at the cursor the spine gives is the run the
spine's labels make from the first run. -/
theorem DelWalk.run_at {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {r : DelRun}
    (hr : s.g.dels[i]? = some r) :
    ∀ k, (∀ e ∈ sp.take k, e.isFinish = false) →
      (cutAt s tr k).g.dels[cursorOf i (sp.take k)]? = some (runOf r (sp.take k)) := by
  induction h generalizing r with
  | stop => intro k _; simpa [cutAt, cursorOf, runOf, RunStep.last] using hr
  | finish =>
    intro k hk
    cases k with
    | zero => simpa [cutAt, cursorOf, runOf, RunStep.last] using hr
    | succ k => simp [DelEdge.isFinish] at hk
  | @loop _ i act _ _ s s₁ _ _ hl _ ih =>
    intro k hk
    cases k with
    | zero => simpa [cutAt, cursorOf, runOf, RunStep.last] using hr
    | succ k =>
      obtain ⟨r', hr', hdl, -⟩ := hl.effect
      rw [hr] at hr'; cases hr'
      have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
      have := ih (r := act.runAfter r) (by rw [hdl, List.getElem?_set_self hlt]) k
        (fun e he => hk e (List.mem_cons_of_mem _ he))
      simpa [cutAt, cursorOf, runOf, DelEdge.runStep, DelEdge.cursorStep, RunStep.last] using this
  | env _ _ happ hc _ ih =>
    intro k hk
    cases k with
    | zero => simpa [cutAt, cursorOf, runOf, RunStep.last] using hr
    | succ k =>
      have := ih (DelsEdit.cursor_run hr happ hc) k (fun e he => hk e (List.mem_cons_of_mem _ he))
      simpa [cutAt, cursorOf, runOf, DelEdge.runStep, DelEdge.cursorStep, RunStep.last] using this

/-- **Two spines of one trace agree once their indices are erased** (not
trusted; the bare-trace corollary): two walks over the same trace from the
same cut, at cursors holding the same run, end alike and have the same
spine with every run index, exit index, edit and cursor erased. With three
equal runs the cursors can differ (`DelsEdit.cursor`); the labels'
objects, slots, children and counts, and so every account read off the
erased spine and the cuts, cannot. -/
theorem DelWalk.erase_eq {d d' : Bool} {i i' : Nat} {s : RunState} {tr : List RunStep}
    {sp sp' : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp)
    (h' : DelWalk A Ψ Q P tid hf d' i' s tr sp') {r : DelRun}
    (hr : s.g.dels[i]? = some r) (hr' : s.g.dels[i']? = some r) :
    d = d' ∧ sp.map DelEdge.erase = sp'.map DelEdge.erase := by
  induction h generalizing i' sp' d' r with
  | stop => cases h'; exact ⟨rfl, rfl⟩
  | finish hfin =>
    cases h' with
    | finish => exact ⟨rfl, rfl⟩
    | loop hl' _ => exact (hfin.not_loop hl' (by rw [hr, hr'])).elim
  | @loop _ i act _ _ s s₁ _ _ hl _ ih =>
    cases h' with
    | finish hfin' => exact (hfin'.not_loop hl (by rw [hr, hr'])).elim
    | @loop _ _ act' _ _ _ _ _ sp'' hl' hw' =>
      have he := hl.label_unique_run hl' (by rw [hr, hr'])
      obtain ⟨r₁, hr₁, hdl, -⟩ := hl.effect
      obtain ⟨r₂, hr₂, hdl', -⟩ := hl'.effect
      rw [hr] at hr₁; cases hr₁
      rw [hr'] at hr₂; cases hr₂
      have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
      have hlt' : i' < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr').1
      obtain ⟨hd, hsp⟩ := ih hw' (r := act.runAfter r) (by rw [hdl, List.getElem?_set_self hlt])
        (by rw [hdl', List.getElem?_set_self hlt', ← runAfter_eraseIdx act', ← he,
          runAfter_eraseIdx])
      exact ⟨hd, by simp [DelEdge.erase, he, hsp]⟩
  | env _ _ happ hc _ ih =>
    cases h' with
    | env _ _ happ' hc' hw' =>
      obtain ⟨hd, hsp⟩ := ih hw' (DelsEdit.cursor_run hr happ hc) (DelsEdit.cursor_run hr' happ' hc')
      exact ⟨hd, by simp [DelEdge.erase, hsp]⟩

/-! ## The structure of the account: activations, frees and claims -/

/-- What a loop label asks of the run it acts on: a discharge or a check at
the active slot, with no record open, or a landing (`commit`, `finalMT`) at
the active slot, with the record open by its thread on its child; a final
claim (`finalST`, `finalMT`) with the worklist's head packable, as its link
is written; a free of
the active source with no record open; a pop of the worklist's head with no
source active and no record open. A start or an exit is no loop label: it
meets no guard. -/
def DelAct.Guard : DelAct → DelRun → Prop
  | .plainLive _ _ a k _, r | .skip _ _ a k _ _, r
  | .check _ _ a k _ _, r => r.active = some (a, k) ∧ r.rel = none
  | .finalST _ _ a k _, r =>
    r.active = some (a, k) ∧ r.rel = none ∧ Packable (r.todo.head?.getD 0)
  | .commit _ t a k w, r => r.active = some (a, k) ∧ r.rel = some (t, w)
  | .finalMT _ t a k w, r =>
    r.active = some (a, k) ∧ r.rel = some (t, w) ∧ Packable (r.todo.head?.getD 0)
  | .free _ _ a, r => (∃ k, r.active = some (a, k)) ∧ r.rel = none
  | .pop _ _ t, r => r.active = none ∧ r.rel = none ∧ r.todo.head? = some t
  | .start .., _ | .finish .., _ => False

/-- A loop step's label meets its guard at the run it acts on. -/
theorem DelStepAt.guard {act : DelAct} {c : Nat → Nat} {s s₁ : GState} {r : DelRun}
    (h : DelStepAt A act c s s₁) (hl : act.isLoop = true) (hr : s.dels[act.idx]? = some r) :
    act.Guard r := by
  cases h with
  | start => simp [DelAct.isLoop] at hl
  | finish => simp [DelAct.isLoop] at hl
  | plainLive hr' ha hrel | skip hr' ha hrel | check hr' ha hrel | commit hr' ha hrel =>
    simp only [DelAct.idx] at hr; rw [hr] at hr'; cases hr'; exact ⟨ha, hrel⟩
  | finalST hr' ha hrel _ _ _ _ _ _ _ _ _ _ _ hpk | finalMT hr' ha hrel _ _ _ _ _ _ _ _ _ _ _ hpk =>
    simp only [DelAct.idx] at hr; rw [hr] at hr'; cases hr'; exact ⟨ha, hrel, hpk⟩
  | free hr' ha hrel =>
    simp only [DelAct.idx] at hr; rw [hr] at hr'; cases hr'; exact ⟨⟨_, ha⟩, hrel⟩
  | pop hr' ha hrel ht =>
    simp only [DelAct.idx] at hr; rw [hr] at hr'; cases hr'; exact ⟨ha, hrel, by rw [ht]; rfl⟩

/-- A label sequence whose every label meets its guard at the run the labels
before it make. -/
inductive Guarded : DelRun → List DelAct → Prop
  | nil {r : DelRun} : Guarded r []
  | cons {r : DelRun} {act : DelAct} {l : List DelAct} :
      act.Guard r → Guarded (act.runAfter r) l → Guarded r (act :: l)

/-- A spine edge's label, at a loop step. -/
def DelEdge.label? : DelEdge → Option DelAct
  | .loop _ act => some act
  | _ => none

/-- The spine's loop labels, in order. -/
def spineActs (sp : List DelEdge) : List DelAct := sp.filterMap DelEdge.label?

/-- The run after a label sequence. -/
def runAfterActs (r : DelRun) (l : List DelAct) : DelRun := l.foldl (fun r act => act.runAfter r) r

theorem runOf_eq (r : DelRun) (sp : List DelEdge) : runOf r sp = runAfterActs r (spineActs sp) := by
  induction sp generalizing r with
  | nil => rfl
  | cons e sp ih =>
    cases e <;> simp only [runOf, List.foldl_cons, DelEdge.runStep, spineActs, List.filterMap_cons,
      DelEdge.label?, runAfterActs] at ih ⊢ <;> exact ih _

/-- **Along a walk, every label meets its guard** (not trusted). -/
theorem DelWalk.guarded {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {r : DelRun}
    (hr : s.g.dels[i]? = some r) : Guarded r (spineActs sp) := by
  induction h generalizing r with
  | stop => exact .nil
  | finish => exact .nil
  | @loop _ i act _ _ s s₁ _ _ hl _ ih =>
    obtain ⟨r', hr', hdl, -⟩ := hl.effect
    rw [hr] at hr'; cases hr'
    have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
    have hg : act.Guard r := by
      cases hl with
      | step at_ _ loop d _ => subst at_; exact d.guard loop hr
    exact .cons hg (ih (by rw [hdl, List.getElem?_set_self hlt]))
  | env _ _ happ hc _ ih => exact ih (DelsEdit.cursor_run hr happ hc)

/-- The source a label activates: a pop's head. -/
def DelAct.activates? : DelAct → Option Nat
  | .pop _ _ t => some t
  | _ => none

/-- The source a label frees. -/
def DelAct.freeOf? : DelAct → Option Nat
  | .free _ _ a => some a
  | _ => none

/-- The child a label claims onto the worklist. -/
def DelAct.claims? : DelAct → Option Nat
  | .finalST _ _ _ _ w | .finalMT _ _ _ _ w => some w
  | _ => none

/-- **Frees in activation order** (not trusted): along guarded labels, the
sources active at the start followed by those the labels activate are the
sources the labels free followed by the one active at the end. Each source
is freed before the next is activated. -/
theorem Guarded.activation_order {r : DelRun} {l : List DelAct} (h : Guarded r l) :
    (r.active.map (·.1)).toList ++ l.filterMap DelAct.activates? =
      l.filterMap DelAct.freeOf? ++ ((runAfterActs r l).active.map (·.1)).toList := by
  induction h with
  | nil => simp [runAfterActs]
  | @cons r act l hg _ ih =>
    cases act <;> simp only [DelAct.Guard] at hg <;>
      simp only [List.filterMap_cons, DelAct.activates?, DelAct.freeOf?, runAfterActs,
        List.foldl_cons, DelAct.runAfter] at ih ⊢
    all_goals first
      | exact hg.elim
      | exact ih
      | (obtain ⟨hg, -⟩ := hg; simpa [hg] using ih)
      | (obtain ⟨⟨k, hk⟩, -⟩ := hg; simpa [hk] using ih)

/-- **Claims are the worklist and the activations** (not trusted): along
guarded labels, the children they claim followed by the worklist at the
start are, up to order, the worklist at the end followed by the sources they
activate. -/
theorem Guarded.claims_perm {r : DelRun} {l : List DelAct} (h : Guarded r l) :
    (l.filterMap DelAct.claims? ++ r.todo).Perm
      ((runAfterActs r l).todo ++ l.filterMap DelAct.activates?) := by
  induction h with
  | nil => simp [runAfterActs]
  | @cons r act l hg _ ih =>
    cases act <;> simp only [List.filterMap_cons, DelAct.activates?, DelAct.claims?, runAfterActs,
        List.foldl_cons, DelAct.runAfter] at ih ⊢
    all_goals first
      | exact ih
      | exact (List.perm_middle.symm.trans ih)
      | (obtain ⟨-, -, ht⟩ := hg
         cases hrt : r.todo with
         | nil => rw [hrt] at ht; cases ht
         | cons t' rest =>
           rw [hrt] at ht ih; cases ht
           exact (List.perm_middle.trans (List.Perm.cons _ ih)).trans List.perm_middle.symm)

theorem Guarded.of_append {r : DelRun} {l₁ l₂ : List DelAct} (h : Guarded r (l₁ ++ l₂)) :
    Guarded r l₁ := by
  induction l₁ generalizing r with
  | nil => exact .nil
  | cons act l ih => cases h with | cons hg h => exact .cons hg (ih h)

/-- The landing a label makes: its thread, source, slot and child. -/
def DelAct.lands? : DelAct → Option (Nat × Nat × Nat × Nat)
  | .commit _ t a k w | .finalMT _ t a k w => some (t, a, k, w)
  | _ => none

/-- The check a label opens: its thread, source, slot and child. -/
def DelAct.checks? : DelAct → Option (Nat × Nat × Nat × Nat)
  | .check _ t a k w _ => some (t, a, k, w)
  | _ => none

/-- **Each landing is paired with the check before it** (not trusted):
along guarded labels, a landing (`commit`, `finalMT`) at label `j` is
either the first label, the run then having the record open on its child at
its slot, or the label right after the check by its thread at the same
source, slot and child. -/
theorem Guarded.paired {r : DelRun} {l : List DelAct} (h : Guarded r l) :
    ∀ (j t a k w : Nat), (l[j]?.bind DelAct.lands?) = some (t, a, k, w) →
      (j = 0 ∧ r.active = some (a, k) ∧ r.rel = some (t, w)) ∨
        ∃ j', j = j' + 1 ∧ (l[j']?.bind DelAct.checks?) = some (t, a, k, w) := by
  induction h with
  | nil => intro j t a k w hx; simp at hx
  | @cons r act l hg _ ih =>
    intro j t a k w hx
    cases j with
    | zero =>
      refine .inl ⟨rfl, ?_⟩
      simp only [List.getElem?_cons_zero, Option.bind_some] at hx
      cases act <;> simp only [DelAct.lands?, reduceCtorEq] at hx
      all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at hx
                 obtain ⟨rfl, rfl, rfl, rfl⟩ := hx; first | exact hg | exact ⟨hg.1, hg.2.1⟩)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hx
      rcases ih j t a k w hx with ⟨rfl, hact, hrel⟩ | ⟨j', rfl, hj'⟩
      · refine .inr ⟨0, rfl, ?_⟩
        simp only [List.getElem?_cons_zero, Option.bind_some]
        cases act <;> simp only [DelAct.Guard] at hg <;>
          simp only [DelAct.runAfter, reduceCtorEq] at hact hrel
        all_goals first
          | exact hg.elim
          | (simp only [Option.some.injEq, Prod.mk.injEq] at hrel
             obtain ⟨rfl, rfl⟩ := hrel
             rw [hg.1] at hact
             simp only [Option.some.injEq, Prod.mk.injEq] at hact
             obtain ⟨rfl, rfl⟩ := hact
             rfl)
      · exact .inr ⟨j' + 1, rfl, by simpa using hj'⟩

/-- `Guarded.paired` from a run with no record open: every landing is right
after its check. -/
theorem Guarded.paired_of_none {r : DelRun} {l : List DelAct} (h : Guarded r l) (hr : r.rel = none) :
    ∀ (j t a k w : Nat), (l[j]?.bind DelAct.lands?) = some (t, a, k, w) →
      ∃ j', j = j' + 1 ∧ (l[j']?.bind DelAct.checks?) = some (t, a, k, w) := by
  intro j t a k w hx
  rcases h.paired j t a k w hx with ⟨-, -, hrel⟩ | h'
  · rw [hr] at hrel; cases hrel
  · exact h'

/-- The slot a label discharges: its source and slot. -/
def DelAct.discharges? : DelAct → Option (Nat × Nat)
  | .plainLive _ _ a k _ | .finalST _ _ a k _ | .skip _ _ a k _ _ | .commit _ _ a k _
  | .finalMT _ _ a k _ => some (a, k)
  | _ => none

/-- The slots the run's active source has discharged: its slots below the
active one. -/
def DelRun.scannedSlots (r : DelRun) : List (Nat × Nat) :=
  match r.active with
  | some (a, k) => (List.range k).map fun j => (a, j)
  | none => []

/-- The source and slot count of each free along a label sequence: the run's
active source and slot at the free. -/
def freedSlots : DelRun → List DelAct → List (Nat × Nat)
  | _, [] => []
  | r, act :: l => (if act.freeOf?.isSome then r.active.toList else []) ++ freedSlots (act.runAfter r) l

/-- Each source's slots below a count, in order. -/
def expandSlots (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.flatMap fun p => (List.range p.2).map fun j => (p.1, j)

/-- **The discharges are the freed sources' slots then the active prefix**
(not trusted): along guarded labels, the slots already discharged
at the start followed by those the labels discharge are, in order, each
freed source's slots below its slot at the free, followed by the active
source's slots below its active one at the end. -/
theorem Guarded.slots {r : DelRun} {l : List DelAct} (h : Guarded r l) :
    r.scannedSlots ++ l.filterMap DelAct.discharges? =
      expandSlots (freedSlots r l) ++ (runAfterActs r l).scannedSlots := by
  induction h with
  | nil => simp [freedSlots, expandSlots, runAfterActs]
  | @cons r act l hg _ ih =>
    have step : r.scannedSlots ++ act.discharges?.toList =
        expandSlots (if act.freeOf?.isSome then r.active.toList else []) ++
          (act.runAfter r).scannedSlots := by
      cases act <;> simp only [DelAct.Guard] at hg
      case free => obtain ⟨⟨k, ha⟩, -⟩ := hg; simp [DelRun.scannedSlots, DelAct.runAfter,
        DelAct.discharges?, DelAct.freeOf?, expandSlots, ha]
      case pop => obtain ⟨ha, -⟩ := hg; simp [DelRun.scannedSlots, DelAct.runAfter,
        DelAct.discharges?, DelAct.freeOf?, expandSlots, ha]
      all_goals obtain ⟨ha, -⟩ := hg; simp [DelRun.scannedSlots, DelAct.runAfter,
        DelAct.discharges?, DelAct.freeOf?, expandSlots, ha, List.range_succ]
    have hf : (act :: l).filterMap DelAct.discharges? =
        act.discharges?.toList ++ l.filterMap DelAct.discharges? := by
      cases hd : act.discharges? <;> simp [hd]
    have hrun : runAfterActs r (act :: l) = runAfterActs (act.runAfter r) l := rfl
    rw [hf, hrun, freedSlots, ← List.append_assoc, step, List.append_assoc, ih]
    simp [expandSlots, List.flatMap_append]

theorem spineActs_take_append_drop (sp : List DelEdge) (k : Nat) :
    spineActs (sp.take k) ++ spineActs (sp.drop k) = spineActs sp := by
  simp only [spineActs, ← List.filterMap_append, List.take_append_drop]

/-- A walk that reaches the exit leaves the call's run empty: the exit asks
it (`OwnDelFinish.frameAt`). -/
theorem DelWalk.done_run {i : Nat} {s : RunState} {tr : List RunStep} {sp : List DelEdge}
    (h : DelWalk A Ψ Q P tid hf true i s tr sp) {r : DelRun} (hr : s.g.dels[i]? = some r) :
    runOf r sp = ⟨none, [], none⟩ := by
  generalize hd : true = d at h
  induction h generalizing r with
  | stop => cases hd
  | finish hfin =>
    obtain ⟨hr', -⟩ := hfin.frameAt
    rw [hr] at hr'; cases hr'; rfl
  | @loop _ i act _ _ s s₁ _ _ hl _ ih =>
    obtain ⟨r', hr', hdl, -⟩ := hl.effect
    rw [hr] at hr'; cases hr'
    have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
    exact ih (by rw [hdl, List.getElem?_set_self hlt]; rfl) hd
  | env _ _ happ hc _ ih => exact ih (DelsEdit.cursor_run hr happ hc) hd

/-- **The account's order at every cut of the call's deletion** (not
trusted): from the start's run, the root `a` active at slot `0` with an
empty worklist, at every cut of a walk before its exit, the root followed by
the sources the labels so far activate are the sources they free followed by
the one active at the cut; and the children they claim are, up to order,
the worklist at the cut followed by the sources activated. -/
theorem DelWalk.order_at {d : Bool} {i a : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp)
    (hr : s.g.dels[i]? = some ⟨some (a, 0), [], none⟩) (k : Nat) :
    a :: (spineActs (sp.take k)).filterMap DelAct.activates? =
        (spineActs (sp.take k)).filterMap DelAct.freeOf? ++
          ((runOf ⟨some (a, 0), [], none⟩ (sp.take k)).active.map (·.1)).toList ∧
      ((spineActs (sp.take k)).filterMap DelAct.claims?).Perm
        ((runOf ⟨some (a, 0), [], none⟩ (sp.take k)).todo ++
          (spineActs (sp.take k)).filterMap DelAct.activates?) := by
  have hg : Guarded ⟨some (a, 0), [], none⟩ (spineActs (sp.take k)) := by
    have := h.guarded hr
    rw [← spineActs_take_append_drop sp k] at this
    exact this.of_append
  rw [runOf_eq]
  exact ⟨hg.activation_order, by simpa using hg.claims_perm⟩

/-- **At the exit, frees are the activations, in order** (not trusted): a
walk from the start's run that reaches the exit frees the root and then each
source it activates, in the order it activates them, and the children it
claims are, up to order, exactly the sources it activates: none is left
pending. -/
theorem DelWalk.order_done {i a : Nat} {s : RunState} {tr : List RunStep} {sp : List DelEdge}
    (h : DelWalk A Ψ Q P tid hf true i s tr sp)
    (hr : s.g.dels[i]? = some ⟨some (a, 0), [], none⟩) :
    (spineActs sp).filterMap DelAct.freeOf? = a :: (spineActs sp).filterMap DelAct.activates? ∧
      ((spineActs sp).filterMap DelAct.claims?).Perm ((spineActs sp).filterMap DelAct.activates?) := by
  have hg := h.guarded hr
  have hend := h.done_run hr
  rw [runOf_eq] at hend
  have h1 := hg.activation_order
  have h2 := hg.claims_perm
  rw [hend] at h1 h2
  simp only [Option.map_none, Option.toList_none, List.append_nil, List.nil_append] at h1 h2
  exact ⟨h1.symm, h2⟩

/-! ## Snapshots: a source's body is kept while it is the call's -/

/-- At a cut with the cut invariant, every node of a run in the deletion
list is on `D` and present (`DelShape.perm`, `GlobalCount.deleting_live`). -/
theorem PhaseCut.node_present {E W : List Nat} {φ : PhaseRD} {s : RunState} {i x : Nat}
    {r : DelRun} (hc : PhaseCut A Q P tid hf E W φ s) (hr : s.g.dels[i]? = some r)
    (hx : x ∈ r.nodes) : x ∈ s.g.D ∧ ∃ o, s.g.V.heap x = some o := by
  have hD : x ∈ s.g.D :=
    hc.1.deletions.perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨r, List.mem_of_getElem? hr, hx⟩)
  exact ⟨hD, hc.1.inv.1.deleting_live hD⟩

/-- Another thread's edge keeps the heap entry of a node of a run at a cut
with the cut invariant (`OtherStepT.keep_D`). -/
theorem OtherStepT.node_keep {cw : Nat → Prop} {c p : Nat → Nat} {E W : List Nat} {φ : PhaseRD}
    {s s₁ : RunState} {i x : Nat} {r : DelRun} {o' : Obj}
    (h : OtherStepT A Ψ Q P tid cw hf c p s s₁) (hc : PhaseCut A Q P tid hf E W φ s)
    (hr : s.g.dels[i]? = some r) (hx : x ∈ r.nodes) (ho' : s₁.g.V.heap x = some o') :
    s.g.V.heap x = some o' :=
  (h.keep_D hc.1 hc.2.1.1 (hc.node_present hr hx).1 ho').1

/-- The call's loop step keeps the body of every object present before and
after it: counts move in place, and `free` only removes. -/
theorem OwnDelLoop.body_keep {i : Nat} {act : DelAct} {s s₁ : RunState} {x : Nat} {o o' : Obj}
    (h : OwnDelLoop A tid i act s s₁) (ho : s.g.V.heap x = some o)
    (ho' : s₁.g.V.heap x = some o') : o'.2 = o.2 := by
  obtain ⟨-, -, -, hV, -⟩ := h.effect
  rw [hV] at ho'
  have setRc_body : ∀ (w : Nat) (rc : Int), (s.g.V.heap.setRc w rc) x = some o' → o'.2 = o.2 := by
    intro w rc e
    simp only [LeanHeap.setRc] at e
    split at e
    · rename_i hxw; subst hxw; rw [ho] at e; simp only [Option.map_some, Option.some.injEq] at e
      rw [← e]
    · rw [ho] at e; cases e; rfl
  cases act with
  | plainLive _ _ _ _ w => exact setRc_body w _ ho'
  | commit _ _ _ _ w => exact setRc_body w _ ho'
  | free _ _ a =>
    simp only [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase] at ho'
    split at ho'
    · cases ho'
    · rw [ho] at ho'; cases ho'; rfl
  | _ => simp only [DelAct.viewAfter] at ho'; rw [ho] at ho'; cases ho'; rfl

/-- **A node of the call's run keeps its body while it stays one** (not
trusted; the snapshot): along a walk from a run `r` whose node `x`
has the body `o.2`, given the cut invariant at every cut, at every cut `k`
before the exit up to which `x` has been a node of the call's run
throughout, `x` is present with the same body. So a source's references
are those of its snapshot at its claim through its free's pre-cut, and a
queued source's at its `pop`. -/
theorem DelWalk.body_stable {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {r : DelRun}
    (hr : s.g.dels[i]? = some r)
    (hc : ∀ k ≤ tr.length, ∃ E W φ, PhaseCut A Q P tid hf E W φ (cutAt s tr k))
    {x : Nat} {o : Obj} (ho : s.g.V.heap x = some o) :
    ∀ k, (∀ j ≤ k, x ∈ (runOf r (sp.take j)).nodes) → (∀ e ∈ sp.take k, e.isFinish = false) →
      ∃ o', (cutAt s tr k).g.V.heap x = some o' ∧ o'.2 = o.2 := by
  induction h generalizing r o with
  | stop => intro k _ _; exact ⟨o, by simpa [cutAt, RunStep.last] using ho, rfl⟩
  | finish =>
    intro k _ hk
    cases k with
    | zero => exact ⟨o, by simpa [cutAt, RunStep.last] using ho, rfl⟩
    | succ k => simp [DelEdge.isFinish] at hk
  | @loop _ i act c p s s₁ tr sp hl _ ih =>
    intro k hn hk
    cases k with
    | zero => exact ⟨o, by simpa [cutAt, RunStep.last] using ho, rfl⟩
    | succ k =>
      obtain ⟨r', hr', hdl, -⟩ := hl.effect
      rw [hr] at hr'; cases hr'
      have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
      have hr₁ : s₁.g.dels[i]? = some (act.runAfter r) := by
        rw [hdl, List.getElem?_set_self hlt]
      have hx₁ : x ∈ (act.runAfter r).nodes := by
        simpa [runOf, DelEdge.runStep] using hn 1 (by omega)
      obtain ⟨E, W, φ, hc₁⟩ := hc 1 (by simp)
      obtain ⟨-, o₁, ho₁⟩ := hc₁.node_present (by simpa [cutAt, RunStep.last] using hr₁) hx₁
      have ho₁' : s₁.g.V.heap x = some o₁ := by simpa [cutAt, RunStep.last] using ho₁
      have hb := hl.body_keep ho ho₁'
      obtain ⟨o', ho', hb'⟩ := ih hr₁ (fun k hk => hc (k + 1) (by simp; omega)) ho₁' k
        (fun j hj => by simpa [runOf, DelEdge.runStep] using hn (j + 1) (by omega))
        (fun e he => hk e (List.mem_cons_of_mem _ he))
      exact ⟨o', by simpa [cutAt, RunStep.last] using ho', hb'.trans hb⟩
  | @env _ i i₁ e c p s s₁ tr sp hst _ happ hcur _ ih =>
    intro k hn hk
    cases k with
    | zero => exact ⟨o, by simpa [cutAt, RunStep.last] using ho, rfl⟩
    | succ k =>
      have hr₁ := DelsEdit.cursor_run hr happ hcur
      have hx₀ : x ∈ r.nodes := by simpa [runOf] using hn 0 (by omega)
      have hx₁ : x ∈ r.nodes := by simpa [runOf, DelEdge.runStep] using hn 1 (by omega)
      obtain ⟨E, W, φ, hc₀⟩ := hc 0 (by simp)
      obtain ⟨E₁, W₁, φ₁, hc₁⟩ := hc 1 (by simp)
      obtain ⟨-, o₁, ho₁⟩ := hc₁.node_present (by simpa [cutAt, RunStep.last] using hr₁) hx₁
      have ho₁' : s₁.g.V.heap x = some o₁ := by simpa [cutAt, RunStep.last] using ho₁
      obtain ⟨cw, hst⟩ := hst
      have e₁ := hst.node_keep (by simpa [cutAt, RunStep.last] using hc₀) hr hx₀ ho₁'
      rw [ho] at e₁; cases e₁
      obtain ⟨o', ho', hb'⟩ := ih hr₁ (fun k hk => hc (k + 1) (by simp; omega)) ho₁' k
        (fun j hj => by simpa [runOf, DelEdge.runStep] using hn (j + 1) (by omega))
        (fun e he => hk e (List.mem_cons_of_mem _ he))
      exact ⟨o', by simpa [cutAt, RunStep.last] using ho', hb'⟩

/-! ## Pinned targets: an undischarged slot's child is present -/

/-- **An unscanned slot of the active source holds a present child off `D`**
(not trusted; the pin): at a cut with the cut invariant, the run's
active source `a` at slot `k`, its slot `j ≥ k` holding `x`: `x` is present
and not being deleted. `DelShape.active` counts exactly the scanned prefix's
stale rows from `a`, so the slot's edge is still owning, and
`GlobalCount.owning_live` keeps its target. A scanned slot gets no such
fact: its row is stale. -/
theorem PhaseCut.active_slot_pinned {E W : List Nat} {φ : PhaseRD} {s : RunState} {i a k j x : Nat}
    {r : DelRun} {o : Obj} (hc : PhaseCut A Q P tid hf E W φ s) (hr : s.g.dels[i]? = some r)
    (ha : r.active = some (a, k)) (ho : s.g.V.heap a = some o) (hj : k ≤ j)
    (hx : (delRefs o.2)[j]? = some x) : (s.g.V.heap x).isSome ∧ x ∉ s.g.D := by
  obtain ⟨o₁, ho₁, -, hst⟩ := hc.1.deletions.active r (List.mem_of_getElem? hr) a k ha
  rw [ho] at ho₁; cases ho₁
  have hmem : x ∈ (delRefs o.2).drop k := by
    rw [List.mem_iff_getElem?]
    exact ⟨j - k, by rw [List.getElem?_drop, Nat.add_sub_cancel' hj, hx]⟩
  have hlt : ((delRefs o.2).take k).count x < (delRefs o.2).count x := by
    conv => rhs; rw [← List.take_append_drop k (delRefs o.2)]
    rw [List.count_append]
    have := List.count_pos_iff.mpr hmem
    omega
  rw [delRefs_count] at hlt
  exact hc.1.inv.1.owning_live ho (by rw [hst x]; exact hlt)

/-- **Every slot of a queued source holds a present child off `D`** (not
trusted; the pin): a queued source has no stale row
(`DelShape.queued`), so each of its references is owning. -/
theorem PhaseCut.queued_slot_pinned {E W : List Nat} {φ : PhaseRD} {s : RunState} {i t x : Nat}
    {r : DelRun} {o : Obj} (hc : PhaseCut A Q P tid hf E W φ s) (hr : s.g.dels[i]? = some r)
    (ht : t ∈ r.todo) (ho : s.g.V.heap t = some o) (hx : x ∈ delRefs o.2) :
    (s.g.V.heap x).isSome ∧ x ∉ s.g.D := by
  have h0 := hc.1.deletions.queued r (List.mem_of_getElem? hr) t ht x
  have hpos := List.count_pos_iff.mpr hx
  rw [delRefs_count] at hpos
  exact hc.1.inv.1.owning_live ho (by rw [h0]; exact hpos)

/-- **An undischarged slot's target keeps its lifetime** (not trusted):
along a walk with the cut invariant at every cut, if from cut
`m₀` to cut `m₁` (before the exit) slot `j` of source `t` holds `x` and is
undischarged at every cut (`t` active at a slot `≤ j`, or queued), then `x`
is present and off `D` at every such cut, and its lifetime at `m₁` is its
lifetime at `m₀`: the child the slot's discharge acts on is the object the
snapshot named, across every other thread's edge between. -/
theorem DelWalk.slot_lifetime {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {r : DelRun}
    (hr : s.g.dels[i]? = some r)
    (hc : ∀ k ≤ tr.length, ∃ E W φ, PhaseCut A Q P tid hf E W φ (cutAt s tr k))
    {t j x m₀ m₁ : Nat} (hm : m₀ ≤ m₁) (hm₁ : m₁ ≤ tr.length)
    (hfin : ∀ e ∈ sp.take m₁, e.isFinish = false)
    (hslot : ∀ m, m₀ ≤ m → m ≤ m₁ → ∃ o, (cutAt s tr m).g.V.heap t = some o ∧
      (delRefs o.2)[j]? = some x ∧
      ((∃ k, (runOf r (sp.take m)).active = some (t, k) ∧ k ≤ j) ∨
        t ∈ (runOf r (sp.take m)).todo)) :
    liveAt s tr x m₁ = liveAt s tr x m₀ ∧
      ∀ m, m₀ ≤ m → m ≤ m₁ → x ∉ (cutAt s tr m).g.D := by
  have pin : ∀ m, m₀ ≤ m → m ≤ m₁ →
      ((cutAt s tr m).g.V.heap x).isSome ∧ x ∉ (cutAt s tr m).g.D := by
    intro m h₀ h₁
    obtain ⟨o, ho, hx, hst⟩ := hslot m h₀ h₁
    obtain ⟨E, W, φ, hcm⟩ := hc m (by omega)
    have hrm := h.run_at hr m (fun e he => hfin e (by
      have e' : sp.take m = (sp.take m₁).take m := by rw [List.take_take, Nat.min_eq_left h₁]
      rw [e'] at he; exact List.mem_of_mem_take he))
    rcases hst with ⟨k, hact, hk⟩ | ht
    · exact hcm.active_slot_pinned hrm hact ho hk hx
    · exact hcm.queued_slot_pinned hrm ht ho (List.mem_of_getElem? hx)
  exact ⟨liveAt_stable hm fun m h₀ h₁ => (pin m h₀ h₁).1, fun m h₀ h₁ => (pin m h₀ h₁).2⟩

/-! ## No lifetime is freed twice -/

/-- A lifetime is born no later than the cut it is read at. -/
theorem liveAt_le {s : RunState} {tr : List RunStep} {x : Nat} :
    ∀ {k b : Nat}, liveAt s tr x k = some b → b ≤ k
  | 0, b, h => by
    simp only [liveAt] at h; split at h <;> simp_all
  | k + 1, b, h => by
    simp only [liveAt] at h
    split at h
    · cases h
    · cases h; exact Nat.le_refl _
    · exact Nat.le_succ_of_le (liveAt_le h)

/-- After the object at `x` is gone at cut `m + 1`, every lifetime at `x`
read later is born after `m`. -/
theorem liveAt_after_death {s : RunState} {tr : List RunStep} {x m : Nat}
    (hd : (cutAt s tr (m + 1)).g.V.heap x = none) :
    ∀ {k b : Nat}, m < k → liveAt s tr x k = some b → m < b
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, b, hk, h => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · simp only [liveAt] at h
      split at h
      · cases h
      · cases h; omega
      · exact liveAt_after_death hd hlt h
    · simp only [liveAt, hd] at h; cases h

/-- **Two charges at `x` across a death are to different lifetimes**: if
the object at `x` is gone at cut `m + 1`, a lifetime read at or before `m`
and one read after `m` differ. -/
theorem liveAt_ne_of_death {s : RunState} {tr : List RunStep} {x m k k' b b' : Nat}
    (hd : (cutAt s tr (m + 1)).g.V.heap x = none) (hk : k ≤ m) (hk' : m < k')
    (h : liveAt s tr x k = some b) (h' : liveAt s tr x k' = some b') : b ≠ b' := by
  have := liveAt_le h
  have := liveAt_after_death hd hk' h'
  omega

/-- The call's free leaves the freed address empty. -/
theorem OwnDelLoop.free_gone {i i' t a : Nat} {s s₁ : RunState}
    (h : OwnDelLoop A tid i (.free i' t a) s s₁) : s₁.g.V.heap a = none := by
  obtain ⟨-, -, -, hV, -⟩ := h.effect
  rw [hV]; simp [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase]

/-- **A free edge of the spine leaves its address empty at the next cut.** -/
theorem DelWalk.free_gone {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) :
    ∀ {m j i' t a : Nat}, sp[m]? = some (.loop j (.free i' t a)) →
      (cutAt s tr (m + 1)).g.V.heap a = none := by
  induction h with
  | stop => intro m _ _ _ _ hm; simp at hm
  | finish => intro m _ _ _ _ hm; cases m <;> simp at hm
  | loop hl _ ih =>
    intro m _ _ _ _ hm
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, DelEdge.loop.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simpa [cutAt, RunStep.last] using hl.free_gone
    | succ m => simpa [cutAt, RunStep.last] using ih (by simpa using hm)
  | env _ _ _ _ _ ih =>
    intro m _ _ _ _ hm
    cases m with
    | zero => simp at hm
    | succ m => simpa [cutAt, RunStep.last] using ih (by simpa using hm)

/-- **No lifetime is freed twice** (not trusted): a free edge of a walk's
spine at edge `m` and any later charge at the same address, at a cut
`m' > m` (another free there among them), are to different lifetimes. An address may be freed twice in one window,
reallocated and claimed between; its lifetimes cannot. -/
theorem DelWalk.free_lifetimes_ne {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {m m' j i₁ t a b b' : Nat}
    (hmm : m < m') (hm : sp[m]? = some (.loop j (.free i₁ t a)))
    (hb : liveAt s tr a m = some b) (hb' : liveAt s tr a m' = some b') : b ≠ b' :=
  liveAt_ne_of_death (h.free_gone hm) (Nat.le_refl _) hmm hb hb'

/-! ## Counts: the call's own count moves, exactly -/

/-- The charge a loop label makes to the model's count at a surviving `x`: `+ 1` at a
`commit` of `x` (the landing after a passed test, at the count it lands
on), `- 1` at a `plainLive` of `x`; nothing at `skip`, `check`, `finalMT`,
`finalST`, `pop` and `free`. This is the abstract heap count's change, not
a statement about the bytes: at `finalMT` the runtime's add writes `0` to
`m_rc` before the worklist's link overwrites the header, while the model's
count is kept. It is a charge for objects present on both sides of the
step: it is `0` when `x` itself is freed, though its count then leaves the
heap (`rcAt` reads `0` at an absent address). The count equations using it
(`DelWalk.rc_interval`, `AccountAt.counts`) require presence at every cut
of the interval, so these charges are not to be summed across a lifetime
boundary; the ledger's charges (`edgeLDelta`) carry no such premise. -/
def DelAct.rcDelta : DelAct → Nat → Int
  | .commit _ _ _ _ w, x => if x = w then 1 else 0
  | .plainLive _ _ _ _ w, x => if x = w then -1 else 0
  | _, _ => 0

/-- **A loop step moves a surviving object's count by its label's delta.** -/
theorem OwnDelLoop.rc_step {i : Nat} {act : DelAct} {s s₁ : RunState} {x : Nat} {o o' : Obj}
    (h : OwnDelLoop A tid i act s s₁) (ho : s.g.V.heap x = some o)
    (ho' : s₁.g.V.heap x = some o') : o'.1.rc = o.1.rc + act.rcDelta x := by
  obtain ⟨-, -, -, hV, -⟩ := h.effect
  rw [hV] at ho'
  cases act with
  | commit _ _ _ _ w | plainLive _ _ _ _ w =>
    simp only [DelAct.viewAfter, LeanHeap.setRc, LeanHeap.rcOf, DelAct.rcDelta] at ho' ⊢
    by_cases hxw : x = w
    · subst hxw
      simp only [ite_true, ho, Option.map_some, Option.getD_some, Option.some.injEq] at ho'
      rw [← ho']; simp only [ite_true] <;> omega
    · simp only [hxw, ite_false] at ho' ⊢; rw [ho] at ho'; cases ho'; simp
  | free _ _ a =>
    simp only [DelAct.viewAfter, AllocView.freeObj, LeanHeap.erase] at ho'
    split at ho'
    · cases ho'
    · rw [ho] at ho'; cases ho'; simp [DelAct.rcDelta]
  | _ => simp only [DelAct.viewAfter] at ho'; rw [ho] at ho'; cases ho'; simp [DelAct.rcDelta]

/-- The count of the object at `x` at cut `k` (`0` when absent). -/
def rcAt (s : RunState) (tr : List RunStep) (x k : Nat) : Int := (cutAt s tr k).g.V.heap.rcOf x

/-- The count change charged to the spine's edge `k` at `x`: a loop label's
own delta, or another thread's actual change. -/
def edgeDelta (s : RunState) (tr : List RunStep) (sp : List DelEdge) (x k : Nat) : Int :=
  match sp[k]? with
  | some (.loop _ act) => act.rcDelta x
  | _ => rcAt s tr x (k + 1) - rcAt s tr x k

/-- The spine's loop edge `k` is the call's loop step between cuts `k` and
`k + 1`. -/
theorem DelWalk.loop_at {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) :
    ∀ {k j : Nat} {act : DelAct}, sp[k]? = some (.loop j act) →
      OwnDelLoop A tid j act (cutAt s tr k) (cutAt s tr (k + 1)) := by
  induction h with
  | stop => intro k _ _ hk; simp at hk
  | finish => intro k _ _ hk; cases k <;> simp at hk
  | loop hl _ ih =>
    intro k _ _ hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, DelEdge.loop.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simpa [cutAt, RunStep.last] using hl
    | succ k => simpa [cutAt, RunStep.last] using ih (by simpa using hk)
  | env _ _ _ _ _ ih =>
    intro k _ _ hk
    cases k with
    | zero => simp at hk
    | succ k => simpa [cutAt, RunStep.last] using ih (by simpa using hk)

/-- **The count over an interval is the own deltas and the other threads'
changes** (not trusted): along a walk, over cuts `m₀ … m₀ + n` at
which `x` is present throughout, the count of `x` changes by the sum of
the edges' charges: each own loop step its label's delta (`+ 1` per
`commit` of `x`, `- 1` per `plainLive`, else `0`), each other edge its
actual change. In `m_rc` terms (a shared count is negative, its magnitude
the references), each commit's `+ 1` is one reference fewer. -/
theorem DelWalk.rc_interval {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {x m₀ : Nat} :
    ∀ n, (∀ k, m₀ ≤ k → k ≤ m₀ + n → ((cutAt s tr k).g.V.heap x).isSome) →
      rcAt s tr x (m₀ + n) - rcAt s tr x m₀ =
        ((List.range' m₀ n).map (edgeDelta s tr sp x)).sum
  | 0, _ => by simp
  | n + 1, hp => by
    have ih := h.rc_interval n (fun k h₀ h₁ => hp k h₀ (by omega))
    rw [List.range'_concat, List.map_append, List.sum_append, ← ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    have hstep : edgeDelta s tr sp x (m₀ + n) = rcAt s tr x (m₀ + n + 1) - rcAt s tr x (m₀ + n) := by
      unfold edgeDelta
      split
      · rename_i j act hk
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hp (m₀ + n) (by omega) (by omega))
        obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hp (m₀ + n + 1) (by omega) (by omega))
        have := (h.loop_at hk).rc_step ho ho'
        simp only [rcAt, LeanHeap.rcOf, ho, ho', Option.map_some, Option.getD_some]
        omega
      · rfl
    rw [Nat.one_mul, hstep, ← Nat.add_assoc]
    omega

/-! ## The ledger: the call's own edits, at the edges that make them -/

/-- The ledger rows a loop label appends, at the heap before it: one
`stale` row from the source to the child at each discharge, preceded at a
raw-counted `skip` by its `skippedDrop`. -/
def DelAct.ledgerAdds : DelAct → LeanHeap → List InFlight
  | .plainLive _ _ a _ w, _ | .commit _ _ a _ w, _ | .finalST _ _ a _ w, _
  | .finalMT _ _ a _ w, _ => [.stale a w]
  | .skip _ _ a _ w _, H =>
    (if ((H w).bind fun ow => rawCount ow.1.rc).isSome then [.skippedDrop w] else []) ++
      [.stale a w]
  | _, _ => []

/-- A free removes exactly the rows sourced at the freed object. -/
theorem DelAct.lAfter_count_free (i t a : Nat) (H : LeanHeap) (L : List InFlight) (y : InFlight) :
    ((DelAct.free i t a).lAfter H L).count y = if y.src = some a then 0 else L.count y := by
  simp only [DelAct.lAfter]
  by_cases h : y.src = some a
  · simp only [h, ite_true]
    exact List.count_eq_zero.mpr fun hm => by simp [List.mem_filter, h] at hm
  · simp only [h, ite_false]
    exact List.count_filter (by simpa using h)

/-- Every other loop label appends exactly its rows. -/
theorem DelAct.lAfter_count {act : DelAct} (hn : ∀ i t a, act ≠ .free i t a) (H : LeanHeap)
    (L : List InFlight) (y : InFlight) :
    (act.lAfter H L).count y = L.count y + (act.ledgerAdds H).count y := by
  cases act with
  | free i t a => exact absurd rfl (hn i t a)
  | skip => simp only [DelAct.lAfter, DelAct.ledgerAdds, List.count_append, Nat.add_assoc]
  | _ => simp [DelAct.lAfter, DelAct.ledgerAdds, List.count_append]

/-- **A free removes one stale row per scanned slot** (not trusted):
at a cut with the cut invariant, the call's free of `a` finds `a` present,
every slot scanned, and as many `stale a x` rows as `a` has references to
`x` (`DelShape.active` at the full length): the rows its scan appended,
not rows merely targeting `a`. -/
theorem OwnDelLoop.free_stale {E W : List Nat} {φ : PhaseRD} {i i' t a : Nat} {s s₁ : RunState}
    (hc : PhaseCut A Q P tid hf E W φ s) (hl : OwnDelLoop A tid i (.free i' t a) s s₁) :
    ∃ o, s.g.V.heap a = some o ∧ ∀ x, s.g.L.count (.stale a x) = (delRefs o.2).count x := by
  cases hl with
  | step _ _ _ d _ =>
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at d
    cases d with
    | free hr ha _ ho hk =>
      obtain ⟨o₁, ho₁, -, hst⟩ := hc.1.deletions.active _ (List.mem_of_getElem? hr) _ _ ha
      rw [ho] at ho₁; cases ho₁
      exact ⟨_, ho, fun x => by rw [hst x, hk, List.take_length]⟩

/-- The call's free finds its source present and the run active at it, at
its full slot count. -/
theorem OwnDelLoop.free_full {i i' t a : Nat} {s s₁ : RunState} {r : DelRun}
    (hl : OwnDelLoop A tid i (.free i' t a) s s₁) (hr : s.g.dels[i]? = some r) :
    ∃ o, s.g.V.heap a = some o ∧ r.active = some (a, (delRefs o.2).length) := by
  cases hl with
  | step at_ _ _ d _ =>
    simp only [DelAct.idx] at at_; subst at_
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at d
    cases d with
    | free hr' ha _ ho hk =>
      rw [hr] at hr'; cases hr'
      exact ⟨_, ho, by rw [ha, hk]⟩

/-- **A free edge frees a fully scanned source** (not trusted): at
a free edge `m` of a walk, the freed source is present at cut `m` and the
spine's run there is active at it, at its full slot count. -/
theorem DelWalk.free_full {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {r : DelRun}
    (hr : s.g.dels[i]? = some r) :
    ∀ {m j i' t a : Nat}, sp[m]? = some (.loop j (.free i' t a)) →
      ∃ o, (cutAt s tr m).g.V.heap a = some o ∧
        (runOf r (sp.take m)).active = some (a, (delRefs o.2).length) := by
  induction h generalizing r with
  | stop => intro m _ _ _ _ hm; simp at hm
  | finish => intro m _ _ _ _ hm; cases m <;> simp at hm
  | @loop _ i act _ _ s s₁ _ _ hl _ ih =>
    intro m _ _ _ _ hm
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, DelEdge.loop.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simpa [cutAt, runOf, RunStep.last] using hl.free_full hr
    | succ m =>
      obtain ⟨r', hr', hdl, -⟩ := hl.effect
      rw [hr] at hr'; cases hr'
      have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
      have := ih (r := act.runAfter r) (by rw [hdl, List.getElem?_set_self hlt]) (by simpa using hm)
      simpa [cutAt, runOf, DelEdge.runStep, RunStep.last] using this
  | env _ _ happ hc _ ih =>
    intro m _ _ _ _ hm
    cases m with
    | zero => simp at hm
    | succ m =>
      have := ih (DelsEdit.cursor_run hr happ hc) (by simpa using hm)
      simpa [cutAt, runOf, DelEdge.runStep, RunStep.last] using this

/-- **After the exit the run is drained** (not trusted): once a
walk's spine prefix contains the exit, its fold from the first run is the
drained run, no source active, the worklist empty, no record open: the run
the exit erased. -/
theorem DelWalk.finish_run {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {r : DelRun}
    (hr : s.g.dels[i]? = some r) :
    ∀ k, (∃ e ∈ sp.take k, e.isFinish = true) → runOf r (sp.take k) = ⟨none, [], none⟩ := by
  induction h generalizing r with
  | stop => intro k ⟨e, he, _⟩; simp at he
  | finish hfin =>
    intro k ⟨e, he, _⟩
    cases k with
    | zero => simp at he
    | succ k =>
      cases hfin with
      | finish d _ =>
        generalize (fun _ : Nat => (0 : Nat)) = c₀ at d
        cases d with
        | finish hr' => rw [hr] at hr'; cases hr'; simp [runOf, DelEdge.runStep]
  | @loop _ i act _ _ s s₁ _ _ hl _ ih =>
    intro k ⟨e, he, hfe⟩
    cases k with
    | zero => simp at he
    | succ k =>
      obtain ⟨r', hr', hdl, -⟩ := hl.effect
      rw [hr] at hr'; cases hr'
      have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
      simp only [List.take_succ_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp [DelEdge.isFinish] at hfe
      · have := ih (r := act.runAfter r) (by rw [hdl, List.getElem?_set_self hlt]) k ⟨e, he, hfe⟩
        simpa [runOf, DelEdge.runStep] using this
  | env _ _ happ hc _ ih =>
    intro k ⟨e, he, hfe⟩
    cases k with
    | zero => simp at he
    | succ k =>
      simp only [List.take_succ_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp [DelEdge.isFinish] at hfe
      · have := ih (DelsEdit.cursor_run hr happ hc) k ⟨e, he, hfe⟩
        simpa [runOf, DelEdge.runStep] using this

/-- The ledger count of `y` at cut `k`. -/
def lcAt (s : RunState) (tr : List RunStep) (y : InFlight) (k : Nat) : Nat :=
  (cutAt s tr k).g.L.count y

/-- The ledger change a loop label makes at `y`, from the heap and ledger
before it: a free's removal of `y`'s rows when `y` is sourced at the freed
object, else the label's appended rows. -/
def DelAct.lDelta : DelAct → LeanHeap → List InFlight → InFlight → Int
  | .free _ _ a, _, L, y => if y.src = some a then -(L.count y : Int) else 0
  | act, H, _, y => ((act.ledgerAdds H).count y : Int)

theorem DelAct.lAfter_count_eq (act : DelAct) (H : LeanHeap) (L : List InFlight) (y : InFlight) :
    ((act.lAfter H L).count y : Int) = L.count y + act.lDelta H L y := by
  cases act with
  | free i t a =>
    rw [DelAct.lAfter_count_free]; simp only [DelAct.lDelta]; split <;> omega
  | _ =>
    rw [DelAct.lAfter_count (fun _ _ _ e => by cases e)]; simp only [DelAct.lDelta]; omega

/-- The ledger change charged to the spine's edge `k` at `y`: a loop label's
own change (`DelAct.lDelta`) at the cut before it, or another thread's
actual change. -/
def edgeLDelta (s : RunState) (tr : List RunStep) (sp : List DelEdge) (y : InFlight) (k : Nat) : Int :=
  match sp[k]? with
  | some (.loop _ act) => act.lDelta (cutAt s tr k).g.V.heap (cutAt s tr k).g.L y
  | _ => (lcAt s tr y (k + 1) : Int) - lcAt s tr y k

/-- **The ledger over an interval is the own edits and the other threads'
changes** (not trusted): along a walk, the count of any ledger row
`y` changes over cuts `m₀ … m₀ + n` by the edges' charges: each own
discharge its appended rows, each own free the removal of `y` when sourced
at the freed object, each other edge its actual change. No removed row's
target is read by lifetime. -/
theorem DelWalk.ledger_interval {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) (y : InFlight) (m₀ : Nat) :
    ∀ n, (lcAt s tr y (m₀ + n) : Int) - lcAt s tr y m₀ =
      ((List.range' m₀ n).map (edgeLDelta s tr sp y)).sum
  | 0 => by simp
  | n + 1 => by
    have ih := h.ledger_interval y m₀ n
    rw [List.range'_concat, List.map_append, List.sum_append, ← ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    have hstep : edgeLDelta s tr sp y (m₀ + n) =
        (lcAt s tr y (m₀ + n + 1) : Int) - lcAt s tr y (m₀ + n) := by
      unfold edgeLDelta
      split
      · rename_i j act hk
        obtain ⟨-, -, -, -, -, hL, -⟩ := (h.loop_at hk).effect
        simp only [lcAt, hL, DelAct.lAfter_count_eq]
        omega
      · rfl
    rw [Nat.one_mul, hstep, ← Nat.add_assoc]
    omega

/-! ## The erased spine: every account function ignores the indices -/

theorem DelEdge.runStep_erase (e : DelEdge) (r : DelRun) : e.erase.runStep r = e.runStep r := by
  cases e <;> simp [DelEdge.erase, DelEdge.runStep, runAfter_eraseIdx]

theorem runOf_erase (r : DelRun) (sp : List DelEdge) : runOf r (sp.map DelEdge.erase) = runOf r sp := by
  induction sp generalizing r with
  | nil => rfl
  | cons e sp ih => simp only [List.map_cons, runOf, List.foldl_cons, DelEdge.runStep_erase] at ih ⊢; exact ih _

theorem DelEdge.isFinish_erase (e : DelEdge) : e.erase.isFinish = e.isFinish := by
  cases e <;> rfl

theorem spineActs_erase (sp : List DelEdge) :
    spineActs (sp.map DelEdge.erase) = (spineActs sp).map DelAct.eraseIdx := by
  induction sp with
  | nil => rfl
  | cons e sp ih =>
    simp only [spineActs] at ih ⊢
    cases e <;> simp only [List.map_cons, List.filterMap_cons, DelEdge.erase, DelEdge.label?] <;>
      first | exact ih | rw [ih]

theorem DelAct.guard_eraseIdx (act : DelAct) (r : DelRun) : act.eraseIdx.Guard r ↔ act.Guard r := by
  cases act <;> exact Iff.rfl

theorem Guarded.eraseIdx {r : DelRun} {l : List DelAct} (h : Guarded r l) :
    Guarded r (l.map DelAct.eraseIdx) := by
  induction h with
  | nil => exact .nil
  | cons hg _ ih => exact .cons ((DelAct.guard_eraseIdx _ _).mpr hg) (by rw [runAfter_eraseIdx]; exact ih)

theorem filterMap_activates_eraseIdx (l : List DelAct) :
    (l.map DelAct.eraseIdx).filterMap DelAct.activates? = l.filterMap DelAct.activates? := by
  induction l with
  | nil => rfl
  | cons act l ih =>
    cases act <;> simp only [List.map_cons, List.filterMap_cons, DelAct.eraseIdx, DelAct.activates?] <;>
      first | exact ih | rw [ih]

theorem filterMap_freeOf_eraseIdx (l : List DelAct) :
    (l.map DelAct.eraseIdx).filterMap DelAct.freeOf? = l.filterMap DelAct.freeOf? := by
  induction l with
  | nil => rfl
  | cons act l ih =>
    cases act <;> simp only [List.map_cons, List.filterMap_cons, DelAct.eraseIdx, DelAct.freeOf?] <;>
      first | exact ih | rw [ih]

theorem filterMap_claims_eraseIdx (l : List DelAct) :
    (l.map DelAct.eraseIdx).filterMap DelAct.claims? = l.filterMap DelAct.claims? := by
  induction l with
  | nil => rfl
  | cons act l ih =>
    cases act <;> simp only [List.map_cons, List.filterMap_cons, DelAct.eraseIdx, DelAct.claims?] <;>
      first | exact ih | rw [ih]

theorem DelAct.rcDelta_eraseIdx (act : DelAct) (x : Nat) : act.eraseIdx.rcDelta x = act.rcDelta x := by
  cases act <;> rfl

theorem DelAct.lDelta_eraseIdx (act : DelAct) (H : LeanHeap) (L : List InFlight) (y : InFlight) :
    act.eraseIdx.lDelta H L y = act.lDelta H L y := by
  cases act <;> rfl

theorem edgeDelta_erase (s : RunState) (tr : List RunStep) (sp : List DelEdge) (x k : Nat) :
    edgeDelta s tr (sp.map DelEdge.erase) x k = edgeDelta s tr sp x k := by
  unfold edgeDelta
  rw [List.getElem?_map]
  cases sp[k]? with
  | none => rfl
  | some e => cases e <;> simp [DelEdge.erase, DelAct.rcDelta_eraseIdx]

theorem edgeLDelta_erase (s : RunState) (tr : List RunStep) (sp : List DelEdge) (y : InFlight) (k : Nat) :
    edgeLDelta s tr (sp.map DelEdge.erase) y k = edgeLDelta s tr sp y k := by
  unfold edgeLDelta
  rw [List.getElem?_map]
  cases sp[k]? with
  | none => rfl
  | some e => cases e <;> simp [DelEdge.erase, DelAct.lDelta_eraseIdx]

theorem edgeDelta_erase_fun (s : RunState) (tr : List RunStep) (sp : List DelEdge) (x : Nat) :
    edgeDelta s tr (sp.map DelEdge.erase) x = edgeDelta s tr sp x :=
  funext (edgeDelta_erase s tr sp x)

theorem edgeLDelta_erase_fun (s : RunState) (tr : List RunStep) (sp : List DelEdge) (y : InFlight) :
    edgeLDelta s tr (sp.map DelEdge.erase) y = edgeLDelta s tr sp y :=
  funext (edgeLDelta_erase s tr sp y)

/-! ## A walk restarts at any cut before its exit -/

theorem cutAt_drop (s : RunState) (tr : List RunStep) (m j : Nat) :
    cutAt (cutAt s tr m) (tr.drop m) j = cutAt s tr (m + j) := by
  induction tr generalizing s m with
  | nil => simp [cutAt, RunStep.last]
  | cons st tr ih =>
    cases m with
    | zero => simp [cutAt, RunStep.last]
    | succ m =>
      have := ih st.post m
      simp only [cutAt, List.drop_succ_cons, List.take_succ_cons, RunStep.last] at this ⊢
      rw [this, Nat.succ_add]; rfl

theorem runOf_take_add (r : DelRun) (sp : List DelEdge) (m j : Nat) :
    runOf (runOf r (sp.take m)) ((sp.drop m).take j) = runOf r (sp.take (m + j)) := by
  simp only [runOf, ← List.foldl_append]
  rw [← List.take_add]

/-- **The suffix of a walk from a cut before its exit is a walk** from that
cut, at the spine's cursor there. -/
theorem DelWalk.drop {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep} {sp : List DelEdge}
    (h : DelWalk A Ψ Q P tid hf d i s tr sp) :
    ∀ m, (∀ e ∈ sp.take m, e.isFinish = false) →
      DelWalk A Ψ Q P tid hf d (cursorOf i (sp.take m)) (cutAt s tr m) (tr.drop m) (sp.drop m) := by
  induction h with
  | stop => intro m _; simpa [cutAt, RunStep.last, cursorOf] using DelWalk.stop
  | finish hfin =>
    intro m hm
    cases m with
    | zero => simpa [cutAt, RunStep.last, cursorOf] using DelWalk.finish hfin
    | succ m => simp [DelEdge.isFinish] at hm
  | loop hl hw ih =>
    intro m hm
    cases m with
    | zero => simpa [cutAt, RunStep.last, cursorOf] using DelWalk.loop hl hw
    | succ m =>
      have := ih m (fun e he => hm e (List.mem_cons_of_mem _ he))
      simpa [cutAt, RunStep.last, cursorOf, DelEdge.cursorStep] using this
  | env hst hrf happ hc hw ih =>
    intro m hm
    cases m with
    | zero => simpa [cutAt, RunStep.last, cursorOf] using DelWalk.env hst hrf happ hc hw
    | succ m =>
      have := ih m (fun e he => hm e (List.mem_cons_of_mem _ he))
      simpa [cutAt, RunStep.last, cursorOf, DelEdge.cursorStep] using this

/-- **A walk to the exit is no proper prefix** (not trusted): a walk that
reaches the exit is not the proper prefix of another walk's trace from a
cursor holding the same run (the exit's step is no loop step at that run,
and each step's label is the pre-state's). -/
theorem DelWalk.done_prefix {d : Bool} {i : Nat}
    {s : RunState} {tr₁ : List RunStep} {sp : List DelEdge}
    (h : DelWalk A Ψ Q P tid hf d i s tr₁ sp) (hd : d = true) :
    ∀ {i' : Nat} {d' : Bool} {tr₂ : List RunStep} {sp' : List DelEdge} {r : DelRun},
      DelWalk A Ψ Q P tid hf d' i' s (tr₁ ++ tr₂) sp' → s.g.dels[i]? = some r →
      s.g.dels[i']? = some r → tr₂ = [] := by
  induction h with
  | stop => cases hd
  | finish hfin =>
    intro i' d' tr₂ sp' r h' hr hr'
    simp only [List.cons_append, List.nil_append] at h'
    cases h' with
    | finish => rfl
    | loop hl' _ => exact (hfin.not_loop hl' (by rw [hr, hr'])).elim
  | @loop _ i act _ _ s s₁ _ _ hl _ ih =>
    intro i' d' tr₂ sp' r h' hr hr'
    simp only [List.cons_append] at h'
    generalize htr : _ ++ tr₂ = t at h'
    cases h' with
    | finish hfin' =>
      exact (hfin'.not_loop hl (by rw [hr, hr'])).elim
    | @loop _ _ act' _ _ _ _ _ _ hl' hw' =>
      subst htr
      have he := hl.label_unique_run hl' (by rw [hr, hr'])
      obtain ⟨r₁, hr₁, hdl, -⟩ := hl.effect
      obtain ⟨r₂, hr₂, hdl', -⟩ := hl'.effect
      rw [hr] at hr₁; cases hr₁
      rw [hr'] at hr₂; cases hr₂
      have hlt : i < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr).1
      have hlt' : i' < s.g.dels.length := (List.getElem?_eq_some_iff.mp hr').1
      exact ih hd hw' (r := act.runAfter r) (by rw [hdl, List.getElem?_set_self hlt])
        (by rw [hdl', List.getElem?_set_self hlt', ← runAfter_eraseIdx act', ← he, runAfter_eraseIdx])
  | env _ _ happ hc _ ih =>
    intro i' d' tr₂ sp' r h' hr hr'
    simp only [List.cons_append] at h'
    generalize htr : _ ++ tr₂ = t at h'
    cases h' with
    | env _ _ happ' hc' hw' =>
      subst htr
      exact ih hd hw' (DelsEdit.cursor_run hr happ hc) (DelsEdit.cursor_run hr' happ' hc')

/-! ## The counts in `m_rc` -/

/-- The child a label reads the count of: each discharge's and each check's. -/
def DelAct.reads? : DelAct → Option Nat
  | .plainLive _ _ _ _ w | .finalST _ _ _ _ w | .skip _ _ _ _ w _ | .check _ _ _ _ w _
  | .commit _ _ _ _ w | .finalMT _ _ _ _ w => some w
  | _ => none

theorem DelAct.reads?_eraseIdx (act : DelAct) : act.eraseIdx.reads? = act.reads? := by
  cases act <;> rfl

/-- **The signed count is the `m_rc` word** (not trusted): where the count
word of `c` is laid, its four bytes are `rcBytes` of the count `rcOf`
reads, the 32-bit two's complement `m_rc` holds. -/
theorem CountWordAt.rcOf_bytes {V : AllocView} {rd : ByteReader} {c : Nat}
    (h : CountWordAt A V rd c) : BytesAt rd c (rcBytes (V.heap.rcOf c)) := by
  obtain ⟨o, ho, -, -, hb, -⟩ := h
  simpa [LeanHeap.rcOf, ho] using hb

/-- A loop step reading a child's count has the child's count word laid. -/
theorem OwnDelLoop.count_word {i : Nat} {act : DelAct} {s s₁ : RunState} {w : Nat}
    (h : OwnDelLoop A tid i act s s₁) (hw : act.reads? = some w) : CountWordAt A s.g.V s.g.rd w := by
  cases h with
  | step _ _ _ d _ =>
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at d
    cases d <;> simp only [DelAct.reads?, reduceCtorEq, Option.some.injEq] at hw
    all_goals (subst hw; assumption)

/-- **The count of every child the call reads is its `m_rc` word** (not
trusted): at a loop edge `m` of a walk whose label reads the count
of `w`, the bytes of `w`'s count word at cut `m` are `rcBytes (rcAt … w m)`. -/
theorem DelWalk.count_bytes {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {m j w : Nat} {act : DelAct}
    (hm : sp[m]? = some (.loop j act)) (hw : act.reads? = some w) :
    BytesAt (cutAt s tr m).g.rd w (rcBytes (rcAt s tr w m)) :=
  ((h.loop_at hm).count_word hw).rcOf_bytes

/-- The child and count a label's test observed: each `skip`'s and `check`'s. -/
def DelAct.observed? : DelAct → Option (Nat × Int)
  | .skip _ _ _ _ w rc | .check _ _ _ _ w rc => some (w, rc)
  | _ => none

theorem DelAct.observed?_eraseIdx (act : DelAct) : act.eraseIdx.observed? = act.observed? := by
  cases act <;> rfl

/-- A test's observed count is the child's count at its pre-state. -/
theorem OwnDelLoop.observed {i : Nat} {act : DelAct} {s s₁ : RunState} {w : Nat} {rc : Int}
    (h : OwnDelLoop A tid i act s s₁) (hw : act.observed? = some (w, rc)) :
    s.g.V.heap.rcOf w = rc := by
  cases h with
  | step _ _ _ d _ =>
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at d
    cases d <;> simp only [DelAct.observed?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hw
    all_goals
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨ow, how, hrc⟩ := (by assumption : DelChildObs _ _ _)
      simp only [LeanHeap.rcOf, how, hrc, Option.map_some, Option.getD_some]

/-- **Each test's observed count is the count at its cut** (not trusted): at
a loop edge `m` of a walk whose label is a test (`skip`, `check`) of `w`
having observed `rc`, `rcAt … w m = rc`. -/
theorem DelWalk.observed_at {d : Bool} {i : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp) {m j w : Nat} {rc : Int}
    {act : DelAct} (hm : sp[m]? = some (.loop j act)) (hw : act.observed? = some (w, rc)) :
    rcAt s tr w m = rc :=
  (h.loop_at hm).observed hw

/-- The count word's count is in the 32-bit range, so its bytes determine it. -/
theorem CountWordAt.rcOf_range {V : AllocView} {rd : ByteReader} {c : Nat}
    (h : CountWordAt A V rd c) : RcRange (V.heap.rcOf c) := by
  obtain ⟨o, ho, -, hr, -, -⟩ := h
  simpa [LeanHeap.rcOf, ho] using hr

/-- `rawCount` of a multi-threaded count: its magnitude. -/
theorem rawCount_some_neg {rc : Int} {n : Nat} (h : rc < 0) (hn : rawCount rc = some n) :
    (n : Int) = -rc := by
  have h₀ : ¬ 0 < rc := by omega
  unfold rawCount at hn
  simp only [h₀, ite_false] at hn
  split at hn
  · cases hn; omega
  · cases hn

/-- `rawCount` of a single-threaded count: itself. -/
theorem rawCount_some_pos {rc : Int} {n : Nat} (h : 0 < rc) (hn : rawCount rc = some n) :
    (n : Int) = rc := by
  unfold rawCount at hn
  simp only [h, ite_true, Option.some.injEq] at hn
  subst hn; omega

/-- Any count `rawCount` reads is read as its magnitude. -/
theorem rawCount_some_natAbs {rc : Int} {n : Nat} (hn : rawCount rc = some n) :
    (n : Int) = rc.natAbs := by
  by_cases h : 0 < rc
  · rw [rawCount_some_pos h hn]; omega
  · have h' : rc < 0 := by
      unfold rawCount at hn
      simp only [h, ite_false] at hn
      split at hn
      · omega
      · cases hn
    rw [rawCount_some_neg h' hn]; omega

/-! ## The account at a cut -/

theorem DelEdge.erase_eq_free {e : DelEdge} {t a : Nat} (h : e.erase = .loop 0 (.free 0 t a)) :
    ∃ j i, e = .loop j (.free i t a) := by
  cases e with
  | loop j act => cases act <;> simp [DelEdge.erase, DelAct.eraseIdx] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨j, _, rfl⟩
  | finish => simp [DelEdge.erase] at h
  | env => simp [DelEdge.erase] at h

/-- **The account of the call's deletion at cut `k`** (not trusted;
DEL-CMP-ACCOUNT): over a trace from the start's cut `s` and an erased spine
`es`, with the root `a`, everything the account states at cut `k`, each
clause in terms of the erased spine and the cuts alone:

- `run`, `drained`: before the exit, the call's run, at some
  index, is the spine's fold from the start's run; once the exit is in the
  prefix, the fold is the drained run, which the exit erased;
- `guarded`, `order`, `claims`: every label met its guard; the root
  then the activated sources are the freed ones then the active one; the
  claims are, up to order, the worklist and the activations;
- `paired`: each landing (`commit`, `finalMT`) is the label right
  after the check by its thread at its source, slot and child;
- `slots`, `freeFull`: the discharged slots are, in order, each
  freed source's slots below its slot at the free, then the active source's
  below its active one; each free is of a present source at its full slot
  count;
- `nodes`, `activePin`, `queuedPin`, `body`, `lifetime`: the run's
  nodes are on `D` and present; each undischarged slot's child is present
  and off `D`; a node's body is kept from any earlier cut since which it has
  stayed a node; an undischarged slot's child keeps one lifetime (after the
  exit these hold with no node left);
- `freeOnce`: a free's lifetime is no later charge's at its address;
- `freeStale`: each free removed one stale row per scanned slot;
- `countWord`, `observed`, `counts`, `ledger`: each count a label
  reads is in the 32-bit range and is the `m_rc` word's bytes at its cut;
  each test's observed count is the count at its cut; from any earlier cut, the
  count of a present object and the ledger count of any row changed by the
  edges' charges, the own ones exact (`AccountAt.counts_raw`: the same in
  `rawCount` of a multi-threaded count, the invariant's reading off `D`; `counts_raw_pos`,
  `counts_raw_abs`: of a single-threaded one, and in general). -/
structure AccountAt (s : RunState) (tr : List RunStep) (a : Nat) (es : List DelEdge) (k : Nat) :
    Prop where
  run : (∀ e ∈ es.take k, e.isFinish = false) →
    ∃ j : Nat, (cutAt s tr k).g.dels[j]? = some (runOf ⟨some (a, 0), [], none⟩ (es.take k))
  drained : (∃ e ∈ es.take k, e.isFinish = true) →
    runOf ⟨some (a, 0), [], none⟩ (es.take k) = ⟨none, [], none⟩
  guarded : Guarded ⟨some (a, 0), [], none⟩ (spineActs (es.take k))
  order : a :: (spineActs (es.take k)).filterMap DelAct.activates? =
    (spineActs (es.take k)).filterMap DelAct.freeOf? ++
      ((runOf ⟨some (a, 0), [], none⟩ (es.take k)).active.map (·.1)).toList
  claims : ((spineActs (es.take k)).filterMap DelAct.claims?).Perm
    ((runOf ⟨some (a, 0), [], none⟩ (es.take k)).todo ++
      (spineActs (es.take k)).filterMap DelAct.activates?)
  paired : ∀ (j t a' kk w : Nat), ((spineActs (es.take k))[j]?.bind DelAct.lands?) = some (t, a', kk, w) →
    ∃ j', j = j' + 1 ∧ ((spineActs (es.take k))[j']?.bind DelAct.checks?) = some (t, a', kk, w)
  slots : (spineActs (es.take k)).filterMap DelAct.discharges? =
    expandSlots (freedSlots ⟨some (a, 0), [], none⟩ (spineActs (es.take k))) ++
      (runOf ⟨some (a, 0), [], none⟩ (es.take k)).scannedSlots
  nodes : ∀ x ∈ (runOf ⟨some (a, 0), [], none⟩ (es.take k)).nodes,
    x ∈ (cutAt s tr k).g.D ∧ ∃ o, (cutAt s tr k).g.V.heap x = some o
  activePin : ∀ (t kk j x : Nat) (o : Obj), (runOf ⟨some (a, 0), [], none⟩ (es.take k)).active = some (t, kk) →
    (cutAt s tr k).g.V.heap t = some o → kk ≤ j → (delRefs o.2)[j]? = some x →
    ((cutAt s tr k).g.V.heap x).isSome ∧ x ∉ (cutAt s tr k).g.D
  queuedPin : ∀ t ∈ (runOf ⟨some (a, 0), [], none⟩ (es.take k)).todo, ∀ (x : Nat) (o : Obj),
    (cutAt s tr k).g.V.heap t = some o → x ∈ delRefs o.2 →
    ((cutAt s tr k).g.V.heap x).isSome ∧ x ∉ (cutAt s tr k).g.D
  body : ∀ m ≤ k, ∀ (x : Nat) (o : Obj), (cutAt s tr m).g.V.heap x = some o →
    (∀ j, m ≤ j → j ≤ k → x ∈ (runOf ⟨some (a, 0), [], none⟩ (es.take j)).nodes) →
    ∃ o', (cutAt s tr k).g.V.heap x = some o' ∧ o'.2 = o.2
  lifetime : ∀ m ≤ k, ∀ t j x : Nat, (∀ n, m ≤ n → n ≤ k → ∃ o : Obj, (cutAt s tr n).g.V.heap t = some o ∧
      (delRefs o.2)[j]? = some x ∧
      ((∃ kk : Nat, (runOf ⟨some (a, 0), [], none⟩ (es.take n)).active = some (t, kk) ∧ kk ≤ j) ∨
        t ∈ (runOf ⟨some (a, 0), [], none⟩ (es.take n)).todo)) →
    liveAt s tr x k = liveAt s tr x m ∧ ∀ n, m ≤ n → n ≤ k → x ∉ (cutAt s tr n).g.D
  freeOnce : ∀ m k' t' a' b b' : Nat, m < k' → k' ≤ k →
    es[m]? = some (DelEdge.loop 0 (.free 0 t' a')) →
    liveAt s tr a' m = some b → liveAt s tr a' k' = some b' → b ≠ b'
  freeStale : ∀ m t' a' : Nat, m < k → es[m]? = some (DelEdge.loop 0 (.free 0 t' a')) →
    ∃ o : Obj, (cutAt s tr m).g.V.heap a' = some o ∧
      ∀ x, (cutAt s tr m).g.L.count (.stale a' x) = (delRefs o.2).count x
  freeFull : ∀ m t' a' : Nat, m < k → es[m]? = some (DelEdge.loop 0 (.free 0 t' a')) →
    ∃ o : Obj, (cutAt s tr m).g.V.heap a' = some o ∧
      (runOf ⟨some (a, 0), [], none⟩ (es.take m)).active = some (a', (delRefs o.2).length)
  countWord : ∀ (m j w : Nat) (act : DelAct), m < k → es[m]? = some (DelEdge.loop j act) →
    act.reads? = some w →
      RcRange (rcAt s tr w m) ∧ BytesAt (cutAt s tr m).g.rd w (rcBytes (rcAt s tr w m))
  observed : ∀ (m j w : Nat) (rc : Int) (act : DelAct), m < k →
    es[m]? = some (DelEdge.loop j act) → act.observed? = some (w, rc) → rcAt s tr w m = rc
  counts : ∀ m ≤ k, ∀ x : Nat, (∀ n, m ≤ n → n ≤ k → ((cutAt s tr n).g.V.heap x).isSome) →
    rcAt s tr x k - rcAt s tr x m = ((List.range' m (k - m)).map (edgeDelta s tr es x)).sum
  ledger : ∀ m ≤ k, ∀ y : InFlight,
    (lcAt s tr y k : Int) - lcAt s tr y m = ((List.range' m (k - m)).map (edgeLDelta s tr es y)).sum

/-- **The account holds at every cut of a walk** (not trusted): along a
walk from the start's run, given the cut invariant at every cut, `AccountAt`
holds at every cut, the exit's included, over the erased spine. -/
theorem DelWalk.account {d : Bool} {i a : Nat} {s : RunState} {tr : List RunStep}
    {sp : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp)
    (hr : s.g.dels[i]? = some ⟨some (a, 0), [], none⟩)
    (hc : ∀ k ≤ tr.length, ∃ E W φ, PhaseCut A Q P tid hf E W φ (cutAt s tr k)) :
    ∀ k ≤ tr.length, AccountAt s tr a (sp.map DelEdge.erase) k := by
  intro k hk
  have etake : ∀ n, (sp.map DelEdge.erase).take n = (sp.take n).map DelEdge.erase := fun n =>
    (List.map_take ..).symm
  have hrun : (∀ e ∈ sp.take k, e.isFinish = false) → ∀ n, n ≤ k →
      (cutAt s tr n).g.dels[cursorOf i (sp.take n)]? =
        some (runOf ⟨some (a, 0), [], none⟩ ((sp.map DelEdge.erase).take n)) := fun hfin n hn => by
    rw [etake, runOf_erase]
    exact h.run_at hr n fun e he => hfin e (by
      have e' : sp.take n = (sp.take k).take n := by rw [List.take_take, Nat.min_eq_left hn]
      rw [e'] at he; exact List.mem_of_mem_take he)
  have hdr : (∃ e ∈ (sp.map DelEdge.erase).take k, e.isFinish = true) →
      runOf ⟨some (a, 0), [], none⟩ ((sp.map DelEdge.erase).take k) = ⟨none, [], none⟩ := by
    rintro ⟨e, he, hfe⟩
    rw [etake, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [etake, runOf_erase]
    exact h.finish_run hr k ⟨e', he', by rwa [DelEdge.isFinish_erase] at hfe⟩
  have hcase : (∀ e ∈ sp.take k, e.isFinish = false) ∨
      runOf ⟨some (a, 0), [], none⟩ ((sp.map DelEdge.erase).take k) = ⟨none, [], none⟩ := by
    refine (Classical.em _).imp id fun hn => hdr ?_
    refine Classical.byContradiction fun hne => hn fun e he => ?_
    cases hfe : e.isFinish
    · rfl
    · exact absurd ⟨e.erase, by rw [etake]; exact List.mem_map_of_mem he,
        by rw [DelEdge.isFinish_erase]; exact hfe⟩ hne
  have hgk : Guarded ⟨some (a, 0), [], none⟩ (spineActs (sp.take k)) := by
    have := h.guarded hr
    rw [← spineActs_take_append_drop sp k] at this
    exact this.of_append
  have hgE : Guarded ⟨some (a, 0), [], none⟩ (spineActs ((sp.map DelEdge.erase).take k)) := by
    rw [etake, spineActs_erase]; exact hgk.eraseIdx
  obtain ⟨hord, hcl⟩ := h.order_at hr k
  have hgetm : ∀ {m t' a' : Nat}, (sp.map DelEdge.erase)[m]? = some (DelEdge.loop 0 (.free 0 t' a')) →
      ∃ j i' : Nat, sp[m]? = some (DelEdge.loop j (.free i' t' a')) := by
    intro m t' a' hm
    rw [List.getElem?_map] at hm
    cases e : sp[m]? with
    | none => rw [e] at hm; cases hm
    | some x =>
      rw [e] at hm
      obtain ⟨j, i', rfl⟩ := DelEdge.erase_eq_free (Option.some.inj hm)
      exact ⟨j, i', rfl⟩
  refine
    { run := ?_, drained := hdr, guarded := hgE, order := ?_, claims := ?_,
      paired := hgE.paired_of_none rfl, slots := ?_, nodes := ?_, activePin := ?_,
      queuedPin := ?_, body := ?_, lifetime := ?_, freeOnce := ?_, freeStale := ?_,
      freeFull := ?_, countWord := ?_, observed := ?_, counts := ?_, ledger := ?_ }
  · intro hfE
    refine ⟨_, hrun (fun e he => ?_) k (Nat.le_refl _)⟩
    have := hfE e.erase (by rw [etake]; exact List.mem_map_of_mem he)
    rwa [DelEdge.isFinish_erase] at this
  · rw [etake, spineActs_erase, filterMap_activates_eraseIdx, filterMap_freeOf_eraseIdx, runOf_erase]
    exact hord
  · rw [etake, spineActs_erase, filterMap_activates_eraseIdx, filterMap_claims_eraseIdx, runOf_erase]
    exact hcl
  · have := hgE.slots
    have e₀ : (⟨some (a, 0), [], none⟩ : DelRun).scannedSlots = [] := rfl
    rw [e₀, List.nil_append] at this
    rw [runOf_eq]; exact this
  · intro x hx
    rcases hcase with hfin | hd
    · obtain ⟨E, W, φ, hck⟩ := hc k hk
      exact hck.node_present (hrun hfin k (Nat.le_refl _)) hx
    · rw [hd] at hx; simp [DelRun.nodes] at hx
  · intro t kk j x o hact ho hkj hx
    rcases hcase with hfin | hd
    · obtain ⟨E, W, φ, hck⟩ := hc k hk
      exact hck.active_slot_pinned (hrun hfin k (Nat.le_refl _)) hact ho hkj hx
    · rw [hd] at hact; cases hact
  · intro t ht x o ho hx
    rcases hcase with hfin | hd
    · obtain ⟨E, W, φ, hck⟩ := hc k hk
      exact hck.queued_slot_pinned (hrun hfin k (Nat.le_refl _)) ht ho hx
    · rw [hd] at ht; simp at ht
  · intro m hm x o ho hn
    rcases hcase with hfin | hd
    · have hsub : ∀ e ∈ sp.take m, e.isFinish = false := fun e he => hfin e (by
        have e' : sp.take m = (sp.take k).take m := by rw [List.take_take, Nat.min_eq_left hm]
        rw [e'] at he; exact List.mem_of_mem_take he)
      have hw := h.drop m hsub
      have hrm := hrun hfin m hm
      rw [etake, runOf_erase] at hrm
      have hlen : k ≤ tr.length := hk
      obtain ⟨o', ho', hb⟩ := hw.body_stable hrm
        (fun j hj => by
          rw [cutAt_drop]
          exact hc (m + j) (by simp at hj; omega))
        ho (k - m)
        (fun j hj => by
          rw [runOf_take_add]
          have := hn (m + j) (by omega) (by omega)
          rwa [etake, runOf_erase] at this)
        (fun e he => by
          rw [← List.drop_take] at he
          exact hfin e (List.mem_of_mem_drop he))
      rw [cutAt_drop, Nat.add_sub_cancel' hm] at ho'
      exact ⟨o', ho', hb⟩
    · have := hn k hm (Nat.le_refl _)
      rw [hd] at this; simp [DelRun.nodes] at this
  · intro m hm t j x hslot
    rcases hcase with hfin | hd
    · refine h.slot_lifetime (t := t) (j := j) hr hc hm hk hfin fun n h₀ h₁ => ?_
      obtain ⟨o, ho, hx, hst⟩ := hslot n h₀ h₁
      rw [etake, runOf_erase] at hst
      exact ⟨o, ho, hx, hst⟩
    · obtain ⟨o, -, -, hst⟩ := hslot k hm (Nat.le_refl _)
      rw [hd] at hst; simp at hst
  · intro m k' t' a' b b' hmk hk' hm hb hb'
    obtain ⟨j, i', hsm⟩ := hgetm hm
    exact h.free_lifetimes_ne (m' := k') hmk hsm hb hb'
  · intro m t' a' hmk hm
    obtain ⟨j, i', hsm⟩ := hgetm hm
    obtain ⟨E, W, φ, hcm⟩ := hc m (by omega)
    exact (h.loop_at hsm).free_stale hcm
  · intro m t' a' _ hm
    obtain ⟨j, i', hsm⟩ := hgetm hm
    obtain ⟨o, ho, hact⟩ := h.free_full hr hsm
    exact ⟨o, ho, by rw [etake, runOf_erase]; exact hact⟩
  · intro m j w act _ hm hw
    rw [List.getElem?_map] at hm
    cases e : sp[m]? with
    | none => rw [e] at hm; cases hm
    | some x =>
      rw [e] at hm
      cases x with
      | loop j' act' =>
        simp only [Option.map_some, Option.some.injEq, DelEdge.erase, DelEdge.loop.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        rw [DelAct.reads?_eraseIdx] at hw
        exact ⟨((h.loop_at e).count_word hw).rcOf_range, h.count_bytes e hw⟩
      | finish => simp [DelEdge.erase] at hm
      | env => simp [DelEdge.erase] at hm
  · intro m j w rc act _ hm hw
    rw [List.getElem?_map] at hm
    cases e : sp[m]? with
    | none => rw [e] at hm; cases hm
    | some x =>
      rw [e] at hm
      cases x with
      | loop j' act' =>
        simp only [Option.map_some, Option.some.injEq, DelEdge.erase, DelEdge.loop.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        rw [DelAct.observed?_eraseIdx] at hw
        exact h.observed_at e hw
      | finish => simp [DelEdge.erase] at hm
      | env => simp [DelEdge.erase] at hm
  · intro m hm x hp
    have := h.rc_interval (m₀ := m) (k - m) (fun n h₀ h₁ => hp n h₀ (by omega))
    rw [Nat.add_sub_cancel' hm] at this
    rw [this, edgeDelta_erase_fun]
  · intro m hm y
    have := h.ledger_interval y m (k - m)
    rw [Nat.add_sub_cancel' hm] at this
    rw [this, edgeLDelta_erase_fun]

/-- **The counts in the raw form** (not trusted): where a present
object's count is multi-threaded at both ends of an interval, `rawCount` of
it (the references the count stands for) changes by minus the edges'
charges: each own commit one reference fewer. This is arithmetic on the
model's heap count: the global invariant counts an object's references by
`rawCount` only off the deletion set (`GlobalCount`), so for an object on
`D` (a claimed child, whose header the worklist's link holds) it is not the
invariant's reading. -/
theorem AccountAt.counts_raw {s : RunState} {tr : List RunStep} {a : Nat} {es : List DelEdge}
    {k : Nat} (hA : AccountAt s tr a es k) {m x nm nk : Nat} (hm : m ≤ k)
    (hp : ∀ n, m ≤ n → n ≤ k → ((cutAt s tr n).g.V.heap x).isSome)
    (hnm : rcAt s tr x m < 0) (hnk : rcAt s tr x k < 0)
    (hrm : rawCount (rcAt s tr x m) = some nm) (hrk : rawCount (rcAt s tr x k) = some nk) :
    (nk : Int) - nm = -((List.range' m (k - m)).map (edgeDelta s tr es x)).sum := by
  have := hA.counts m hm x hp
  rw [rawCount_some_neg hnk hrk, rawCount_some_neg hnm hrm]
  omega

/-- **The counts in the raw form, single-threaded** (not trusted): where a
present object's count is single-threaded at both ends of an interval,
`rawCount` of it changes by the edges' charges (the invariant's reading off
the deletion set, as for `counts_raw`). -/
theorem AccountAt.counts_raw_pos {s : RunState} {tr : List RunStep} {a : Nat} {es : List DelEdge}
    {k : Nat} (hA : AccountAt s tr a es k) {m x nm nk : Nat} (hm : m ≤ k)
    (hp : ∀ n, m ≤ n → n ≤ k → ((cutAt s tr n).g.V.heap x).isSome)
    (hpm : 0 < rcAt s tr x m) (hpk : 0 < rcAt s tr x k)
    (hrm : rawCount (rcAt s tr x m) = some nm) (hrk : rawCount (rcAt s tr x k) = some nk) :
    (nk : Int) - nm = ((List.range' m (k - m)).map (edgeDelta s tr es x)).sum := by
  have := hA.counts m hm x hp
  rw [rawCount_some_pos hpk hrk, rawCount_some_pos hpm hrm]
  omega

/-- **The counts in the raw form, in general** (not trusted): wherever
`rawCount` reads a present object's count at both ends of an interval (the
invariant's reading off the deletion set, as for `counts_raw`), its
readings are the counts' magnitudes, and the counts differ by
the edges' charges. Across a change of sign the readings' difference is
that of the magnitudes, not a sum of the charges: the call's own charges
keep the sign (`plainLive` from above `1`, `commit` from below `-1`), so
only another thread's edge changes it. -/
theorem AccountAt.counts_raw_abs {s : RunState} {tr : List RunStep} {a : Nat} {es : List DelEdge}
    {k : Nat} (hA : AccountAt s tr a es k) {m x nm nk : Nat} (hm : m ≤ k)
    (hp : ∀ n, m ≤ n → n ≤ k → ((cutAt s tr n).g.V.heap x).isSome)
    (hrm : rawCount (rcAt s tr x m) = some nm) (hrk : rawCount (rcAt s tr x k) = some nk) :
    (nm : Int) = (rcAt s tr x m).natAbs ∧ (nk : Int) = (rcAt s tr x k).natAbs ∧
      rcAt s tr x k - rcAt s tr x m = ((List.range' m (k - m)).map (edgeDelta s tr es x)).sum :=
  ⟨rawCount_some_natAbs hrm, rawCount_some_natAbs hrk, hA.counts m hm x hp⟩

/-- **The account depends only on the erased spine** (not trusted; the
bare-trace corollary): two walks over one trace from cursors holding the
start's run have equal erased spines (`DelWalk.erase_eq`), so at every cut
one's account is the other's. -/
theorem DelWalk.account_erase {d d' : Bool} {i i' a : Nat} {s : RunState} {tr : List RunStep}
    {sp sp' : List DelEdge} (h : DelWalk A Ψ Q P tid hf d i s tr sp)
    (h' : DelWalk A Ψ Q P tid hf d' i' s tr sp')
    (hr : s.g.dels[i]? = some ⟨some (a, 0), [], none⟩)
    (hr' : s.g.dels[i']? = some ⟨some (a, 0), [], none⟩) (k : Nat) :
    AccountAt s tr a (sp.map DelEdge.erase) k ↔ AccountAt s tr a (sp'.map DelEdge.erase) k := by
  rw [(h.erase_eq h' hr hr').2]

/-! ## The window theorem -/

/-- **The account of one window of the call's split deletion** (not
trusted; DEL-CMP-ACCOUNT's headline): a `SeqRD` trace whose first edge is
the call's own, from an open release on `a` at the cut `s`, to the phase
`del a 0` (so the edge is the split deletion's start, not the atomic final
landing `OwnE_R` also admits there), then on from the start's cut; with
`SeqRD.phase`'s obligations over the whole trace, verbatim, and the cut
invariant at `s`. Then:

- the first edge is the start (`OwnDelStart`), pushing the run with the root
  `a` active at slot `0` and an empty worklist at index `0`;
- there is a spine (`DelWalk`): the trace after the start is a walk over its
  prefix with that spine, either the whole of it without reaching the exit,
  or ending at the exit, the rest a `SeqRD` trace from `idle`;
- the cut invariant holds at every cut of the walk: before the exit at the
  phase `del a` at the spine's cursor, the writer index and exemptions
  those of the trace from `s` to that cut (so `PhaseFacts` there gives the
  record and the run's publicity and bytes at the cursor), and at the exit
  at `idle`;
- the account (`AccountAt`) holds at every cut of the walk, the exit's
  included, over the erased spine;
- at the exit, the frees are the root then each activated source, in order,
  and the claims are, up to order, the activations: none is left pending.

The account's clauses come from:
the cut invariant at the spine's phase (`SeqRD.walk`'s prefixes, `SeqRD.phase`);
the run at every cut before the exit (`DelWalk.run_at`) and the drained run
after it (`DelWalk.finish_run`); the label guards (`DelWalk.guarded`), with
each landing after its check (`Guarded.paired_of_none`) and the discharged
slots (`Guarded.slots`, `DelWalk.free_full`); frees in activation order and claims as activations,
at every cut and at the exit (`DelWalk.order_at`, `DelWalk.order_done`);
the sources' bodies kept from claim to free (`DelWalk.body_stable`); an
undischarged slot's target present, off `D` and of one lifetime throughout
(`DelWalk.slot_lifetime`); no lifetime freed twice
(`DelWalk.free_lifetimes_ne`); the counts and the ledger over any interval
(`DelWalk.rc_interval`, `DelWalk.ledger_interval`, `OwnDelLoop.free_stale`),
each read count the `m_rc` word (`DelWalk.count_bytes`) and each test's
observed count the count (`DelWalk.observed_at`);
and the spine is unique once its indices are erased (`DelWalk.erase_eq`). -/
theorem SeqRD.window_acct {W : List Nat} {a : Nat} {rcT : Int} {temp : Bool} {s s₁ : RunState}
    {c p : Nat → Nat} {tr : List RunStep} {φₑ : PhaseRD}
    (h₀ : SeqRD A Ψ Q₀ Q P tid hf W (.base (.rel a rcT temp)) s [⟨true, c, p, s₁⟩] (.del a 0))
    (h₁ : SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s [⟨true, c, p, s₁⟩]) (.del a 0) s₁ tr φₑ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (Ex : List RunStep → List Nat)
    (hbase : ∀ pre post c' p' u₁ ψ ψ₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨true, c', p', u₁⟩ :: post →
      OwnE_R A Ψ Q₀ Q tid hf (GRunS.endW W s pre) ψ c' p' (RunStep.last s pre) u₁ ψ₁ →
      OwnLayOb A hf (Ex pre) (Ex (pre ++ [⟨true, c', p', u₁⟩])) (RunStep.last s pre) u₁)
    (hdel : ∀ pre post c' p' u₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨true, c', p', u₁⟩ :: post →
      OwnDelEdge A tid c' p' (RunStep.last s pre) u₁ → Ex (pre ++ [⟨true, c', p', u₁⟩]) = Ex pre)
    (henv : ∀ pre post c' p' u₁,
      (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ ⟨false, c', p', u₁⟩ :: post →
      Ex (pre ++ [⟨false, c', p', u₁⟩]) = Ex pre)
    (hcut : PhaseCut A Q P tid hf (Ex []) W (.base (.rel a rcT temp)) s) :
    OwnDelStart A tid a c p s s₁ ∧ s₁.g.dels[0]? = some ⟨some (a, 0), [], none⟩ ∧
      ∃ (d : Bool) (tr₁ tr₂ : List RunStep) (sp : List DelEdge), tr = tr₁ ++ tr₂ ∧
        DelWalk A Ψ Q P tid hf d 0 s₁ tr₁ sp ∧
        ((d = false ∧ tr₂ = []) ∨
          (d = true ∧ SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁)) (.base .idle)
            (RunStep.last s₁ tr₁) tr₂ φₑ)) ∧
        (∀ k ≤ tr₁.length, ∃ E W φ, PhaseCut A Q P tid hf E W φ (cutAt s₁ tr₁ k)) ∧
        (∀ k, (∀ e ∈ sp.take k, e.isFinish = false) →
          PhaseCut A Q P tid hf (Ex (⟨true, c, p, s₁⟩ :: tr₁.take k))
            (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁.take k)) (.del a (cursorOf 0 (sp.take k)))
            (cutAt s₁ tr₁ k)) ∧
        (d = true →
          PhaseCut A Q P tid hf (Ex (⟨true, c, p, s₁⟩ :: tr₁)) (GRunS.endW W s (⟨true, c, p, s₁⟩ :: tr₁))
            (.base .idle) (RunStep.last s₁ tr₁)) ∧
        (∀ k ≤ tr₁.length, AccountAt s₁ tr₁ a (sp.map DelEdge.erase) k) ∧
        (d = true →
          (spineActs (sp.map DelEdge.erase)).filterMap DelAct.freeOf? =
              a :: (spineActs (sp.map DelEdge.erase)).filterMap DelAct.activates? ∧
            ((spineActs (sp.map DelEdge.erase)).filterMap DelAct.claims?).Perm
              ((spineActs (sp.map DelEdge.erase)).filterMap DelAct.activates?)) := by
  have hst : OwnDelStart A tid a c p s s₁ := by
    cases h₀ with
    | own step _ _ _ rest =>
      cases rest
      rcases step with ⟨ψ, ψ₁, -, e, -⟩ | ⟨a', rcT', t', e, e', hs⟩ | ⟨a', j, act, e, -⟩ |
          ⟨a', j, e, -⟩
      · cases e
      · cases e; cases e'; exact hs
      · cases e
      · cases e
  have hr₀ : s₁.g.dels[0]? = some ⟨some (a, 0), [], none⟩ := by
    rw [hst.frameAt.1]; rfl
  have hF : SeqRD A Ψ Q₀ Q P tid hf W (.base (.rel a rcT temp)) s (⟨true, c, p, s₁⟩ :: tr) φₑ :=
    GRunS.SeqOn.append_iff (tr₁ := [⟨true, c, p, s₁⟩]) |>.mpr ⟨_, h₀, h₁⟩
  obtain ⟨d, tr₁, tr₂, sp, htr, hw, hend, hpre, hdone⟩ := SeqRD.walk h₁ ⟨_, hr₀⟩
  have hph : ∀ (l l' : List RunStep) (φ' : PhaseRD), tr = l ++ l' →
      SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s [⟨true, c, p, s₁⟩]) (.del a 0) s₁ l φ' →
      PhaseCut A Q P tid hf (Ex (⟨true, c, p, s₁⟩ :: l)) (GRunS.endW W s (⟨true, c, p, s₁⟩ :: l)) φ'
        (RunStep.last s₁ l) := by
    intro l l' φ' hl hs
    have hFl : SeqRD A Ψ Q₀ Q P tid hf W (.base (.rel a rcT temp)) s (⟨true, c, p, s₁⟩ :: l) φ' :=
      GRunS.SeqOn.append_iff (tr₁ := [⟨true, c, p, s₁⟩]) |>.mpr ⟨_, h₀, hs⟩
    have ext : ∀ {pre post : List RunStep} {x : RunStep},
        (⟨true, c, p, s₁⟩ :: l : List RunStep) = pre ++ x :: post →
        (⟨true, c, p, s₁⟩ :: tr : List RunStep) = pre ++ x :: (post ++ l') := by
      intro pre post x e
      rw [hl, ← List.cons_append, e, List.append_assoc, List.cons_append]
    exact SeqRD.phase hFl hQ₀ hM Ex
      (fun pre post c' p' u₁ ψ ψ₁ e => hbase pre (post ++ l') c' p' u₁ ψ ψ₁ (ext e))
      (fun pre post c' p' u₁ e => hdel pre (post ++ l') c' p' u₁ (ext e))
      (fun pre post c' p' u₁ e => henv pre (post ++ l') c' p' u₁ (ext e)) hcut
  have hcAll : ∀ k ≤ tr₁.length, ∃ E W φ, PhaseCut A Q P tid hf E W φ (cutAt s₁ tr₁ k) := by
    intro k _
    have eF : (⟨true, c, p, s₁⟩ :: tr : List RunStep) =
        (⟨true, c, p, s₁⟩ :: tr₁.take k) ++ (tr₁.drop k ++ tr₂) := by
      rw [htr, List.cons_append, ← List.append_assoc, List.take_append_drop]
    have hF' := hF
    have hb := hbase
    have hd := hdel
    have he := henv
    rw [eF] at hF' hb hd he
    obtain ⟨φₘ, -, hc⟩ := SeqRD.phase_cut hF' hQ₀ hM Ex hb hd he hcut
    exact ⟨_, _, _, hc⟩
  refine ⟨hst, hr₀, d, tr₁, tr₂, sp, htr, hw, hend, hcAll,
    fun k hk => hph (tr₁.take k) (tr₁.drop k ++ tr₂) _
      (by rw [htr, ← List.append_assoc, List.take_append_drop]) (hpre k hk),
    fun hd => hph tr₁ tr₂ _ htr (hdone hd),
    fun k hk => hw.account hr₀ hcAll k hk, fun hd => ?_⟩
  subst hd
  rw [spineActs_erase, filterMap_activates_eraseIdx, filterMap_freeOf_eraseIdx,
    filterMap_claims_eraseIdx]
  exact hw.order_done hr₀

end LeanObjectModel
