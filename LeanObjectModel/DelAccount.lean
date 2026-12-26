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

DRAFT: first part only (labels determined by the pre-state; lifetimes).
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

/-- **Another thread's step keeps a surviving object's allocation, or its
change is private to one thread** (not trusted): either every object present
before and after the step and allocator-backed before is allocator-backed
after (`GState.BackingKept`), or the step is an `assumed` one whose blocks
are kept and each of whose heap changes is at an absent address or at an
object exclusive to the stepping thread (`GlobalExclusive`).

What "allocator-backed after" pins (`AllocBacked`): for a body `array`,
`sarray`, `string`, `closure`, or `sealed` of a kind other than `.thunk` and
`.ref`, a block at `x` of exactly the survivor's extent after the step,
`(x, o'.extent) ∈ blocks`; for a body `ctor`, `sealed .thunk` or
`sealed .ref`, only that some block is recorded at `x`, `∃ n, (x, n) ∈
blocks`, of any size. The second is weaker: it says nothing of the block's
size against the object. Neither form states `o'.extent = o.extent`.

This is the checked support of `liveAt`'s identity, under which a `some →
some` heap entry carries its lifetime. A state pair cannot tell an
in-place change from a free and a reallocation at the same address within
one step, so the identity itself is a definition. Its fidelity rests on the
model's steps being the runtime's atomic steps, no one of which frees and
reallocates at one address, as each arm's premises encode: an adopted
object's address is absent before (`AllocView.publish`, `AllocStep.adopt`'s
heap premise); a copy's or an ensure's result lies on fresh storage apart
from the input view (`AllocView.FreshBlock.heap_none`, Runtime.lean), so
it is absent before the old object is dropped; and the other changes at a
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

/-! ## Cuts and allocation lifetimes -/

/-- The state at cut `k` of a trace from `s`: cut `0` is `s`, cut `k + 1`
the state after the trace's step `k`. -/
def cutAt (s : RunState) (tr : List RunStep) (k : Nat) : RunState :=
  RunStep.last s (tr.take k)

/-- An allocation lifetime: an address and the cut at which the object now
there appeared in the heap (`0`: present at the trace's first cut). -/
structure Lifetime where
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
def lifetimeAt (s : RunState) (tr : List RunStep) (x k : Nat) : Option Lifetime :=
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

end LeanObjectModel
