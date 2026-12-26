/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallLiftI

/-!
# What a mark segment keeps private (milestone 5, item A3d-4W-a)

A ref exchange after the call's own `lean_mark_mt` (`Ref.set`'s mark,
then its exchange) is asked `RefSwapOK`, on the atomic path (`rc ≤ 0`,
`RefSwapDom`), at every end of a mark segment leaving the event's view
and bytes that is of the discipline, laid out, with well-formed tokens
and at the event's call state (`IRestartsP`'s `mark` case, then its
`refSwap` case): what the new word reaches allocated, shared and
unmarked, and, when the word changes, no operation in flight borrowing
through the ref's slot (`PendingOp.nodes`). Inside a segment that walks,
the other threads take steps, which may start operations
(`PendStep.begin`, `getOpen`). This file states what a segment keeps,
so that a client can discharge those clauses at every segment end, not
only at the one it builds:

- `DisciplineP.callAccessible_unmarked`: at an idle state of the
  discipline, what the call reaches is neither marked nor reserved
  (`markedHidden`, `reserved`; another marking's worklist may still
  name it). It holds at both ends of a segment (`MarkSegmentP`'s idle
  clauses). For the new word's whole reach, allocated, shared and
  unmarked, `DisciplineP.reach_shared` (`MarkPublish.lean`) packages it.
- `GRun.private_busy`: along a run of busy own steps and other threads'
  steps from a state of the discipline, an object the call or its
  caller's frame holds that the threads reach through no other
  reference (`Accessible`) and no deletion reaches (`DelAccess`) stays
  so, the discipline kept. The steps acquire, change and store only
  what the threads or the deletions reach (`OtherStepP.accessible_back`,
  `delAccess_back`); the walk's steps (`OwnStepM.walk_of_busy`,
  `CallLiftI.lean`) write counts alone (`OwnWalk.accessible_back`).
- `DisciplineP.not_pendReach`, `DisciplineP.not_mem_pend_nodes`: what
  the threads do not reach no operation in flight exposes
  (`DisciplineP.pendAccessible`), so it is on no operation's lender.
- `MarkSegmentP.private`, `MarkSegmentP.pendOff`: the two together over
  a mark segment (its own steps busy, `GRun.busy_endP`): such an object
  stays unreached at the segment's end, and is on no operation's lender
  there. For a state after further steps, `GRun.private_busy` applies to
  the run up to it.

The premise is on the ref itself: held by the call or its caller's
frame, reached by no other thread and no deletion. A ref another thread
holds is outside it; for that one the discipline gives the lender-slot
clause directly, at every ref (REFSWAP-PENDWALK: no operation in flight
lends through a ref, `GState.NoRefLender`;
`Discipline.refSwap_notLender`). `MarkSegmentP.pendOff` reaches the
clause another way, from the ref's privacy kept over the segment and
what operations in flight may reach (`DisciplineP.pendAccessible`), not
from `NoRefLender` at the ref; it still assumes the discipline, which
the segment's steps keep (the call's busy walk steps and the other
threads' steps under the rely, which asks `NoRefLender` of a begin).
`tests/LeanObjectModelTests/ApplyRefSetWalk.lean` discharges the clause
each way, once each.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **What the call reaches at an idle state is neither marked nor
reserved**: not marked (`markedHidden`: another marking's marked objects
the call does not reach) and not reserved (`reserved`: another
marking's reservation the call does not see, `CallAccessible.visible`);
idle, the call has no record of its own. -/
theorem DisciplineP.callAccessible_unmarked {Pw Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) (hi : s.g.CallIdle) {x : Nat} (hx : CallAccessible hf s x) :
    ¬ s.g.Marked x ∧ ¬ s.g.Reserved x := by
  have hncr := hi.not_callReserved x
  exact ⟨fun hm => (hd.markedHidden x hm).1 hncr hx,
    fun hres => (hd.reserved x hres).1 hncr (CallAccessible.visible hx)⟩

/-- **What the threads do not reach no operation in flight exposes**
(`DisciplineP.pendAccessible`). -/
theorem DisciplineP.not_pendReach {Pw Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) {x : Nat} (hA : ¬ Accessible hf s x) : ¬ s.g.PendReach x :=
  fun h => hA (hd.pendAccessible h)

/-- **What the threads do not reach is on no operation's lender**
(`PendingOp.nodes`, a root of `GState.PendReach`). -/
theorem DisciplineP.not_mem_pend_nodes {Pw Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : DisciplineP Q Pw hf s) {x : Nat} (hA : ¬ Accessible hf s x) :
    ∀ op ∈ s.g.pend, x ∉ op.nodes :=
  fun op hop hn => hd.not_pendReach hA (.root (.inr (.inr ⟨op, hop, hd.noCallLoan _ hop, hn⟩)))

/-- **Along busy own steps and other threads' steps, what the call holds
and the threads and deletions do not reach stays so**, the discipline
kept: from a state of the discipline at `Q`, the call's own steps at
`Q₀ ⊆ Q` (the frame's references on `Q \ Q₀`) each from or to a busy
state (walk steps, `OwnStepM.walk_of_busy`, which keep the call's
references and change counts alone: `OwnWalk.accessible_back`,
`delAccess_back`), the other threads' at the write permission `Pw`
(which acquire, change and store only what the threads or the
deletions reach, or what an operation in flight exposes, which the
threads reach: `OtherStepP.accessible_back`, `delAccess_back`). The
object stays allocated: the call holds it. -/
theorem GRun.private_busy {Pw Q₀ Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ (¬ a.g.CallIdle ∨ ¬ b.g.CallIdle))
      (OtherStepP A Ψ Q Pw hf) c p s s')
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf s)
    {x : Nat} (hx : 0 < s.mine x + hf x) (hA : ¬ Accessible hf s x) (hD : ¬ DelAccess s x) :
    DisciplineP Q Pw hf s' ∧ s'.mine = s.mine ∧ ¬ Accessible hf s' x ∧ ¬ DelAccess s' x := by
  induction h with
  | done => exact ⟨hd, rfl, hA, hD⟩
  | @own c p c' p' s s₁ s₂ hs _ ih =>
    have hw := hs.1.walk_of_busy hs.2
    have hm₁ : s₁.mine = s.mine := hw.mine
    obtain ⟨hd₂, hm₂, hA₂, hD₂⟩ := ih (hs.1.discipline_mut hQ₀ hM hd).2.1 (by rw [hm₁]; exact hx)
      (fun h => hA (hw.accessible_back hd.inv h).2) (fun h => hD (hw.delAccess_back hd.inv h).2)
    exact ⟨hd₂, hm₂.trans hm₁, hA₂, hD₂⟩
  | @env c p c' p' s s₁ s₂ hs _ ih =>
    have hsome : s.g.V.heap x ≠ none := by
      have := OwnWalk.held_isSome hd.inv (r := x) (by have := hd.held_ge x; omega)
      intro e; rw [e] at this; cases this
    have hpa : PendStep A c p s.g s₁.g → ∀ z, s.g.PendReach z → Accessible hf s z :=
      fun _ _ hz => hd.pendAccessible hz
    have hm₁ : s₁.mine = s.mine := hs.mine_eq
    have hback : ∀ {P : Prop}, (s.g.V.heap x = none ∨ Accessible hf s x ∨ DelAccess s x) → P :=
      fun h => (h.elim hsome fun h => h.elim hA hD).elim
    obtain ⟨hd₂, hm₂, hA₂, hD₂⟩ := ih (hs.discipline hd).2.1 (by rw [hm₁]; exact hx)
      (fun h => hback (hs.accessible_back hd.deletions hpa h))
      (fun h => hback (hs.delAccess_back hd.deletions hpa h))
    exact ⟨hd₂, hm₂.trans hm₁, hA₂, hD₂⟩

/-- **A mark segment keeps what the call holds and the threads and
deletions do not reach so** (`GRun.private_busy`), from a state of the
discipline: its own steps are busy walk steps (the start from the idle
`σ` to a busy state, the iterations between busy states, the finish
from a busy state). The discipline at its end is kept too. -/
theorem MarkSegmentP.private {Pw Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat}
    {σ τ : RunState} (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf σ)
    {x : Nat} (hx : 0 < σ.mine x + hf x) (hA : ¬ Accessible hf σ x) (hD : ¬ DelAccess σ x) :
    DisciplineP Q Pw hf τ ∧ ¬ Accessible hf τ x ∧ ¬ DelAccess τ x := by
  obtain ⟨-, -, ⟨-, -, rfl, -⟩ | ⟨_, _, _, _, _, _, s₀, s₁, hst, hb₀, -, hrun, hfin, -⟩⟩ := h
  · exact ⟨hd, hA, hD⟩
  have hr : GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ (¬ a.g.CallIdle ∨ ¬ b.g.CallIdle))
      (OtherStepP A Ψ Q Pw hf) _ _ σ τ :=
    .own ⟨hst, .inr hb₀⟩ ((hrun.mono (fun _ _ _ _ h => ⟨h.1, .inr h.2⟩) fun _ _ _ _ h => h).append
      (.own ⟨hfin, .inl (hrun.busy_endP hb₀)⟩ (.done _)))
  obtain ⟨hd', -, hA', hD'⟩ := hr.private_busy hQ₀ hM hd hx hA hD
  exact ⟨hd', hA', hD'⟩

/-- **At a mark segment's end no operation in flight borrows through
what the call holds and the threads and deletions did not reach at its
start** (`MarkSegmentP.private`, `DisciplineP.not_mem_pend_nodes`): the
lender-slot clause of `RefSwapOK` for a ref so held, at every segment
end. -/
theorem MarkSegmentP.pendOff {Pw Q₀ Q : Nat → Prop} {hf : Nat → Nat} {w : Nat} {reqs : List Nat}
    {σ τ : RunState} (h : MarkSegmentP A Ψ Q₀ Q Pw hf w reqs σ τ)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a) (hd : DisciplineP Q Pw hf σ)
    {x : Nat} (hx : 0 < σ.mine x + hf x) (hA : ¬ Accessible hf σ x) (hD : ¬ DelAccess σ x) :
    ∀ op ∈ τ.g.pend, x ∉ op.nodes :=
  let ⟨hd', hA', _⟩ := h.private hQ₀ hM hd hx hA hD
  hd'.not_mem_pend_nodes hA'

end LeanObjectModel
