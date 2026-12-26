/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnDel
public import LeanObjectModel.CallGlobal

/-!
# The call's deletion's ledger, against the atomic landing's (OP3-5-DEL)

Not trusted (docs/TRUST.md, *Not trusted*): conclusion shapes and lemmas.
An own-only run of the call's deletion (`OwnDelRunOnly`) leaves the ledger
the start saw with a list of skipped drops appended, up to order, as many
on each object as the atomic landing's deletion of the same objects
records (`deletionSkipped`, `DropSkips`): `OwnDelRunOnly.ledger`. With the
landing's ledger (`OwnRel.final`'s `L`, the start's ledger and a list
`DropSkips` admits) the two are permutations of each other
(`OwnDelRunOnly.ledger_perm`).

The run's ledger invariant (`DelLedgerInv`), beside the run's own
(`DelRunInv`): the ledger is the start's, then skipped drops, then stale
entries of the active object, up to order; on each object as many skipped
drops as the run has dropped references to it from the objects it freed
and the active one's slots before the cursor, when its count at the start
is a raw one no drop moves (`DelSkipAt`), else none; no entry of the
start's names an object freed or queued as its source; every queued
object's count is a tracked one. A drop of a tracked count leaves a
tracked count or frees, and leaves an untracked one as it is
(`decN_tracked`; `decN_untracked`, `CallGlobal.lean`), so a child the
loop drops is tracked now exactly when it was at the start, and the skip
arm's test reads the start's count when it is not.
-/

@[expose] public section

namespace LeanObjectModel

open Classical

variable {A : AddrProfile}

/-! ## Tracked counts under drops -/

/-- A count the runtime tracks (not trusted): single-threaded, or
multi-threaded above `LEAN_RC_STICKY_DROP` (`RcKind.logical`). -/
def RcTracked (rc : Int) : Prop := (rcKind rc).logical.isSome

theorem rcTracked_iff (rc : Int) :
    RcTracked rc ↔ 0 < rc ∨ (Layout.rcStickyDrop < rc ∧ rc < 0) := by
  unfold RcTracked rcKind
  repeat' split
  all_goals (simp [RcKind.logical] <;> omega)

/-- An untracked count is one with no logical value, as `decN_untracked`
(`CallGlobal.lean`) takes it. -/
theorem not_rcTracked_iff {rc : Int} : ¬ RcTracked rc ↔ (rcKind rc).logical = none :=
  Option.not_isSome_iff_eq_none

/-- A drop of a tracked count leaves a tracked one, or frees. -/
theorem decRef_tracked {rc rc' : Int} (h : RcTracked rc) (h' : decRef rc = some rc') :
    RcTracked rc' := by
  rw [rcTracked_iff] at h ⊢
  have : Layout.rcStickyDrop < 0 := by decide
  unfold decRef decRefCold at h'
  repeat' split at h'
  all_goals (try cases h')
  all_goals omega

/-- Drops of a tracked count leave a tracked one, or free. -/
theorem decN_tracked {rc : Int} (h : RcTracked rc) :
    ∀ {k : Nat} {rc' : Int}, decN rc k = some rc' → RcTracked rc'
  | 0, _, e => by cases e; exact h
  | k + 1, rc', e => by
    simp only [decN] at e
    cases hk : decN rc k with
    | none => rw [hk] at e; cases e
    | some x => rw [hk] at e; exact decRef_tracked (decN_tracked h hk) e

/-! ## The ledger invariant -/

/-- **An object whose drops the deletion records as skipped** (not
trusted): at the start, at a raw count no drop moves (`deletionSkipped`'s
condition but the freed objects). -/
def DelSkipAt (H₀ : LeanHeap) (c : Nat) : Prop :=
  ∃ o₀, H₀ c = some o₀ ∧ (rawCount o₀.1.rc).isSome ∧ ¬ RcTracked o₀.1.rc

/-- **The references a run has dropped to `c` from objects** (not
trusted): one per reference from an object it freed, one per slot of the
active object before the cursor (`DelRun.dropped` less the root's). -/
def DelRun.seen (H₀ : LeanHeap) (Fd : List Nat) (r : DelRun) (c : Nat) : Nat :=
  edgesFrom H₀ Fd c +
    match r.active with
    | some (b, k) => ((H₀ b).map fun o => ((delRefs o.2).take k).count c).getD 0
    | none => 0

theorem DelRun.dropped_eq (H₀ : LeanHeap) (a : Nat) (Fd : List Nat) (r : DelRun) (c : Nat) :
    r.dropped H₀ a Fd c = r.seen H₀ Fd c + if c = a then 1 else 0 := rfl

/-- **The run's ledger against the start's** (not trusted), beside
`DelRunInv H₀ a g Fd r`: the ledger is the start's `L₀`, skipped drops
`K` and the active object's stale entries `St`, up to order; `K` holds, on
each object, the references the run has dropped to it when its start
count is skipped (`DelSkipAt`), else none; no entry of `L₀` names a freed
or queued object as its source; queued objects are at tracked counts. -/
structure DelLedgerInv (L₀ : List InFlight) (H₀ : LeanHeap) (g : GState) (Fd : List Nat)
    (r : DelRun) : Prop where
  perm : ∃ K St, g.L.Perm (L₀ ++ K ++ St) ∧ (∀ x ∈ K, ∃ c, x = .skippedDrop c) ∧
    (∀ c, K.count (.skippedDrop c) = if DelSkipAt H₀ c then r.seen H₀ Fd c else 0) ∧
    (∀ x ∈ St, ∃ b k w, r.active = some (b, k) ∧ x = .stale b w)
  clean : ∀ x ∈ L₀, ∀ b ∈ Fd ++ r.nodes, x.src ≠ some b
  tracked : ∀ c ∈ r.nodes, ∀ o, g.V.heap c = some o → RcTracked o.1.rc

/-! ## Facts the arms share -/

/-- A child of the active object: tracked now exactly when at the start,
and at its start count when not. -/
theorem DelRunInv.child_tracked {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat}
    {r : DelRun} {L₀ : List InFlight} (hI : DelRunInv H₀ a g Fd r)
    (hJ : DelLedgerInv L₀ H₀ g Fd r) {w : Nat} {ow : Obj} (hw : g.V.heap w = some ow) :
    ∃ o₀, H₀ w = some o₀ ∧ (RcTracked ow.1.rc ↔ RcTracked o₀.1.rc) ∧
      (¬ RcTracked o₀.1.rc → ow.1.rc = o₀.1.rc) := by
  obtain ⟨o₀, h₀, -⟩ := hI.body w ow hw
  refine ⟨o₀, h₀, ?_⟩
  by_cases hn : w ∈ r.nodes
  · have ht := hJ.tracked w hn ow hw
    have ht₀ : RcTracked o₀.1.rc := by
      refine Classical.byContradiction fun hu => ?_
      have := hI.exhausted w o₀ h₀ (.inr hn)
      rw [decN_untracked (not_rcTracked_iff.mp hu)] at this; cases this
    exact ⟨iff_of_true ht ht₀, fun h => absurd ht₀ h⟩
  · have hs := hI.survivor w o₀ ow h₀ hw hn
    by_cases ht₀ : RcTracked o₀.1.rc
    · exact ⟨iff_of_true (decN_tracked ht₀ hs) ht₀, fun h => absurd ht₀ h⟩
    · rw [decN_untracked (not_rcTracked_iff.mp ht₀)] at hs
      have e := (Option.some.inj hs).symm
      exact ⟨by rw [e], fun _ => e⟩

/-- A child at a tracked count now is not skipped. -/
theorem DelRunInv.not_skipAt {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat}
    {r : DelRun} {L₀ : List InFlight} (hI : DelRunInv H₀ a g Fd r)
    (hJ : DelLedgerInv L₀ H₀ g Fd r) {w : Nat} {ow : Obj} (hw : g.V.heap w = some ow)
    (ht : RcTracked ow.1.rc) : ¬ DelSkipAt H₀ w := by
  obtain ⟨o₀, h₀, hiff, -⟩ := hI.child_tracked hJ hw
  rintro ⟨o₀', h₀', -, hu⟩
  rw [h₀] at h₀'; cases h₀'
  exact hu (hiff.mp ht)

/-- A child at an untracked count now is skipped exactly when its count is raw. -/
theorem DelRunInv.skipAt_iff {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat}
    {r : DelRun} {L₀ : List InFlight} (hI : DelRunInv H₀ a g Fd r)
    (hJ : DelLedgerInv L₀ H₀ g Fd r) {w : Nat} {ow : Obj} (hw : g.V.heap w = some ow)
    (hu : ¬ RcTracked ow.1.rc) : DelSkipAt H₀ w ↔ (rawCount ow.1.rc).isSome := by
  obtain ⟨o₀, h₀, hiff, he⟩ := hI.child_tracked hJ hw
  have hu₀ : ¬ RcTracked o₀.1.rc := fun h => hu (hiff.mpr h)
  rw [he hu₀]
  exact ⟨fun ⟨o₀', h₀', hr, _⟩ => by rw [h₀] at h₀'; cases h₀'; exact hr,
    fun hr => ⟨o₀, h₀, hr, hu₀⟩⟩

/-- The active object's body is the start's. -/
theorem DelRunInv.active_refs {H₀ : LeanHeap} {a : Nat} {g : GState} {Fd : List Nat}
    {r : DelRun} (hI : DelRunInv H₀ a g Fd r) {b : Nat} {o : Obj} (hb : g.V.heap b = some o) :
    ∃ o₀, H₀ b = some o₀ ∧ o.2 = o₀.2 := by
  obtain ⟨o₀, h₀, e⟩ := hI.body b o hb
  exact ⟨o₀, h₀, by rw [e]⟩

/-- Advancing the cursor past slot `k`, which names `w`. -/
theorem DelRun.seen_slot {H₀ : LeanHeap} {Fd : List Nat} {r : DelRun} {b k w : Nat} {o₀ : Obj}
    {todo' : List Nat} {rel' : Option (Nat × Nat)} (ha : r.active = some (b, k))
    (hb : H₀ b = some o₀) (hw : (delRefs o₀.2)[k]? = some w) (c : Nat) :
    DelRun.seen H₀ Fd ⟨some (b, k + 1), todo', rel'⟩ c =
      r.seen H₀ Fd c + if c = w then 1 else 0 := by
  simp only [DelRun.seen, ha, hb, Option.map_some, Option.getD_some]
  rw [List.take_add_one, List.count_append, hw]
  simp only [Option.toList_some, List.count_singleton]
  by_cases e : c = w
  · subst e; simp; omega
  · simp [e, Ne.symm e]

/-- The counts of `L` after appending, as `List.count`. -/
theorem perm_of_counts {L L' : List InFlight} (h : ∀ x, L.count x = L'.count x) : L.Perm L' :=
  List.perm_iff_count.mpr h

/-! ## The ledger invariant along the run -/

/-- **The start establishes the ledger invariant** (not trusted). -/
theorem OwnDelStart.ledgerInv {tid a : Nat} {c p : Nat → Nat} {s s₀ : RunState}
    (h : OwnDelStart A tid a c p s s₀) :
    DelLedgerInv s.g.L s.g.V.heap s₀.g [] ⟨some (a, 0), [], none⟩ := by
  have key : ∃ o : Obj, s.g.V.heap a = some o ∧ o.1.rc = -1 ∧ s₀.g.V = s.g.V ∧
      s₀.g.L = s.g.L ∧ ∀ x, s.g.L.count (.stale a x) = 0 := by
    obtain ⟨_, ho, hrc, _, hstep, _, _, _, _, _, _, _⟩ := h
    generalize single a = c₀ at hstep
    cases hstep with
    | start _ _ _ _ _ _ hst _ _ hV _ _ _ _ hL _ _ _ => exact ⟨_, ho, hrc, hV, hL, hst⟩
  obtain ⟨o, ho, hrc, hV, hL, hst⟩ := key
  have hn : (⟨some (a, 0), [], none⟩ : DelRun).nodes = [a] := rfl
  refine ⟨⟨[], [], by rw [hL]; simp, by simp, fun c => ?_, by simp⟩, ?_, ?_⟩
  · simp only [List.count_nil]
    split
    · simp [DelRun.seen, edgesFrom_nil, ho]
    · rfl
  · intro x hx b hb
    simp only [List.nil_append, hn, List.mem_singleton] at hb
    subst hb
    intro e
    cases x with
    | stale src t =>
      simp only [InFlight.src, Option.some.injEq] at e; subst e
      exact absurd (List.count_pos_iff.mpr hx) (by rw [hst]; exact Nat.lt_irrefl 0)
    | _ => simp [InFlight.src] at e
  · intro c hc o' hc'
    simp only [hn, List.mem_singleton] at hc
    subst hc
    rw [hV, ho] at hc'; cases hc'
    rw [rcTracked_iff, hrc]; right; exact ⟨by decide, by decide⟩

/-- A stale entry's source. -/
theorem stale_src_ne {L₀ : List InFlight} {w : Nat} (h : ∀ x, L₀.count (.stale w x) = 0) :
    ∀ x ∈ L₀, x.src ≠ some w := by
  intro x hx e
  cases x with
  | stale src t =>
    simp only [InFlight.src, Option.some.injEq] at e; subst e
    exact absurd (List.count_pos_iff.mpr hx) (by rw [h]; exact Nat.lt_irrefl 0)
  | _ => simp [InFlight.src] at e

/-- A sublist's counts are at most the list's. -/
theorem count_le_of_perm_append {L L₀ M : List InFlight} (h : L.Perm (L₀ ++ M)) (x : InFlight) :
    L₀.count x ≤ L.count x := by
  rw [h.count_eq, List.count_append]; omega

/-- The run's invariant's node list after a slot advance, a push or neither. -/
theorem DelRun.nodes_mk (b k : Nat) (todo : List Nat) (rel : Option (Nat × Nat)) :
    (⟨some (b, k), todo, rel⟩ : DelRun).nodes = b :: todo := rfl

theorem DelRun.nodes_of_active {r : DelRun} {b k : Nat} (ha : r.active = some (b, k)) :
    r.nodes = b :: r.todo := by
  simp [DelRun.nodes, ha]

/-- **A slot step keeps the ledger invariant**: the cursor past `w`, the
ledger gaining `X` (skipped drops of `w`, as many as `w` is skipped) and
the stale entry. -/
theorem DelLedgerInv.slot {H₀ : LeanHeap} {a : Nat} {g g' : GState} {Fd : List Nat}
    {r : DelRun} {L₀ : List InFlight} (hI : DelRunInv H₀ a g Fd r)
    (hJ : DelLedgerInv L₀ H₀ g Fd r) {b k w : Nat} {o : Obj} {todo' : List Nat}
    {X : List InFlight} (ha : r.active = some (b, k)) (hb : g.V.heap b = some o)
    (hk : (delRefs o.2)[k]? = some w)
    (hL₁ : g'.L = g.L ++ X ++ [.stale b w]) (hX : ∀ x ∈ X, x = .skippedDrop w)
    (hXc : X.count (.skippedDrop w) = if DelSkipAt H₀ w then 1 else 0)
    (hcl : ∀ x ∈ L₀, ∀ c ∈ todo', x.src ≠ some c)
    (htr : ∀ c ∈ b :: todo', ∀ o', g'.V.heap c = some o' → RcTracked o'.1.rc) :
    DelLedgerInv L₀ H₀ g' Fd ⟨some (b, k + 1), todo', none⟩ := by
  obtain ⟨K, St, hp, hK, hKc, hSt⟩ := hJ.perm
  obtain ⟨o₀, h₀, eb⟩ := hI.active_refs hb
  rw [eb] at hk
  refine ⟨⟨K ++ X, St ++ [.stale b w], ?_, ?_, fun c => ?_, ?_⟩, fun x hx c hc => ?_, htr⟩
  · rw [hL₁]
    refine perm_of_counts fun x => ?_
    rw [List.count_append, List.count_append, hp.count_eq]
    simp only [List.count_append]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hK x hx
    · exact ⟨w, hX x hx⟩
  · rw [List.count_append, hKc c, DelRun.seen_slot ha h₀ hk c]
    by_cases e : c = w
    · subst e; rw [hXc]; split <;> simp
    · have : X.count (.skippedDrop c) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => e (by cases hX _ hm; rfl)
      rw [this]; simp [e]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨b', k', w', ha', rfl⟩ := hSt x hx
      rw [ha] at ha'; cases ha'
      exact ⟨b, k + 1, w', rfl, rfl⟩
    · simp only [List.mem_singleton] at hx; exact ⟨b, k + 1, w, rfl, hx⟩
  · simp only [DelRun.nodes_mk, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact hJ.clean x hx c (List.mem_append_left _ hc)
    · exact hJ.clean x hx c (List.mem_append_right _ (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self))
    · exact hcl x hx c hc

/-- **What a loop label does to the run, the heap and the ledger** (not
trusted), from `g` to `g'`, with `r` and `r₁` the runs supplied for
before and after (no lookup in `dels`): the facts
`DelLedgerInv.step` consumes, from a step's `DelStepAt` arm
(`OwnDelLoop.ledgerInv`) or from a projection of one. At a slot label
(`plainLive`, `commit`, `skip`, `finalST`, `finalMT`): the active slot's
object and child as read, the run advanced, the heap's count update
(`setRc`, or none) and the ledger's appended stale entry; at `skip`, a
`skippedDrop` row before it exactly when the child's count on `g` has a
raw count (`rawCount`), the label's own count field unused; the child's count is in the label's band at
`plainLive`, `skip` and the claims, and at `commit` only below `-1` (its
lower bound is the run invariant's, `DelRunInv.relOpen`); a claim with no
stale entry sourced at the child. At `check`: `rel` set to `some (t, w)`,
`active`, `todo`, the heap and the ledger kept. At `free`: the end of the slots, the object erased
and its stale entries filtered. At `pop`: the worklist's head. -/
def DelAct.LedgerEffect (act : DelAct) (g g' : GState) (r r₁ : DelRun) : Prop :=
  match act with
  | .plainLive _ _ b k w => ∃ ob ow : Obj, r.active = some (b, k) ∧ g.V.heap b = some ob ∧
      (delRefs ob.2)[k]? = some w ∧ g.V.heap w = some ow ∧ 1 < ow.1.rc ∧
      r₁ = ⟨some (b, k + 1), r.todo, none⟩ ∧ g'.V.heap = g.V.heap.setRc w (ow.1.rc - 1) ∧
      g'.L = g.L ++ [.stale b w]
  | .commit _ t b k w => ∃ ob ow : Obj, r.active = some (b, k) ∧ r.rel = some (t, w) ∧
      g.V.heap b = some ob ∧ (delRefs ob.2)[k]? = some w ∧ g.V.heap w = some ow ∧
      ow.1.rc < -1 ∧ r₁ = ⟨some (b, k + 1), r.todo, none⟩ ∧
      g'.V.heap = g.V.heap.setRc w (ow.1.rc + 1) ∧ g'.L = g.L ++ [.stale b w]
  | .skip _ _ b k w _ => ∃ ob ow : Obj, r.active = some (b, k) ∧ g.V.heap b = some ob ∧
      (delRefs ob.2)[k]? = some w ∧ g.V.heap w = some ow ∧ ow.1.rc ≤ 0 ∧
      (ow.1.rc = 0 ∨ ow.1.rc ≤ Layout.rcStickyDrop) ∧
      r₁ = ⟨some (b, k + 1), r.todo, none⟩ ∧ g'.V.heap = g.V.heap ∧
      g'.L = g.L ++ (if (rawCount ow.1.rc).isSome then [.skippedDrop w] else []) ++ [.stale b w]
  | .finalST _ _ b k w => ∃ ob ow : Obj, r.active = some (b, k) ∧ g.V.heap b = some ob ∧
      (delRefs ob.2)[k]? = some w ∧ g.V.heap w = some ow ∧ ow.1.rc = 1 ∧
      (∀ x, g.L.count (.stale w x) = 0) ∧ r₁ = ⟨some (b, k + 1), w :: r.todo, none⟩ ∧
      g'.V.heap = g.V.heap ∧ g'.L = g.L ++ [.stale b w]
  | .finalMT _ _ b k w => ∃ ob ow : Obj, r.active = some (b, k) ∧ g.V.heap b = some ob ∧
      (delRefs ob.2)[k]? = some w ∧ g.V.heap w = some ow ∧ ow.1.rc = -1 ∧
      (∀ x, g.L.count (.stale w x) = 0) ∧ r₁ = ⟨some (b, k + 1), w :: r.todo, none⟩ ∧
      g'.V.heap = g.V.heap ∧ g'.L = g.L ++ [.stale b w]
  | .check _ t _ _ w _ => r₁ = ⟨r.active, r.todo, some (t, w)⟩ ∧ g'.V.heap = g.V.heap ∧
      g'.L = g.L
  | .free _ _ b => ∃ (k : Nat) (ob : Obj), r.active = some (b, k) ∧ g.V.heap b = some ob ∧
      k = (delRefs ob.2).length ∧ r₁ = ⟨none, r.todo, none⟩ ∧
      g'.V.heap = g.V.heap.erase b ∧ g'.L = g.L.filter (fun x => x.src ≠ some b)
  | .pop _ _ t => ∃ rest, r.active = none ∧ r.todo = t :: rest ∧
      r₁ = ⟨some (t, 0), rest, none⟩ ∧ g'.V.heap = g.V.heap ∧ g'.L = g.L
  | .start .. => False
  | .finish .. => False

/-- **A label's effect keeps the ledger invariant** (not trusted): the
step of `OwnDelLoop.ledgerInv` with the effect (`DelAct.LedgerEffect`) as
its transition premise, given the run invariant and the ledger invariant
before it; the freed objects gain what the label frees. -/
theorem DelLedgerInv.step {L₀ : List InFlight} {H₀ : LeanHeap} {a : Nat}
    {g g' : GState} {Fd : List Nat} {r r₁ : DelRun} {act : DelAct}
    (hI : DelRunInv H₀ a g Fd r) (heff : act.LedgerEffect g g' r r₁)
    (hJ : DelLedgerInv L₀ H₀ g Fd r) :
    DelLedgerInv L₀ H₀ g' (Fd ++ act.freed?.toList) r₁ := by
  obtain ⟨K, St, hp, hK, hKc, hSt⟩ := hJ.perm
  have hclean_push : ∀ {w : Nat}, (∀ x, g.L.count (.stale w x) = 0) →
      ∀ x ∈ L₀, x.src ≠ some w := fun hw =>
    stale_src_ne fun x => Nat.le_zero.mp (hw x ▸ count_le_of_perm_append
      (hp.trans (by rw [List.append_assoc])) _)
  have hclean_todo : ∀ {b k : Nat}, r.active = some (b, k) →
      ∀ x ∈ L₀, ∀ c ∈ r.todo, x.src ≠ some c := fun ha x hx c hc => hJ.clean x hx c
    (List.mem_append_right _ (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_of_mem _ hc))
  cases act with
  | start => exact heff.elim
  | finish => exact heff.elim
  | plainLive i t b k w =>
    obtain ⟨ob, ow, ha, ho, hw, hwo, hgt, rfl, hH, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_none, List.append_nil]
    have hnot := hI.not_skipAt hJ hwo ((rcTracked_iff _).mpr (.inl (by omega)))
    refine hJ.slot hI ha ho hw (X := []) (by rw [hLs]; simp) (fun x hx => by cases hx)
      (by simp [hnot]) (hclean_todo ha) (fun c hc o' hc' => ?_)
    rw [hH, LeanHeap.setRc_apply] at hc'
    split at hc'
    · next e =>
      subst e; rw [hwo] at hc'; simp only [Option.map_some, Option.some.injEq] at hc'; subst hc'
      exact (rcTracked_iff _).mpr (.inl (by simp; omega))
    · exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact hc) o' hc'
  | commit i t b k w =>
    obtain ⟨ob, ow, ha, hrel, ho, hw, hwo, hhi, rfl, hH, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_none, List.append_nil]
    obtain ⟨b', k', ob', ow', ha', hb', hw', hwo', hlo', hhi'⟩ := hI.relOpen _ _ hrel
    rw [hwo] at hwo'; cases hwo'
    have hnot := hI.not_skipAt hJ hwo ((rcTracked_iff _).mpr (.inr ⟨hlo', hhi'⟩))
    refine hJ.slot hI ha ho hw (X := []) (by rw [hLs]; simp) (fun x hx => by cases hx)
      (by simp [hnot]) (hclean_todo ha) (fun c hc o' hc' => ?_)
    rw [hH, LeanHeap.setRc_apply] at hc'
    split at hc'
    · next e =>
      subst e; rw [hwo] at hc'; simp only [Option.map_some, Option.some.injEq] at hc'; subst hc'
      exact (rcTracked_iff _).mpr (.inr ⟨by simp; omega, by simp; omega⟩)
    · exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact hc) o' hc'
  | skip i t b k w rc =>
    obtain ⟨ob, ow, ha, ho, hw, hwo, -, hband, rfl, hH, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_none, List.append_nil]
    have hu : ¬ RcTracked ow.1.rc := by
      rw [rcTracked_iff]; have : Layout.rcStickyDrop < 0 := by decide
      omega
    have hiff := hI.skipAt_iff hJ hwo hu
    refine hJ.slot hI ha ho hw (X := if (rawCount ow.1.rc).isSome then [.skippedDrop w] else [])
      hLs (fun x hx => by split at hx <;> simp_all) ?_ (hclean_todo ha)
      (fun c hc o' hc' => by
        rw [hH] at hc'; exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact hc) o' hc')
    by_cases hraw : (rawCount ow.1.rc).isSome
    · simp [hraw, hiff.mpr hraw]
    · have : ¬ DelSkipAt H₀ w := fun h => hraw (hiff.mp h)
      simp [hraw, this]
  | finalST i t b k w =>
    obtain ⟨ob, ow, ha, ho, hw, hwo, h1, hst, rfl, hH, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_none, List.append_nil]
    have hnot := hI.not_skipAt hJ hwo ((rcTracked_iff _).mpr (.inl (by omega)))
    refine hJ.slot hI ha ho hw (X := []) (by rw [hLs]; simp) (fun x hx => by cases hx)
      (by simp [hnot]) (fun x hx c hc => ?_) (fun c hc o' hc' => ?_)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hclean_push hst x hx
      · exact hclean_todo ha x hx c hc
    · rw [hH] at hc'
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self) o' hc'
      · rcases List.mem_cons.mp hc with rfl | hc
        · rw [hwo] at hc'; cases hc'; exact (rcTracked_iff _).mpr (.inl (by omega))
        · exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_of_mem _ hc) o' hc'
  | finalMT i t b k w =>
    obtain ⟨ob, ow, ha, ho, hw, hwo, h1, hst, rfl, hH, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_none, List.append_nil]
    have hnot := hI.not_skipAt hJ hwo ((rcTracked_iff _).mpr (.inr ⟨by rw [h1]; decide, by omega⟩))
    refine hJ.slot hI ha ho hw (X := []) (by rw [hLs]; simp) (fun x hx => by cases hx)
      (by simp [hnot]) (fun x hx c hc => ?_) (fun c hc o' hc' => ?_)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hclean_push hst x hx
      · exact hclean_todo ha x hx c hc
    · rw [hH] at hc'
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self) o' hc'
      · rcases List.mem_cons.mp hc with rfl | hc
        · rw [hwo] at hc'; cases hc'
          exact (rcTracked_iff _).mpr (.inr ⟨by rw [h1]; decide, by omega⟩)
        · exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_of_mem _ hc) o' hc'
  | check i t b k w rc =>
    obtain ⟨rfl, hH, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_none, List.append_nil]
    have hseen : ∀ c, DelRun.seen H₀ Fd ⟨r.active, r.todo, some (t, w)⟩ c = r.seen H₀ Fd c :=
      fun c => rfl
    exact ⟨⟨K, St, by rw [hLs]; exact hp, hK, fun c => by rw [hseen]; exact hKc c, hSt⟩,
      hJ.clean, fun c hc o' hc' => by rw [hH] at hc'; exact hJ.tracked c hc o' hc'⟩
  | free i t b =>
    obtain ⟨k, o, ha, ho, hk, rfl, hHe, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_some]
    have hH : ∀ x, g'.V.heap x = if x = b then none else g.V.heap x := by
      intro x; rw [hHe]; rfl
    obtain ⟨o₀, h₀, eb⟩ := hI.active_refs ho
    have hbn : b ∈ r.nodes := by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self
    have hfilt : ∀ x ∈ L₀ ++ K, decide (x.src ≠ some b) = true := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simpa using hJ.clean x hx b (List.mem_append_right _ hbn)
      · obtain ⟨c, rfl⟩ := hK x hx; simp [InFlight.src]
    have hfilt' : ∀ x ∈ St, decide (x.src ≠ some b) = false := by
      intro x hx
      obtain ⟨b', k', w', ha', rfl⟩ := hSt x hx
      rw [ha] at ha'; cases ha'; simp [InFlight.src]
    refine ⟨⟨K, [], ?_, hK, fun c => ?_, fun x hx => by cases hx⟩, fun x hx c hc => ?_,
      fun c hc o' hc' => ?_⟩
    · rw [hLs]
      refine (hp.filter _).trans ?_
      rw [List.filter_append, List.filter_eq_self.mpr hfilt, List.filter_eq_nil_iff.mpr
        (fun x hx => by simp [hfilt' x hx])]
    · rw [hKc c]
      congr 1
      simp only [DelRun.seen, ha, h₀, Option.map_some, Option.getD_some, edgesFrom_append,
        edgesFrom_cons, edgesFrom_nil, Nat.add_zero]
      rw [hk, eb, List.take_length, delRefs_count]
    · simp only [DelRun.nodes, Option.map_none, Option.toList_none, List.nil_append,
        List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc | rfl) | hc
      · exact hJ.clean x hx c (List.mem_append_left _ hc)
      · exact hJ.clean x hx c (List.mem_append_right _ hbn)
      · exact hclean_todo ha x hx c hc
    · rw [hH] at hc'
      split at hc'
      · cases hc'
      · simp only [DelRun.nodes, Option.map_none, Option.toList_none, List.nil_append] at hc
        exact hJ.tracked c (by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_of_mem _ hc) o' hc'
  | pop i t' t =>
    obtain ⟨rest, ha, ht, rfl, hH, hLs⟩ := heff
    simp only [DelAct.freed?, Option.toList_none, List.append_nil]
    have hn : (⟨some (t, 0), rest, none⟩ : DelRun).nodes = r.nodes := by
      simp [DelRun.nodes, ha, ht]
    refine ⟨⟨K, St, by rw [hLs]; exact hp, hK, fun c => ?_, fun x hx => ?_⟩,
      by rw [hn]; exact hJ.clean, fun c hc o' hc' => by
        rw [hH] at hc'; exact hJ.tracked c (by rw [← hn]; exact hc) o' hc'⟩
    · rw [hKc c]; cases hh : H₀ t <;> simp [DelRun.seen, ha, hh]
    · obtain ⟨b', k', w', ha', -⟩ := hSt x hx
      rw [ha] at ha'; cases ha'

/-- **A loop step keeps the ledger invariant** (not trusted), beside the
run's (`OwnDelLoop.runInv`). -/
theorem OwnDelLoop.ledgerInv {tid a : Nat} {act : DelAct} {H₀ : LeanHeap} {Fd Fd₁ : List Nat}
    {r r₁ : DelRun} {s s₁ : RunState} {L₀ : List InFlight}
    (h : OwnDelLoop A tid 0 act s s₁) (hI : DelRunInv H₀ a s.g Fd r) (hL : DelLoopNodup H₀ a)
    (hI₁ : DelRunInv H₀ a s₁.g Fd₁ r₁)
    (hFd : Fd₁ = Fd ∨ ∃ b k, act = .free 0 tid b ∧ r.active = some (b, k) ∧ Fd₁ = Fd ++ [b])
    (hJ : DelLedgerInv L₀ H₀ s.g Fd r) : DelLedgerInv L₀ H₀ s₁.g Fd₁ r₁ := by
  obtain ⟨hat, hby, hloop, hstep, -⟩ := h
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  have hlen : 0 < s.g.dels.length := (List.getElem?_eq_some_iff.mp hI.run).1
  have hset : ∀ x : DelRun, s₁.g.dels = s.g.dels.set 0 x → r₁ = x := by
    intro x e; have := hI₁.run; rw [e, List.getElem?_set_self hlen] at this
    exact (Option.some.inj this).symm
  have hnf : (∀ b, act ≠ .free 0 tid b) → Fd₁ = Fd := by
    intro hne
    rcases hFd with e | ⟨b', -, e, -, -⟩
    · exact e
    · exact absurd e (hne b')
  have key : act.LedgerEffect s.g s₁.g r r₁ ∧ Fd₁ = Fd ++ act.freed?.toList := by
    cases hstep with
    | start => simp [DelAct.isLoop] at hloop
    | finish => simp [DelAct.isLoop] at hloop
    | @plainLive _ _ i tid' b k w r' o ow hr ha _ ho hw _ hwo _ hgt hup _ _ hLs hdl _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      obtain ⟨o', ho', hV, -, -⟩ := hup
      rw [hwo] at ho'; cases ho'
      exact ⟨⟨o, ow, ha, ho, hw, hwo, hgt, hset _ hdl, by rw [hV], hLs⟩,
        by rw [hnf (fun _ h => by cases h)]; simp [DelAct.freed?]⟩
    | @finalST _ _ i tid' b k w r' o ow hr ha _ ho hw _ hwo _ h1 _ _ hst _ _ _ hV _ _ _ _ hLs hdl _ _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      exact ⟨⟨o, ow, ha, ho, hw, hwo, h1, hst, hset _ hdl, by rw [hV], hLs⟩,
        by rw [hnf (fun _ h => by cases h)]; simp [DelAct.freed?]⟩
    | @skip _ _ i tid' b k w r' o ow rc hr ha _ ho hw _ hwo _ hle hobs hrc hband hV _ _ _ hLs hdl _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      have er := hobs.eq hwo
      subst er
      exact ⟨⟨o, ow, ha, ho, hw, hwo, hle, hband, hset _ hdl, by rw [hV], hLs⟩,
        by rw [hnf (fun _ h => by cases h)]; simp [DelAct.freed?]⟩
    | @check _ _ i tid' b k w r' o ow rc hr ha _ ho hw _ hwo _ _ hobs hlo hhi _ _ hV _ _ hLs _ hdl _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      exact ⟨⟨hset _ hdl, by rw [hV], hLs⟩, by rw [hnf (fun _ h => by cases h)]; simp [DelAct.freed?]⟩
    | @commit _ _ i tid' b k w r' o ow hr ha hrel ho hw hwo hlo hhi _ _ hup _ _ hLs hdl _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      obtain ⟨o', ho', hV, -, -⟩ := hup
      rw [hwo] at ho'; cases ho'
      exact ⟨⟨o, ow, ha, hrel, ho, hw, hwo, hhi, hset _ hdl, by rw [hV], hLs⟩,
        by rw [hnf (fun _ h => by cases h)]; simp [DelAct.freed?]⟩
    | @finalMT _ _ i tid' b k w r' o ow hr ha _ ho hw _ hwo _ h1 _ _ hst _ _ _ hV _ _ _ _ hLs hdl _ _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      exact ⟨⟨o, ow, ha, ho, hw, hwo, h1, hst, hset _ hdl, by rw [hV], hLs⟩,
        by rw [hnf (fun _ h => by cases h)]; simp [DelAct.freed?]⟩
    | @free _ _ i tid' b k r' o hr ha _ ho hk _ _ _ hfree _ _ hLs hdl _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      have hr₁ := hset _ hdl
      obtain ⟨o₁, n, -, -, hV, -⟩ := hfree
      have hH : ∀ x, s₁.g.V.heap x = if x = b then none else s.g.V.heap x := by
        intro x; rw [hV]; rfl
      have hbn : b ∈ r.nodes := by rw [DelRun.nodes_of_active ha]; exact List.mem_cons_self
      have hF : Fd₁ = Fd ++ [b] := by
        rcases hFd with e | ⟨b', k', e, -, rfl⟩
        · exfalso
          rw [e] at hI₁
          obtain ⟨o₀, h₀, -⟩ := hI.active_refs ho
          have hbF : b ∈ Fd := (hI₁.freedIff b).mpr ⟨by rw [h₀]; rfl, by rw [hH]; simp⟩
          exact (List.nodup_append.mp (hI.nodup hL)).2.2 b hbF b hbn rfl
        · simp only [DelAct.free.injEq] at e; rw [e.2.2]
      exact ⟨⟨k, o, ha, ho, hk, hr₁, by rw [hV]; rfl, hLs⟩, by rw [hF]; rfl⟩
    | @pop _ _ i tid' t r' rest hr ha _ ht _ hV _ _ hLs _ hdl _ _ =>
      simp only [DelAct.idx] at hat; subst hat
      have e := Option.some.inj (hI.run.symm.trans hr); subst e
      exact ⟨⟨rest, ha, ht, hset _ hdl, by rw [hV], hLs⟩, by rw [hnf (fun _ h => by cases h)]; simp [DelAct.freed?]⟩
  rw [key.2]
  exact DelLedgerInv.step hI key.1 hJ

/-- **The ledger invariant along an own-only loop** (not trusted), with the
run's. -/
theorem OwnDelLoopRun.ledgerInv {tid a : Nat} {H₀ : LeanHeap} {s sE : RunState}
    {tr : List (DelAct × RunState)} {L₀ : List InFlight} (h : OwnDelLoopRun A tid s tr sE)
    (hL : DelLoopNodup H₀ a) {Fd : List Nat} {r : DelRun} (hI : DelRunInv H₀ a s.g Fd r)
    (hJ : DelLedgerInv L₀ H₀ s.g Fd r) :
    ∃ Fd' r', DelRunInv H₀ a sE.g Fd' r' ∧ DelLedgerInv L₀ H₀ sE.g Fd' r' := by
  induction h generalizing Fd r with
  | nil => exact ⟨Fd, r, hI, hJ⟩
  | cons hl _ ih =>
    obtain ⟨Fd₁, r₁, hI₁, hFd⟩ := hl.runInv hI hL
    exact ih hI₁ (hl.ledgerInv hI hL hI₁ hFd hJ)

/-- **An own-only run's ledger is the start's and the deletion's skipped
drops** (not trusted): given the deletion `F` the atomic landing's
contract names (`Deletion`, as `OwnRel.final`'s `DecRefCold` gives), the
ledger after the run is the one before it and a list of skipped drops,
`deletionSkipped` of each object, up to order. -/
theorem OwnDelRunOnly.ledger {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    {F : List Nat} {H' : LeanHeap}
    (h : OwnDelRunOnly A tid a s tr sB) (hD : Deletion s.g.V.heap a F H') :
    ∃ K, sB.g.L.Perm (s.g.L ++ K) ∧ (∀ x ∈ K, ∃ c, x = .skippedDrop c) ∧
      ∀ c, K.count (.skippedDrop c) = deletionSkipped s.g.V.heap F c := by
  have hdel := h.deletion hD
  cases h with
  | @run s₀ sE _ _ _ tr' hs hl hf => ?_
  have hL := hD.loopNodup
  obtain ⟨Fd, r, hIE, hJE⟩ := hl.ledgerInv hL hs.runInv hs.ledgerInv
  obtain ⟨hfin, -⟩ := hf
  have key : sE.g.dels[0]? = some ⟨none, [], none⟩ ∧ sB.g.V = sE.g.V ∧ sB.g.L = sE.g.L := by
    generalize (fun _ : Nat => (0 : Nat)) = c₀ at hfin
    cases hfin with
    | finish h0 hV _ _ hL' => exact ⟨h0, hV, hL'⟩
  obtain ⟨h0, hV, hLB⟩ := key
  have hr := hIE.run.symm.trans h0
  cases hr
  obtain ⟨K, St, hp, hK, hKc, hSt⟩ := hJE.perm
  have hSt0 : St = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨_, _, _, ha, -⟩ := hSt x hx; cases ha
  subst hSt0
  have hH := congrArg AllocView.heap hV
  -- the freed objects are `F`, up to order
  have hFd : Fd.Perm F := by
    have hnd : Fd.Nodup := by simpa [DelRun.nodes] using hIE.nodup hL
    refine (List.perm_ext_iff_of_nodup hnd hD.nodup).mpr fun c => ?_
    rw [hIE.freedIff c, hdel.2.1 c, hH]
  refine ⟨K, by rw [hLB]; simpa using hp, hK, fun c => ?_⟩
  rw [hKc c, deletionSkipped_perm hFd.symm]
  simp only [DelRun.seen, Nat.add_zero, deletionSkipped]
  by_cases hs : DelSkipAt s.g.V.heap c
  · obtain ⟨o₀, h₀, hraw, hu⟩ := hs
    have hcF : c ∉ Fd := fun hc => by
      have := hIE.exhausted c o₀ h₀ (.inl hc)
      rw [decN_untracked (not_rcTracked_iff.mp hu)] at this; cases this
    have hlog : (rcKind o₀.1.rc).logical = none := by
      unfold RcTracked at hu; simpa using hu
    simp [h₀, hcF, hraw, hlog, show DelSkipAt s.g.V.heap c from ⟨o₀, h₀, hraw, hu⟩]
  · simp only [hs, ↓reduceIte]
    cases h₀ : s.g.V.heap c with
    | none => rfl
    | some o₀ =>
      simp only [Option.map_some, Option.getD_some]
      split
      · next hc =>
        exact absurd ⟨o₀, h₀, hc.2.1, by unfold RcTracked; simp [hc.2.2]⟩ hs
      · rfl

/-- **The run's ledger and the atomic landing's agree up to order** (not
trusted): against any landing whose ledger is the start's and a list
`DropSkips` admits for the heap the run leaves. -/
theorem OwnDelRunOnly.ledger_perm {tid a : Nat} {s sB : RunState} {tr : List (DelAct × RunState)}
    {F : List Nat} {H' : LeanHeap} {L₂ LA : List InFlight}
    (h : OwnDelRunOnly A tid a s tr sB) (hD : Deletion s.g.V.heap a F H')
    (hA : LA = s.g.L ++ L₂) (hS : DropSkips s.g.V.heap sB.g.V.heap a L₂) : sB.g.L.Perm LA := by
  obtain ⟨K, hp, hK, hKc⟩ := h.ledger hD
  have hdel := (h.deletion hD).1
  rw [hA]
  exact hp.trans ((DropSkips.perm (.inr ⟨F, hdel, hK, hKc⟩) hS).append_left _)

/-- **An own-only run of the call's deletion has the atomic landing's
result** (not trusted): against the call's final landing at the same
state (`OwnRel.final`), the same view, counts held, deletion list,
markings and frame, and the ledger up to order (`DelSameResult`), from the
discipline at the start (`OwnDelRunOnly.frame_disc`, with the ledger from
`OwnDelRunOnly.ledger_perm`). Own-only runs only: a run interleaved with
other threads' `SeqRD` edges against the atomic landing is
DEL-INTERLEAVED's. -/
theorem OwnDelRunOnly.eq_final {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {c p : Nat → Nat} {tid a : Nat} {s sA sB : RunState} {tr : List (DelAct × RunState)}
    (h : OwnDelRunOnly A tid a s tr sB) (hA : OwnRel A tid hf W (.final a) c p s sA)
    (hd : DisciplineS Q P hf W s) : DelSameResult sA sB := by
  refine h.frame_disc hA hd ?_
  obtain ⟨F, H', L₂, hD, hH, hS, hL⟩ : ∃ F H' L₂, Deletion s.g.V.heap a F H' ∧
      sA.g.V.heap = H' ∧ DropSkips s.g.V.heap sA.g.V.heap a L₂ ∧ sA.g.L = s.g.L ++ L₂ := by
    cases hA with
    | @final _ _ _ o L₂ _ obj rc _ cold _ skips L =>
      obtain ⟨o', ho', hm⟩ := cold
      rw [obj] at ho'; cases ho'
      have h1 : decRefCold o.1.rc = none := by rw [rc]; decide
      rw [h1] at hm
      obtain ⟨F, H', hD, hV, -⟩ := hm
      exact ⟨F, H', L₂, hD, by rw [hV], skips, L⟩
  have hB := Deletion.heap_unique hD (h.deletion hD).1
  rw [hH, hB] at hS
  exact h.ledger_perm hD hL hS

end LeanObjectModel
