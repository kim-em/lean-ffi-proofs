/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelRecord
public import LeanObjectModel.RelyPublish

/-!
# The call's deletion along interleaved runs: the first results (DEL-INTERLEAVED)

Not trusted (docs/TRUST.md, *Not trusted*): lemmas over the merged
definitions, no definition of a step or a run changed.

- **The record's invariant at the starts a run takes** (`SeqRD.recordJ_at`):
  `SeqRD.recordJ` asks the global invariant and the deletions' shape at
  every cut from which an `OwnDelStart` could leave; `SeqRD.recordJ_at` asks
  them only at the pre-state of each split start the run takes, so a run
  that finishes a deletion and opens another release owes nothing more
  until it splits again. It generalizes `SeqRD.recordJ`
  (`SeqRD.recordJ_at_premise`, `SeqRD.recordJ_of_at`).
- **The child `finalMT` pushes** (`DisciplineS.finalMT_child`): under the
  discipline, a child of the active object at its slot, at count `-1`,
  has no thread's reference (`held = 0`) and every ledger entry about it
  is a `stale` one, which is what `GlobalCount` asks of it on the deletion
  list. The slot's edge is one reference (`GState.DelShape.owning`), the
  count equation at `-1` leaves room for no other: a pending acquisition
  has a lender (a parked reference, or an owning edge from off the
  deletion list, `GState.PendingWF.acquire_of_pending`), an attributed
  increment one too (`PendingEdgesWF.edgeLender`), and nothing at `-1`
  undercounts (`GState.LedgerWF.bound`). Unmarked, it has no `stale` slot
  either: it is then a visible root (`DisciplineB.noStale`).
- **The head of the worklist is packable** under the address bound
  (`RunState.Laid.packable_head`): the address-bound question
  (DROPFREES-HIADDR) is the one premise.
- **What the deletion frees** (`DelKind`): a model restriction, not a fact
  derived. The pinned runtime pushes any child (`dec`, object.cpp:340-352)
  and `lean_del_core_other` dispatches tasks (`deactivate_task`), promises
  (`deactivate_promise`) and externals (the class's finalizer,
  object.cpp:417-425). External objects and promises are outside this
  plan's milestones (PLAN.md, the heap model); `OpaqueKind` has no promise
  case, so promises are excluded by the heap model's shape. Tasks are a
  temporary restriction of today's split model, owned by DEL-TASK, whose
  exit is a `DelKind` admitting tasks with these results restated or
  embedded over it (`DelKind.not_task`, `DelKind.not_external`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The record's invariant at the starts a run takes -/

section Seq

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **The call's own edge keeps `RecordJ`**, given the global invariant
and the deletions' shape where the edge itself starts the deletion
(`RecordJ.own` asks them for any start from its pre-state). -/
theorem RecordJ.own_at {W : List Nat} {φ φ₁ : PhaseRD} {c p : Nat → Nat} {s s₁ : RunState}
    (step : OwnE_RD A Ψ Q₀ Q tid hf W φ c p s s₁ φ₁) (hJ : RecordJ tid φ s.g)
    (hstart : ∀ a, OwnDelStart A tid a c p s s₁ → s.g.Inv ∧ s.g.DelShape) :
    RecordJ tid φ₁ s₁.g := by
  intro a i e
  rcases step with ⟨ψ, ψ₁, -, rfl, -⟩ | ⟨b, rcT, t, -, rfl, hs⟩ |
      ⟨b, j, act, rfl, rfl, -, -, hl⟩ | ⟨b, j, -, rfl, -⟩
  · cases e
  · cases e
    obtain ⟨hinv, hsh⟩ := hstart _ hs
    obtain ⟨hinv₁, hsh₁⟩ := hs.invShape hinv hsh
    exact ⟨hinv₁, hsh₁, hs.recordOKAt⟩
  · cases e
    obtain ⟨hinv, hsh, -, -⟩ := hJ _ _ rfl
    obtain ⟨hinv₁, hsh₁⟩ := hl.invShape hinv hsh
    exact ⟨hinv₁, hsh₁, hl.recordOKAt⟩
  · cases e

/-- **The call's open child release along an interleaved run, at the
starts it takes** (DEL-INTERLEAVED; not trusted): along a `SeqRD` run,
`RecordJ` holds where the run ends, given it where the run starts and the
global invariant and the deletions' shape at the pre-state of each own
edge of the run that is a split start (`OwnDelStart`), the edge named by
its place in the trace. -/
theorem SeqRD.recordJ_at {W : List Nat} {φ φₑ : PhaseRD} {s : RunState} {tr : List RunStep}
    (h : SeqRD A Ψ Q₀ Q P tid hf W φ s tr φₑ) (hJ : RecordJ tid φ s.g)
    (hstart : ∀ (pre post : List RunStep) (a : Nat) (c p : Nat → Nat) (u₁ : RunState),
      tr = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnDelStart A tid a c p (RunStep.last s pre) u₁ →
      (RunStep.last s pre).g.Inv ∧ (RunStep.last s pre).g.DelShape) :
    RecordJ tid φₑ (RunStep.last s tr).g := by
  induction h with
  | done => exact hJ
  | @own W φ φ₁ φₑ c p s s₁ tr step _ _ _ _ ih =>
    exact ih (RecordJ.own_at step hJ fun a hs => hstart [] tr a c p s₁ rfl hs)
      fun pre post a c' p' u₁ e hs =>
        hstart (⟨true, c, p, s₁⟩ :: pre) post a c' p' u₁ (by rw [e, List.cons_append]) hs
  | @env W φ φ₁ φₑ c p s s₁ tr step frame _ ih =>
    exact ih (RecordJ.env step frame hJ)
      fun pre post a c' p' u₁ e hs =>
        hstart (⟨false, c, p, s₁⟩ :: pre) post a c' p' u₁ (by rw [e, List.cons_append]) hs

/-- A cut of a trace is one of its states. -/
theorem RunStep.last_mem_cuts (s : RunState) (pre rest : List RunStep) :
    RunStep.last s pre ∈ s :: (pre ++ rest).map RunStep.post := by
  induction pre generalizing s with
  | nil => exact List.mem_cons_self
  | cons st pre ih =>
    exact List.mem_cons_of_mem _ (ih st.post)

/-- **`SeqRD.recordJ`'s premise gives `SeqRD.recordJ_at`'s**: a premise at
every cut and every start from it covers the starts the run takes. -/
theorem SeqRD.recordJ_at_premise {s : RunState} {tr : List RunStep}
    (hstart : ∀ u ∈ s :: tr.map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape) :
    ∀ (pre post : List RunStep) (a : Nat) (c p : Nat → Nat) (u₁ : RunState),
      tr = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnDelStart A tid a c p (RunStep.last s pre) u₁ →
      (RunStep.last s pre).g.Inv ∧ (RunStep.last s pre).g.DelShape := by
  intro pre post a c p u₁ e hs
  subst e
  exact hstart _ (RunStep.last_mem_cuts s pre _) a c p u₁ hs

/-- **`SeqRD.recordJ` from `SeqRD.recordJ_at`**: its statement, through
the edge-local form (`SeqRD.recordJ_at_premise`). -/
theorem SeqRD.recordJ_of_at {W : List Nat} {φ φₑ : PhaseRD} {s : RunState} {tr : List RunStep}
    (h : SeqRD A Ψ Q₀ Q P tid hf W φ s tr φₑ) (hJ : RecordJ tid φ s.g)
    (hstart : ∀ u ∈ s :: tr.map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape) :
    RecordJ tid φₑ (RunStep.last s tr).g :=
  h.recordJ_at hJ (SeqRD.recordJ_at_premise hstart)

end Seq

/-! ## The child `finalMT` pushes -/

/-- A sum over a duplicate-free list is below another, pointwise below,
by one for each member of a duplicate-free sublist where it is strictly
below. -/
theorem sum_map_add_length_le {S Y : List Nat} {f g : Nat → Nat} (hS : S.Nodup) (hY : Y.Nodup)
    (hYS : ∀ y ∈ Y, y ∈ S) (hle : ∀ b ∈ S, f b ≤ g b) (hlt : ∀ y ∈ Y, f y < g y) :
    (S.map f).sum + Y.length ≤ (S.map g).sum := by
  induction S generalizing Y with
  | nil =>
    cases Y with
    | nil => simp
    | cons y Y => have := hYS y List.mem_cons_self; simp at this
  | cons b S ih =>
    simp only [List.map_cons, List.sum_cons]
    have hbS : b ∉ S := (List.nodup_cons.mp hS).1
    have hS' : S.Nodup := (List.nodup_cons.mp hS).2
    have hb := hle b List.mem_cons_self
    have hle' : ∀ c ∈ S, f c ≤ g c := fun c hc => hle c (List.mem_cons_of_mem _ hc)
    by_cases hbY : b ∈ Y
    · have h1 := hlt b hbY
      have := ih hS' (hY.erase b) (fun y hy => by
          rw [hY.mem_erase_iff] at hy
          rcases List.mem_cons.mp (hYS y hy.2) with e | h
          · exact absurd e hy.1
          · exact h) hle' (fun y hy => hlt y (List.mem_of_mem_erase hy))
      rw [List.length_erase_of_mem hbY] at this
      have := List.length_pos_of_mem hbY
      omega
    · have := ih hS' hY (fun y hy => by
          rcases List.mem_cons.mp (hYS y hy) with e | h
          · subst e; exact absurd hy hbY
          · exact h) hle' hlt
      omega

section Count

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

/-- **One edge to `a` beyond the ledger's for each source with one**: in
the global count, with each attributed pending increment within its
edge's slots, the edges to `a` cover every `stale` entry and attributed
pending increment about `a`, and exceed them by the number of distinct
objects with more slots to `a` than their own entries discount
(`GlobalCount.margin` at no distinguished set, for any number of such
objects). -/
theorem GlobalCount.margin_sources (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S)
    (hpend : ∀ r a, 0 < L.count (.edgeInc r a) → ∃ o, H r = some o ∧
      L.count (.stale r a) + L.count (.edgeInc r a) ≤ o.2.refs.count a)
    {a : Nat} {Y : List Nat} (hY : Y.Nodup)
    (hlt : ∀ y ∈ Y, ∃ oy, H y = some oy ∧
      L.count (.stale y a) + L.count (.edgeInc y a) < oy.2.refs.count a) :
    staleTo L a + edgeIncTo L a + Y.length ≤ edgesFrom H S a := by
  have hL := h.edgeAsStale hpend
  let L' := L.map InFlight.edgeAsStale
  let T := L'.filter fun x => decide (x.target = a) && x.src.isSome
  have hst := hL.stale_le
  have hTp : ∀ x ∈ T, x.target = a ∧ x.src.isSome := fun x hx => by
    have := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hcT : ∀ c, T.count (.stale c a) = L'.count (.stale c a) := fun c => by
    simp only [T]
    simp [InFlight.target, InFlight.src]
  have hT : ∀ x ∈ T, x.target = a → ∃ c ∈ S, x = .stale c a := fun x hx _ => by
    obtain ⟨h1, h2⟩ := hTp x hx
    obtain ⟨c, rfl⟩ := InFlight.eq_stale h1 h2
    exact ⟨c, stale_mem_support hS (fun src => hst src a) (List.mem_filter.mp hx).1, rfl⟩
  have hl := ledgerAt_stale hS.1 hT
  rw [ledgerAt_of_stale hTp] at hl
  have hsum : ((S.map fun c => T.count (.stale c a)).sum : Nat) + Y.length ≤ edgesFrom H S a := by
    unfold edgesFrom
    refine sum_map_add_length_le hS.1 hY (fun y hy => ?_) (fun c _ => (hcT c).symm ▸ hst c a)
      (fun y hy => ?_)
    · obtain ⟨oy, hy', -⟩ := hlt y hy
      exact hS.2 y (by rw [hy']; rfl)
    · obtain ⟨oy, hy', hlt'⟩ := hlt y hy
      show T.count (.stale y a) < ((H y).map fun o => o.2.refs.count a).getD 0
      rw [hcT, show L'.count (.stale y a) = L.count (.stale y a) + L.count (.edgeInc y a) from
        count_map_edgeAsStale L y a, hy']
      exact hlt'
  have : staleTo L' a = T.length := rfl
  have e : staleTo L' a = staleTo L a + edgeIncTo L a := staleTo_map_edgeAsStale L a
  omega

end Count

/-- **The child `finalMT` pushes is unreferenced but by the deletion**
(DEL-INTERLEAVED; not trusted): under the discipline, the child `w` at
the active object `a`'s slot `k`, at count `-1`, has no thread's
reference and every ledger entry about it is a `stale` one: `finalMT`'s
premises `s.held w = 0` and `∀ x ∈ s.L, x.target = w → x.src.isSome`.
The count equation at `-1` is one reference, and the slot's edge is one
(`GState.DelShape.owning`; no attributed increment from `a`, which is
being deleted, `PendingEdgesWF.edge_le`). A pending acquisition of `w`
takes a reference the threads hold (`committed`), and its lender is a
parked reference to `w` or an owning edge to `w` from off the deletion
list (`GState.PendingWF.acquire_of_pending`, `Lender.OK`), so a second
reference; an attributed increment's lender is an owning edge from its
writer's destination or copy's source, off the deletion list
(`PendingEdgesWF.edgeLender`), a second edge; a positive entry is a
second reference; nothing about `w` undercounts at `-1`
(`GState.LedgerWF.bound`), and no reset is of weight 0
(`GState.LedgerWF.resetNonzero`). -/
theorem DisciplineS.finalMT_unref {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {s : RunState} (hd : DisciplineS Q P hf W s) {i a k w : Nat} {r : DelRun} {o ow : Obj}
    (hr : s.g.dels[i]? = some r) (ha : r.active = some (a, k)) (ho : s.g.V.heap a = some o)
    (hw : (delRefs o.2)[k]? = some w) (hwo : s.g.V.heap w = some ow) (h1 : ow.1.rc = -1) :
    s.g.held w = 0 ∧ ∀ x ∈ s.g.L, x.target = w → x.src.isSome := by
  have hG := hd.inv.1
  have hsh := hd.deletions
  have hpe : ∀ r b, 0 < s.g.L.count (.edgeInc r b) → ∃ o, s.g.V.heap r = some o ∧
      s.g.L.count (.stale r b) + s.g.L.count (.edgeInc r b) ≤ o.2.refs.count b :=
    fun r b hp => (hd.pendingEdge.edge_le r b hp).2.2.2
  have haD : a ∈ s.g.D := hsh.active_mem hr ha
  have hlt := hsh.owning hr ha ho hw
  have hwD : w ∉ s.g.D := (hG.owning_live ho hlt).2
  have hea : s.g.L.count (.edgeInc a w) = 0 := by
    rcases Nat.eq_zero_or_pos (s.g.L.count (.edgeInc a w)) with h | h
    · exact h
    · exact absurd haD (hd.pendingEdge.edge_le a w h).1
  have hoa : s.g.OwnsEdge a w := by
    unfold GState.OwnsEdge; exact ⟨o, ho, by omega⟩
  -- the count equation at `w`, by entry kind
  obtain ⟨S, hS, -⟩ := id hG
  have hc := hG.count_eq hS hwo hwD (show rawCount ow.1.rc = some 1 by rw [h1]; decide)
  rw [ledgerAt_eq_counts] at hc
  unfold acquiring at hc
  -- one edge beyond the ledger's for each owning source
  have hm : ∀ Y : List Nat, Y.Nodup → (∀ y ∈ Y, s.g.OwnsEdge y w) →
      staleTo s.g.L w + edgeIncTo s.g.L w + Y.length ≤ edgesFrom s.g.V.heap S w :=
    fun Y hY hYo => hG.margin_sources hS hpe hY hYo
  have hm1 : staleTo s.g.L w + edgeIncTo s.g.L w + 1 ≤ edgesFrom s.g.V.heap S w :=
    hm [a] (by simp) (fun y hy => by
    rw [List.mem_singleton] at hy; subst hy; exact hoa)
  -- nothing about `w` undercounts at `-1`
  have hU : ¬ Undercounts s.g.L w := fun hU => by
    have hb := hd.ledgerWF.bound w ow hwo hU
    have : Layout.rcStickyDrop < -1 := by decide
    rw [h1] at hb
    omega
  have hsk : s.g.L.count (.skippedInc w) = 0 := List.count_eq_zero.mpr fun hx => hU (.inl hx)
  have hrd : resetDown s.g.L w = 0 := resetDown_eq_zero fun d hx =>
    Classical.byContradiction fun hneg => hU (.inr ⟨d, by omega, hx⟩)
  have hcm := hd.committed w
  -- a second owning source contradicts the count
  have hsec : ∀ y, y ∉ s.g.D → s.g.OwnsEdge y w → False := fun y hyD hy => by
    have hya : y ≠ a := fun e => hyD (e ▸ haD)
    have := hm [a, y] (by simp [Ne.symm hya]) (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hoa
      · exact hy)
    simp only [List.length_cons, List.length_nil] at this
    omega
  -- no pending acquisition of `w`
  have hinc : s.g.L.count (.incPending w) = 0 := by
    rcases Nat.eq_zero_or_pos (s.g.L.count (.incPending w)) with h0 | hp
    · exact h0
    exfalso
    -- the threads' references are the pending acquisitions alone: none parked
    have hph : s.g.pendHeld w = 0 := by omega
    rcases hd.pendWF.acquire_of_pending hp with ⟨n, l, hl⟩ | ⟨y, l, hl, hs⟩
    · have hok := (hd.pendWF.lender _ hl).2.1
      cases l with
      | parked q =>
        have e : q = w := hok
        subst e
        have := PendingOp.parked_le_pendHeld hl q
        simp only [PendingOp.parked, Lender.parkedAt, ite_true] at this
        omega
      | slot chain =>
        obtain ⟨-, hnd, -, src, hlast, hown⟩ := hok
        exact hsec src (hnd src (List.mem_of_getLast? hlast)) hown
      | persistent chain =>
        obtain ⟨⟨-, hnd, -, src, hlast, hown⟩, -⟩ := hok
        exact hsec src (hnd src (List.mem_of_getLast? hlast)) hown
    · have := PendingOp.parked_le_pendHeld hl w
      simp only [PendingOp.parked, hs, and_self, not_false_eq_true, ↓reduceIte, reduceCtorEq] at this
      omega
  -- no attributed increment to `w`
  have hedge : ∀ r, s.g.L.count (.edgeInc r w) = 0 := fun r => by
    rcases Nat.eq_zero_or_pos (s.g.L.count (.edgeInc r w)) with h0 | hp
    · exact h0
    exfalso
    obtain ⟨wr, hwr, y, hy, hown⟩ := hd.pendingEdge.edgeLender hp
    have hyD : y ∉ s.g.D := by
      rcases hy with rfl | hcp
      · exact (hd.pendingEdge.wf wr hwr).notD
      · have hn : y ∈ wr.nodes := by
          unfold EdgeWriter.nodes; rw [hcp]; exact List.mem_singleton_self _
        exact (hd.pendWF.lender _ (GState.writer_mem hwr) y hn).1
    exact hsec y hyD hown
  -- what is left: no reference held, no positive entry
  have hheld : s.g.held w = 0 := by omega
  refine ⟨hheld, fun x hx ht => ?_⟩
  have hpos : ∀ n, 0 < n → n ≤ s.g.L.count (.decPending w) + s.g.L.count (.skippedDrop w) +
      s.g.L.count (.ghost w) + resetUp s.g.L w → False := fun n hn hle => by omega
  cases x with
  | stale y b => rfl
  | edgeInc r b =>
    simp only [InFlight.target] at ht; subst b
    exact absurd (List.count_pos_iff.mpr hx) (by rw [hedge r]; exact Nat.lt_irrefl 0)
  | incPending b =>
    simp only [InFlight.target] at ht; subst b
    exact absurd (List.count_pos_iff.mpr hx) (by rw [hinc]; exact Nat.lt_irrefl 0)
  | skippedInc b =>
    simp only [InFlight.target] at ht; subst b
    exact absurd (List.count_pos_iff.mpr hx) (by rw [hsk]; exact Nat.lt_irrefl 0)
  | decPending b =>
    simp only [InFlight.target] at ht; subst b
    exact (hpos 1 (by omega) (by have := List.count_pos_iff.mpr hx; omega)).elim
  | skippedDrop b =>
    simp only [InFlight.target] at ht; subst b
    exact (hpos 1 (by omega) (by have := List.count_pos_iff.mpr hx; omega)).elim
  | ghost b =>
    simp only [InFlight.target] at ht; subst b
    exact (hpos 1 (by omega) (by have := List.count_pos_iff.mpr hx; omega)).elim
  | reset b d =>
    simp only [InFlight.target] at ht; subst b
    by_cases hd0 : 0 < d
    · exact (hpos d.toNat (by omega) (by have := resetUp_ge_of_mem hx; omega)).elim
    · by_cases hdn : d < 0
      · exact (hU (.inr ⟨d, hdn, hx⟩)).elim
      · exact (hd.ledgerWF.resetNonzero w d hx (by omega)).elim

/-- **An unmarked child `finalMT` pushes has no `stale` slot**
(DEL-INTERLEAVED; not trusted): `finalMT`'s premise
`∀ x, s.L.count (.stale w x) = 0`. A shared, unmarked object off the
deletion list is a visible root (`Visible`), and the discipline gives a
visible object no `stale` slot (`DisciplineB.noStale`). Whether the
child is unmarked is the deletion's reach invariant's (shared and
unmarked, from the parked release at the start), not shown here. -/
theorem DisciplineS.finalMT_noStale {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {s : RunState} (hd : DisciplineS Q P hf W s) {w : Nat} {ow : Obj}
    (hwo : s.g.V.heap w = some ow) (h1 : ow.1.rc = -1) (hwD : w ∉ s.g.D)
    (hun : ¬ s.g.Marked w) : ∀ x, s.g.L.count (.stale w x) = 0 := fun x =>
  hd.toB.noStale (.root (.inr ⟨⟨ow, hwo, by rw [h1]; decide, .inr hun⟩, hwD⟩)) x

/-! ## The head of the worklist -/

/-- **The head of a deletion's worklist is packable** under the address
bound (DEL-INTERLEAVED; not trusted): `finalMT`'s and `finalST`'s premise
`Packable (r.todo.head?.getD 0)`. An empty worklist links to `0`; a
queued object is being deleted (`GState.DelShape.perm`), so allocated
(`GlobalCount.deleting_live`), and a laid-out view puts every object's
extent, at least a header, below the profile's top
(`LeanHeap.LaidOff.ok`). The bound `A.top ≤ 2 ^ 48` is the address-bound
question (DROPFREES-HIADDR). -/
theorem RunState.Laid.packable_head {hf : Nat → Nat} {s : RunState} (hl : s.Laid A hf)
    (hA : A.top ≤ 2 ^ 48) (hinv : s.g.Inv) (hsh : s.g.DelShape) {r : DelRun}
    (hr : r ∈ s.g.dels) : Packable (r.todo.head?.getD 0) := by
  cases ht : r.todo with
  | nil => show 0 < 2 ^ 48; decide
  | cons t rest =>
    show t < 2 ^ 48
    have htD : t ∈ s.g.D := hsh.perm.mem_iff.mpr (List.mem_flatMap.mpr
      ⟨r, hr, by simp [DelRun.nodes, ht]⟩)
    obtain ⟨o, ho⟩ := hinv.1.deleting_live htD
    obtain ⟨⟨-, -, hle⟩, h8⟩ := hl.1.ok ho
    omega

/-! ## What the deletion frees: a model restriction -/

/-- **`DelKind` excludes a task** (a temporary restriction of today's
split model, owned by DEL-TASK: `lean_del_core_other` deactivates a task,
object.cpp:417-418, and DEL-TASK's exit is a `DelKind` admitting tasks,
these results restated or embedded over it). -/
theorem DelKind.not_task (size : Nat) (fs : List Nat) : ¬ DelKind (.sealed .task size fs) :=
  fun h => (h size fs).1 rfl

/-- **`DelKind` excludes an external object** (out of scope: PLAN.md, the
heap model; `lean_del_core_other` runs its class's finalizer,
object.cpp:423-425). -/
theorem DelKind.not_external (size : Nat) (fs : List Nat) :
    ¬ DelKind (.sealed .external size fs) :=
  fun h => (h size fs).2 rfl

end LeanObjectModel
