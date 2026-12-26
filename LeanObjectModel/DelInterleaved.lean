/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelRecord
public import LeanObjectModel.RelyPublish

/-!
# The call's deletion along interleaved runs: the child a push takes (DEL-INTERLEAVED)

Not trusted (docs/TRUST.md, *Not trusted*): lemmas over the merged
definitions, no definition of a step or a run changed. The record's
invariant at the split starts a run takes, `SeqRD.recordJ_at`, is in
LeanObjectModel/DelRecord.lean, beside `SeqRD.recordJ`, which is proved
through it.

- **The child a final drop pushes** (`DisciplineS.final_unref`): under
  the discipline, a child of the active object at its slot, at a count of
  one reference (`-1`, `finalMT`'s, or `1`, `finalST`'s), has no thread's
  reference (`held = 0`) and every ledger entry about it is a `stale`
  one, which is what `GlobalCount` asks of it on the deletion list. The
  slot's edge is one reference (`GState.DelShape.owning`), and the count
  equation leaves room for no other: a pending acquisition has a lender
  (a parked reference, or an owning edge from off the deletion list,
  `GState.PendingWF.acquire_of_pending`), an attributed increment one too
  (`PendingEdgesWF.edgeLender`), each a second owning source
  (`GlobalCount.margin_sources`), and nothing at such a count
  undercounts (`GState.LedgerWF.bound`).
- **Its own slots** (`DisciplineS.finalMT_noStale`): a shared child at
  `-1`, unmarked, has no `stale` slot, being a visible root
  (`DisciplineB.noStale`).
- **The head of the worklist is packable** (`RunState.Laid.packable_head`):
  a queued object is being deleted (the deletions' shape), so allocated
  (the global invariant), and a laid-out view puts its extent below the
  profile's top; the address-bound question (DROPFREES-HIADDR),
  `A.top ≤ 2 ^ 48`, is the premise on the profile.
- **What the deletion frees** (`DelKind`): a model restriction, not a fact
  derived. At the pin, `dec` (object.cpp:340-352) skips a scalar and
  queues a child on its count-1 or exhausting multi-threaded path with no
  test of its kind, and `lean_del_core_other` deactivates a task
  (`deactivate_task`) or a promise (`deactivate_promise`) and runs an
  external object's finalizer (object.cpp:417-425). External objects and
  promises are outside this plan's milestones (PLAN.md, the heap model);
  `OpaqueKind` has no promise case, so promises are excluded by the heap
  model's shape. Tasks are a temporary restriction of today's split
  model, DEL-TASK-DEACTIVATE's: its exit is a deactivation arm or a scope
  statement, after which these results are restated or embedded over it
  (`DelKind.not_task`, `DelKind.not_external`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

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
pending increment about `a`, and exceed them by at least the number of
distinct objects with more slots to `a` than their own entries discount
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

/-- **The child a final drop pushes is unreferenced but by the deletion**
(DEL-INTERLEAVED; not trusted): under the discipline, the child `w` at
the active object `a`'s slot `k`, at a count of one reference
(`rawCount = some 1`: `-1`, `finalMT`'s, or `1`, `finalST`'s), has no
thread's reference and every ledger entry about it is a `stale` one:
`finalMT`'s and `finalST`'s premises `s.held w = 0` and
`∀ x ∈ s.L, x.target = w → x.src.isSome`. The count equation is one
reference, and the slot's edge is one (`GState.DelShape.owning`; no
attributed increment from `a`, which is being deleted,
`PendingEdgesWF.edge_le`). A pending acquisition of `w` takes a
reference the threads hold (`committed`), and its lender is a parked
reference to `w` or an owning edge to `w` from off the deletion list
(`GState.PendingWF.acquire_of_pending`, `Lender.OK`), so a second
reference; an attributed increment's lender is an owning edge from its
writer's destination or copy's source, off the deletion list
(`PendingEdgesWF.edgeLender`), a second edge; a positive entry is a
second reference; nothing about `w` undercounts at such a count
(`GState.LedgerWF.bound`), and no reset is of weight 0
(`GState.LedgerWF.resetNonzero`). -/
theorem DisciplineS.final_unref {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    {s : RunState} (hd : DisciplineS Q P hf W s) {i a k w : Nat} {r : DelRun} {o ow : Obj}
    (hr : s.g.dels[i]? = some r) (ha : r.active = some (a, k)) (ho : s.g.V.heap a = some o)
    (hw : (delRefs o.2)[k]? = some w) (hwo : s.g.V.heap w = some ow)
    (h1 : rawCount ow.1.rc = some 1) :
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
  have hc := hG.count_eq hS hwo hwD h1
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
    have h0 : Layout.rcStickyDrop < -1 := by decide
    have hrc : ow.1.rc = 1 ∨ (ow.1.rc < 0 ∧ Layout.rcStuckSt < ow.1.rc ∧ (-ow.1.rc).toNat = 1) := by
      unfold rawCount at h1
      split at h1
      · next hp => left; simp only [Option.some.injEq] at h1; omega
      · split at h1
        · next hn => right; simp only [Option.some.injEq] at h1; exact ⟨hn.1, hn.2, h1⟩
        · cases h1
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
      | call chain => exact hok.elim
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
unmarked, from the parked release at the start), which the cut invariant
carries along `SeqRD` runs (`RunPublic`, in `PhaseCut`). -/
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
split model, owned by DEL-TASK-DEACTIVATE: `lean_del_core_other`
deactivates a task, object.cpp:417-418. Its exit is a deactivation arm,
with a `DelKind` admitting tasks and these results restated or embedded
over it, or a scope statement keeping tasks excluded). -/
theorem DelKind.not_task (size : Nat) (fs : List Nat) : ¬ DelKind (.sealed .task size fs) :=
  fun h => (h size fs).1 rfl

/-- **`DelKind` excludes an external object** (out of scope: PLAN.md, the
heap model; `lean_del_core_other` runs its class's finalizer,
object.cpp:423-425). -/
theorem DelKind.not_external (size : Nat) (fs : List Nat) :
    ¬ DelKind (.sealed .external size fs) :=
  fun h => (h size fs).2 rfl

end LeanObjectModel
