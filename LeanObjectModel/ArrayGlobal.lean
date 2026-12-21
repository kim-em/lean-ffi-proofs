/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalDomains

/-!
# The array copy's and `lean_ensure_exclusive_array`'s domains over the global invariant

`GlobalDomains.lean` restates the frees', the scalar-array and string
copies' and their `ensure_exclusive`'s domains over `GlobalInv`. This
file restates the remaining milestone 4 domains that assume
`RCSoundMT`, those of `lean_copy_expand_array_nonlinear` and
`lean_ensure_exclusive_array`, the same way, with the contracts
(`CopyExpandArray`, `ArrayEnsureExclusive`) unchanged:

- **The domains** (`CopyArrayPreGlobal`, `ArrayEnsureExclusivePreGlobal`),
  split by path, each asking what that path of the runtime needs. On
  both: `GlobalInv`, the invocation's reference to `a`, `a` an array
  encoded in the bytes (the copy reads its size and elements), the
  copy's size within the checked arithmetic, and no ledger entry from
  `a` (every slot the copy reads is an owning edge, not a `stale` one
  whose target may be gone). The exclusive path (`m_rc == 1`) frees
  `a`'s block alone, so it asks what that free asks, as
  `FreeRightGlobal` does: `StaleOnly` on `a` (which makes it
  `GlobalExclusive`, `CopyArrayPreGlobal.exclusive`) and `a`'s block,
  of its extent, valid and sole; none of the recursive drop's checks on
  what `a` reaches (what `GlobalInv` and the block's validity imply of
  it, its elements live say, still holds). The
  shared path asks each element allocated and not being deleted (it is
  incremented) with a count in `m_rc`'s range and its extent apart from
  every other object, and the drop of `a` within its domain, what that
  drop can free read on the heap after the copy's increments
  (`DropPreGlobalAt`): an element another thread is acquiring, or one
  the copy's increment keeps alive, is no longer one the drop can free,
  so the drop's checks on what it frees are not made of it: no
  `DropLedgerOK` condition on its entries (`GlobalInv` still constrains
  them), no encoding (`DropBodies`; its count's bytes are still asked,
  `DropCounts`), and no `DropBlocks` or `DropBlocksSole` check of its
  blocks (another object's `SoleBlock` can still constrain them). What the drop reaches is still
  constrained as in `DropPreGlobal` (layout, counts in the bytes, and
  `DropPre`'s storage conditions, a survivor's included), so that the
  drop after the increments is in `DropPreGlobal` and the empty-ledger
  domain is within `CopyExpandArrayPre`. `ensure_exclusive`'s domain is
  the scalar array's: at `m_rc == 1` only `StaleOnly` and the count's
  bytes, else the copy's domain at its capacity.
- **The exclusive path** (`m_rc == 1`): the elements move to the fresh
  copy with no count, then the old block is freed. As one step
  (`GlobalCount.moveFresh`): a fresh object without references
  (`GlobalCount.alloc`), the argument's edges copied into it, each left
  in the argument as a `stale` entry (`GlobalCount.copyStale`'s step,
  for every element at once), and the argument, every edge of it `stale`, freed with its
  reference (`GlobalCount.freeDirect`). The ledger is unchanged.
- **The shared path**: the copy's slots are written before their
  increments (PLAN.md: `lean_copy_expand_array` writes a child pointer
  into its fresh result before incrementing the child), each an
  "edge written, awaiting increment" entry, `incPending`
  (`GlobalCount.publishFresh`); the increments then settle them
  (`GlobalCount.commitEach`, one `GlobalCount.commitPending` per
  element, as `IncEach` writes them: an increment that a frozen count
  does not take stays as a `skippedInc` entry, on a count the increments
  leave untracked); and `a` is dropped (`DropPreGlobal.decRef`). The
  drop's domain holds after the increments
  (`DropPreGlobalAt.freshIncEach`, what the drop can free read on the
  heap after the increments, `DropPreGlobalAt`): the fresh copy adds
  nothing the drop can exhaust, and an object the drop can free stays
  encoded across its count's rewrite (`ObjAt.withRc`), the increments'
  other writes apart from it.
- **What is proved**: each call keeps `GlobalInv` as one step (the
  entries it adds to the ledger are `skippedInc` or `skippedDrop` ones,
  none at `m_rc == 1`; which skips they record is not stated, as entries
  that cancel are not told apart by `GlobalInv`), the
  argument's reference consumed and the copy's produced, and its result
  is `GlobalExclusive` after it (`CopyArrayPreGlobal.copy`,
  `ArrayEnsureExclusivePreGlobal.facts`); from a consistent view, an
  `Array` the argument represents the result represents too, read from
  the bytes after the call, when no `stale` source is reachable from the
  argument, and a value a thread still holds after the call at another
  word, whose graph has no `stale` source, is read as before
  (`CopyArrayPreGlobal.valueAt`, `ArrayEnsureExclusivePreGlobal.valueAt`).
- With an empty ledger and nothing being deleted,
  `ArrayEnsureExclusivePreGlobal` implies the old domain on both paths
  (`ArrayEnsureExclusivePreGlobal.toArrayEnsureExclusivePre_nil`: the
  old one asks the copy's domain only at a count other than 1), and the
  copy's domain does on the shared path
  (`CopyArrayPreGlobal.toCopyExpandArrayPre_nil`); not conversely, since
  `RCSoundMT` allows a count above its references and `GlobalInv` does
  not. On the exclusive path the copy's domain gives `OwnsRef` and
  `a`'s block (`CopyArrayPreGlobal.exclusive_nil`), not the rest of
  `CopyExpandArrayPre`'s `DropPre`: `a` packable, and the storage
  conditions of a recursive drop, which that path does not make.

The whole-step facts assume, besides the domain, what a consistent view
has: every object at least a header long (the allocator's fresh block,
apart from every object, is then off every object's address), every
count in `m_rc`'s range (the increments' model is on `Int`), and, on
the shared path only, nothing the argument reaches referring to an
address without an object (`ReachClosed`: the allocator may hand out an
address a `stale` edge still points to). The result's representation also assumes that no
`stale` source is reachable from the argument: on the exclusive path a
`stale` edge back to the argument would put the freed argument in the
result's graph.
-/
@[expose] public section

namespace LeanObjectModel

/-! ## Increments of each reference -/

/-- The heap after `IncEach ws`: each object's count has had one
`lean_inc` per occurrence of its address in `ws`. -/
def LeanHeap.incEach (H : LeanHeap) (ws : List Nat) : LeanHeap := fun c =>
  (H c).map fun o => ({ o.1 with rc := incIter o.1.rc (ws.count c) }, o.2)

section IncEach

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

theorem LeanHeap.incEach_nil (H : LeanHeap) : H.incEach [] = H := funext fun c => by
  simp only [LeanHeap.incEach, List.count_nil, incIter]
  cases H c <;> rfl

theorem LeanHeap.incEach_some {ws : List Nat} {c : Nat} {o' : Obj} (h : H.incEach ws c = some o') :
    ∃ o, H c = some o ∧ o' = ({ o.1 with rc := incIter o.1.rc (ws.count c) }, o.2) := by
  simp only [LeanHeap.incEach] at h
  cases hc : H c with
  | none => rw [hc] at h; cases h
  | some o => rw [hc] at h; cases h; exact ⟨o, rfl, rfl⟩

theorem LeanHeap.incEach_of_some {ws : List Nat} {c : Nat} {o : Obj} (h : H c = some o) :
    H.incEach ws c = some ({ o.1 with rc := incIter o.1.rc (ws.count c) }, o.2) := by
  simp [LeanHeap.incEach, h]

theorem LeanHeap.incEach_none {ws : List Nat} {c : Nat} : H.incEach ws c = none ↔ H c = none := by
  simp only [LeanHeap.incEach]; cases H c <;> simp

/-- The increments change no object's references. -/
theorem LeanHeap.incEach_refs (H : LeanHeap) (ws : List Nat) (c : Nat) :
    ((H.incEach ws c).map fun o => o.2.refs) = (H c).map fun o => o.2.refs := by
  simp only [LeanHeap.incEach]; cases H c <;> rfl

/-- One more increment of `w`, the last. -/
theorem LeanHeap.incEach_cons {w : Nat} {o : Obj} (hw : H w = some o) (ws : List Nat) :
    H.incEach (w :: ws) =
      (H.incEach ws).setRc w (incRefN (incIter o.1.rc (ws.count w)) 1) := funext fun c => by
  by_cases hc : c = w
  · subst hc
    simp [LeanHeap.incEach, LeanHeap.setRc, hw, incIter]
  · simp [LeanHeap.incEach, LeanHeap.setRc, hc, Ne.symm hc]

theorem Reachable.of_incEach {ws : List Nat} {R : Nat → Prop} {c : Nat}
    (h : Reachable (H.incEach ws) R c) : Reachable H R c := by
  induction h with
  | root h => exact .root h
  | edge _ hb hm ih =>
    obtain ⟨o, ho, rfl⟩ := LeanHeap.incEach_some hb
    exact .edge ih ho hm

theorem Reachable.incEach {ws : List Nat} {R : Nat → Prop} {c : Nat} (h : Reachable H R c) :
    Reachable (H.incEach ws) R c := by
  induction h with
  | root h => exact .root h
  | edge _ hb hm ih => exact .edge ih (LeanHeap.incEach_of_some hb) hm

theorem edgesFrom_incEach (H : LeanHeap) (ws R : List Nat) (c : Nat) :
    edgesFrom (H.incEach ws) R c = edgesFrom H R c :=
  edgesFrom_congr (fun b _ => LeanHeap.incEach_refs H ws b) c

theorem LeanHeap.incEach_sameShape (H : LeanHeap) (ws : List Nat) (c : Nat) :
    SameShape H (H.incEach ws) c := by
  unfold SameShape; simp only [LeanHeap.incEach]; cases H c <;> rfl

/-- The logical count does not decrease under increments: a count the
increments leave tracked was tracked before, and no higher. -/
theorem incIter_logical {rc : Int} (hr : RcRange rc) (k : Nat) {n' : Nat}
    (h : (rcKind (incIter rc k)).logical = some n') :
    ∃ n, (rcKind rc).logical = some n ∧ n ≤ n' := by
  obtain ⟨n, hn, e⟩ := (incIter_countStep hr k).1.logical h
  exact ⟨n, hn, by omega⟩

/-- An untracked count stays untracked under increments. -/
theorem incIter_logical_none {rc : Int} (hr : RcRange rc) (k : Nat)
    (h : (rcKind rc).logical = none) : (rcKind (incIter rc k)).logical = none := by
  cases h' : (rcKind (incIter rc k)).logical with
  | none => rfl
  | some n' =>
    obtain ⟨n, hn, -⟩ := incIter_logical hr k h'
    rw [h] at hn; cases hn

/-- A skipped increment leaves an untracked count (a frozen one). -/
theorem incSkipped_logical {rc : Int} (hr : RcRange rc) (h : 0 < incSkipped rc 1) :
    (rcKind (incRefN rc 1)).logical = none := by
  cases h' : (rcKind (incRefN rc 1)).logical with
  | none => rfl
  | some n' =>
    exfalso
    obtain ⟨n, hn, e⟩ := (incRefN_one_countStep hr).1.logical h'
    have h1 := rawCount_of_logical hn
    have h2 := rawCount_of_logical h'
    simp only [incSkipped, h1, h2] at h
    omega

/-- The ledger of the edges a fresh object's references were written
before their increments. -/
theorem ledgerAt_map_incPending (l : List Nat) (c : Nat) :
    ledgerAt (l.map InFlight.incPending) c = -(l.count c : Int) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, ledgerAt_cons, ih, List.count_cons]
    simp only [InFlight.target, InFlight.weight, beq_iff_eq]
    by_cases hb : b = c
    · subst hb; simp; omega
    · simp [hb]

theorem count_map_incPending_stale (l : List Nat) (src c : Nat) :
    (l.map InFlight.incPending).count (.stale src c) = 0 :=
  List.count_eq_zero_of_not_mem fun hm => by
    obtain ⟨b, -, e⟩ := List.mem_map.mp hm; cases e

/-- A pending increment of `a` passes its check and commits, or is
skipped at a frozen count, or writes nothing at an unread one: as the
modelled `lean_inc_ref(a)` (`incRefN rc 1`), its `incPending` entry
replaced by what the count did not take (`skippedInc`). -/
theorem GlobalCount.commitPending {a : Nat} (h : GlobalCount H held (.incPending a :: L) D)
    {o : Obj} (ho : H a = some o) (haD : a ∉ D) (hr : RcRange o.1.rc) :
    GlobalCount (H.setRc a (incRefN o.1.rc 1)) held
      (L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc a)) D := by
  refine h.setRc ho _ (fun c hca => ⟨rfl, ?_⟩) (fun _ m' hm' => ?_) (fun c hc hU => ?_)
    (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_replicate, ledgerAt_cons]
    simp [InFlight.target, Ne.symm hca]
  · obtain ⟨hnone, hsome⟩ := rawCount_incRefN hr 1
    cases hm : rawCount o.1.rc with
    | none => rw [hnone hm] at hm'; cases hm'
    | some m =>
      refine ⟨m, rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hsome m m' hm hm'
      have hk : incSkipped o.1.rc 1 = m + 1 - m' := by simp [incSkipped, hm, hm']
      rw [ledgerAt_append, ledgerAt_replicate, hk, ledgerAt_cons]
      simp only [InFlight.target, InFlight.weight, ite_true]
      push_cast; omega
  · have hca : c ≠ a := fun e => by
      subst e; rcases hc with hc | hc
      · exact haD hc
      · rw [hc] at ho; cases ho
    refine hU.of_ledger rfl (fun x hx hxc => ?_) (fun src => ?_)
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inl (List.mem_cons_of_mem _ hx)
      · rw [List.eq_of_mem_replicate hx] at hxc; exact absurd hxc.symm hca
    · rw [List.count_append, List.count_cons, List.count_replicate]; simp
  · rw [List.count_append, List.count_cons, List.count_replicate]; simp

/-- The pending increments of the references `ws` (`lean_copy_expand_array`'s
`lean_inc` of each element, after the edges were written) all settle,
as `IncEach ws` writes them: the `incPending` entries go, and what the
counts did not take stays as `skippedInc` entries, on counts the
increments leave untracked (frozen). -/
theorem GlobalCount.commitEach {ws : List Nat}
    (hws : ∀ w ∈ ws, w ∉ D ∧ ∃ o, H w = some o ∧ RcRange o.1.rc) :
    ∀ {L : List InFlight}, GlobalCount H held (ws.map .incPending ++ L) D →
      ∃ L₃, (∀ x ∈ L₃, ∃ c o, x = .skippedInc c ∧ H.incEach ws c = some o ∧
          (rcKind o.1.rc).logical = none) ∧
        GlobalCount (H.incEach ws) held (L ++ L₃) D := by
  induction ws with
  | nil => intro L h; exact ⟨[], by simp, by simpa [LeanHeap.incEach_nil] using h⟩
  | cons w ws ih =>
    intro L h
    obtain ⟨hwD, o, hwo, hwr⟩ := hws w List.mem_cons_self
    have h' : GlobalCount H held (ws.map .incPending ++ (.incPending w :: L)) D :=
      h.perm List.perm_middle.symm
    obtain ⟨L₃, hL₃, hG⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx)) h'
    have hw' := LeanHeap.incEach_of_some (ws := ws) hwo
    have hr' : RcRange (incIter o.1.rc (ws.count w)) := (incIter_countStep hwr _).2
    have h₂ := hG.commitPending (L := L ++ L₃) hw' hwD hr'
    rw [← LeanHeap.incEach_cons hwo] at h₂
    refine ⟨L₃ ++ List.replicate (incSkipped (incIter o.1.rc (ws.count w)) 1) (.skippedInc w),
      fun x hx => ?_, by rw [← List.append_assoc]; exact h₂⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, oc, rfl, hoc, hn⟩ := hL₃ x hx
      obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hoc
      refine ⟨c, _, rfl, LeanHeap.incEach_of_some ho₀, ?_⟩
      by_cases hcw : c = w
      · subst hcw; rw [hwo] at ho₀; cases ho₀
        simp only [List.count_cons_self] at hn ⊢
        exact incIter_logical_none hr' 1 hn
      · simp only [List.count_cons, beq_iff_eq, Ne.symm hcw, ite_false, Nat.add_zero]; exact hn
    · rw [List.eq_of_mem_replicate hx]
      refine ⟨w, _, rfl, LeanHeap.incEach_of_some hwo, ?_⟩
      simp only [List.count_cons_self]
      exact incSkipped_logical hr' (by
        rcases Nat.eq_zero_or_pos (incSkipped (incIter o.1.rc (ws.count w)) 1) with h0 | h0
        · rw [h0] at hx; cases hx
        · exact h0)

end IncEach

/-! ## The copy's writes -/

section Writes

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

theorem ObjBody.refs_ctor_nil : (ObjBody.ctor [] []).refs = [] := rfl

/-- A fresh object `o` at `r` (count 1, held by the allocating thread)
whose references are written before their increments
(`lean_copy_expand_array` filling its fresh result from a shared
source): each edge an `incPending` entry, "edge written, awaiting
increment". Its references are to allocated objects not being deleted. -/
theorem GlobalCount.publishFresh (h : GlobalCount H held L D) {r : Nat} (hr : H r = none) (o : Obj)
    (hrc : rawCount o.1.rc = some 1) (hws : ∀ w ∈ o.2.refs, w ∉ D ∧ (H w).isSome) :
    GlobalCount (H.set r o) (fun c => held c + single r c) (o.2.refs.map .incPending ++ L) D := by
  have hnil := ObjBody.refs_ctor_nil
  have h₁ := h.alloc hr (o.1, .ctor [] []) rfl hrc
  have hr₁ : (H.set r (o.1, .ctor [] [])) r = some (o.1, .ctor [] []) := by simp [LeanHeap.set]
  have h₂ := h₁.setBody hr₁ o.2 (held' := fun c => held c + if c = r then 1 else 0)
    (L' := o.2.refs.map .incPending ++ L) (fun c => ?_) (fun c hc _ => ?_) (fun src c => ?_)
  · have e : (H.set r (o.1, .ctor [] [])).set r ((o.1, ObjBody.ctor [] []).1, o.2) = H.set r o :=
      funext fun c => by simp only [LeanHeap.set]; split <;> rfl
    rw [e] at h₂; exact h₂
  · rw [ledgerAt_append, ledgerAt_map_incPending, hnil, List.count_nil]; push_cast; omega
  · have hcn : c ∉ o.2.refs := fun hm => by
      obtain ⟨hcD, hcl⟩ := hws c hm
      rcases hc with hc | hc
      · exact hcD hc
      · have hcr : c ≠ r := fun e => by subst e; rw [hr₁] at hc; cases hc
        simp only [LeanHeap.set, hcr, ite_false] at hc; rw [hc] at hcl; cases hcl
    refine ⟨by rw [hnil, List.count_nil, List.count_eq_zero_of_not_mem hcn], rfl,
      fun x hx hxc => ?_, fun src => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact absurd (by simpa [InFlight.target] using hxc ▸ hw) hcn
      · exact .inl hx
    · rw [List.count_append, count_map_incPending_stale, Nat.zero_add]
  · rw [List.count_append, count_map_incPending_stale, Nat.zero_add]
    exact Nat.le_trans (h₁.stale_le src c)
      (refsCount_set_ge hr₁ (fun c => by simp [ObjBody.refs, ObjBody.fields]) src c)

/-- `lean_copy_expand_array`'s exclusive path as one step: a fresh
object `o` at `r` (count 1) receives the references of the exclusive
object at `a` (count 1, whose one reference the copying thread holds,
every entry about it a `stale` edge and none from it), each copied
without a count (`GlobalCount.copyStale`, the edge left in `a`
`stale`), and `a` is freed by `lean_dealloc` with no count change
(`GlobalCount.freeDirect`): the reference to `a` becomes the one to `r`. -/
theorem GlobalCount.moveFresh (h : GlobalCount H held L D) {a r : Nat} {oa : Obj}
    (ha : H a = some oa) (hrca : oa.1.rc = 1) (hheld : held a = 1) (hL : StaleOnly L a)
    (hns : ∀ x ∈ L, x.src ≠ some a) (hr : H r = none) (o : Obj) (hrc : rawCount o.1.rc = some 1)
    (hrefs : o.2.refs = oa.2.refs) :
    GlobalCount ((H.set r o).erase a) (fun c => held c + single r c - single a c) L D := by
  have har : a ≠ r := fun e => by subst e; rw [ha] at hr; cases hr
  have hst0 : ∀ c, L.count (.stale a c) = 0 := fun c =>
    List.count_eq_zero_of_not_mem fun hm => hns _ hm rfl
  have hnil := ObjBody.refs_ctor_nil
  have h₁ := h.alloc hr (o.1, .ctor [] []) rfl hrc
  have hr₁ : (H.set r (o.1, .ctor [] [])) r = some (o.1, .ctor [] []) := by simp [LeanHeap.set]
  have ha₁ : (H.set r (o.1, .ctor [] [])) a = some oa := by simp [LeanHeap.set, har, ha]
  let L₁ := oa.2.refs.map (InFlight.stale a) ++ L
  have hcnt : ∀ s c, L₁.count (.stale s c) = (if s = a then oa.2.refs.count c else 0) +
      L.count (.stale s c) := fun s c => by
    simp only [L₁, List.count_append, count_map_stale]
  have h₂ := h₁.setBody hr₁ o.2 (held' := fun c => held c + if c = r then 1 else 0) (L' := L₁)
    (fun c => ?_) (fun c _ hU => ?_) (fun s c => ?_)
  · have e : (H.set r (o.1, .ctor [] [])).set r ((o.1, ObjBody.ctor [] []).1, o.2) = H.set r o :=
      funext fun c => by simp only [LeanHeap.set]; split <;> rfl
    rw [e] at h₂
    have ha₂ : (H.set r o) a = some oa := by simp [LeanHeap.set, har, ha]
    have h₃ := h₂.freeDirect ha₂ hrca (by simp [hheld, har])
      (fun x hx hxa => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; rfl
        · exact hL x hx hxa)
      (fun c => by rw [hcnt]; simp [hst0])
    have hf : L₁.filter (fun x => x.src ≠ some a) = L := by
      have h0 : (oa.2.refs.map (InFlight.stale a)).filter (fun x => x.src ≠ some a) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; simp [InFlight.src]
      simp only [L₁, List.filter_append, h0, List.nil_append]
      exact List.filter_eq_self.mpr fun x hx => by simp [hns x hx]
    rw [hf] at h₃; exact h₃
  · simp only [L₁, ledgerAt_append, ledgerAt_map_stale, hrefs, hnil, List.count_nil]; omega
  · have k : oa.2.refs.count c = 0 := by rw [hU.2.2 a oa ha₁, hst0]
    refine ⟨by rw [hrefs, k, hnil, List.count_nil], rfl, fun x hx _ => ?_,
      fun s => by rw [hcnt]; simp [k]⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; exact .inr rfl
    · exact .inl hx
  · rw [hcnt]
    by_cases hs : s = a
    · subst hs
      simp [hst0, LeanHeap.set, har, ha]
    · simp only [hs, ite_false, Nat.zero_add]
      exact Nat.le_trans (h₁.stale_le s c)
        (refsCount_set_ge hr₁ (fun c => by simp [ObjBody.refs, ObjBody.fields]) s c)

end Writes

/-! ## The drop's domain after the copy's increments -/

theorem DropExhausts.of_incEach {H : LeanHeap} {ws : List Nat} {a c : Nat}
    (hrange : ∀ c o, H c = some o → RcRange o.1.rc) (h : DropExhausts (H.incEach ws) a c) :
    DropExhausts H a c := by
  induction h with
  | @mk c oc n R hoc hn hR _ hle ih =>
    obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.incEach_some hoc
    obtain ⟨n₀, hn₀, hle₀⟩ := incIter_logical (hrange c o₀ ho₀) _ hn
    exact .mk R ho₀ hn₀ hR ih (by rw [edgesFrom_incEach] at hle; omega)

/-- What a root reaches in a reach-closed heap is allocated. -/
theorem ReachClosed.live {H : LeanHeap} {a c : Nat} (hcl : ReachClosed H a) (ha : (H a).isSome)
    (h : Reachable H (· = a) c) : (H c).isSome := by
  cases h with
  | root e => subst e; exact ha
  | edge hb hob hm => exact hcl _ _ hb hob _ hm

/-- `DropPreGlobal` with what the drop can free read on the heap `H'`
instead of `V.heap`: the drop that ends a shared copy is made after the
copy's increments (`LeanHeap.incEach`), where an increment of a count
in `m_rc`'s range can only shrink what it can exhaust
(`DropExhausts.of_incEach`; the copy's domain asks its elements' counts
in that range). So the conditions on the objects the drop
can free, its ledger condition (`DropLedgerOK`), their encoding
(`DropBodies`'s, the bytes and objects read in `rd` and `V`, before the
copy) and their blocks (`DropBlocks`'s and `DropBlocksSole`'s), select
those objects by what the drop can exhaust in `H'`. The conditions on
what the drop reaches (`DropLayout`, `DropCounts`, and `DropPre`'s
storage conditions) are as in `DropPreGlobal`. On `V.heap` it is
`DropPreGlobal` (`DropPreGlobalAt.self`). -/
def DropPreGlobalAt (H' : LeanHeap) (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (a : Nat) (V : AllocView) (rd : ByteReader) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own a ∧ DropLedgerOK L H' a ∧
  DropLayout V.heap a ∧ (∀ c o, DropExhausts H' a c → V.heap c = some o → ObjAt rd c o) ∧
  DropCounts rd V.heap a ∧ (∀ c n, DropExhausts H' a c → (c, n) ∈ V.blocks → V.BlockOK (c, n)) ∧
  (∀ c n, DropExhausts H' a c → (c, n) ∈ V.blocks → V.SoleBlock c n) ∧
  ∀ c, Reachable V.heap (· = a) c → ∀ o, V.heap c = some o →
    (rcKind o.1.rc).logical.isSome → AllocBacked V c o ∧ Packable c ∧
      ∀ size fs, o.2 ≠ .sealed .task size fs ∧ o.2 ≠ .sealed .external size fs

theorem DropPreGlobalAt.self {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat}
    {V : AllocView} {rd : ByteReader} :
    DropPreGlobalAt V.heap held own L D a V rd ↔ DropPreGlobal held own L D a V rd := Iff.rfl

theorem DropPreGlobalAt.live {H' : LeanHeap} {held own : Nat → Nat} {L : List InFlight}
    {D : List Nat} {a : Nat} {V : AllocView} {rd : ByteReader}
    (h : DropPreGlobalAt H' held own L D a V rd) : a ∉ D ∧ ∃ o, V.heap a = some o :=
  h.1.1.held_live (Nat.le_trans h.2.2.1 (h.2.1 a))

/-- The empty ledger: with nothing in flight and nothing being deleted,
`DropPreGlobalAt` is within `DropPre`, whatever heap what the drop can
free is read on (`DropPre` reads none). -/
theorem DropPreGlobalAt.toDropPre_nil {H' : LeanHeap} {held own : Nat → Nat} {a : Nat}
    {V : AllocView} {rd : ByteReader} (h : DropPreGlobalAt H' held own [] [] a V rd) :
    DropPre held own a V := by
  obtain ⟨-, o, ho⟩ := h.live
  exact ⟨⟨h.1.1.rcSoundMT_nil, h.2.1, h.2.2.1⟩, by simp [LeanHeap.Live, ho],
    fun c hc o ho hl => let ⟨h1, h2, h3⟩ := h.2.2.2.2.2.2.2.2.2 c hc o ho hl
      ⟨h1, h2, fun sz fs => (h3 sz fs).1⟩⟩

/-- What the drop can free read before increments implies it read after
them: an increment makes no count exhaustible (`DropExhausts.of_incEach`). -/
theorem DropPreGlobal.at_incEach {held own : Nat → Nat} {L : List InFlight} {D : List Nat}
    {a : Nat} {V : AllocView} {rd : ByteReader} (h : DropPreGlobal held own L D a V rd)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc) (ws : List Nat) :
    DropPreGlobalAt (V.heap.incEach ws) held own L D a V rd := by
  obtain ⟨hG, hown, ha, hL, hlay, hbod, hcnt, hblk, hsole, hsto⟩ := h
  exact ⟨hG, hown, ha, fun x hx c hc => hL x hx c (hc.of_incEach hrange), hlay,
    fun c o hc ho => hbod c o (hc.of_incEach hrange) ho, hcnt,
    fun c n hc hb => hblk c n (hc.of_incEach hrange) hb,
    fun c n hc hb => hsole c n (hc.of_incEach hrange) hb, hsto⟩

section Transport

variable {held own held₂ own₂ : Nat → Nat} {L L₂ : List InFlight} {D : List Nat} {a r : Nat}
  {o : Obj} {V V₂ : AllocView} {rd rd₁ rd₂ : ByteReader}

/-- The facts about the heap after a fresh object `o` at `r` (count 1)
whose references `a` reaches, and the increments of its references,
that the drop of `a` reads: the reach from `a` is as before, what its
drop can exhaust after was exhaustible before (an increment can only
shrink it), `r` outside both, and every other object has its old body,
its count incremented. -/
theorem freshIncEach_heap {H : LeanHeap} (hr : H r = none) (hrc : o.1.rc = 1) (har : a ≠ r)
    (hcl : ReachClosed H a) (ha : (H a).isSome) (hws : ∀ w ∈ o.2.refs, Reachable H (· = a) w)
    (hrange : ∀ c o, H c = some o → RcRange o.1.rc) :
    let H₂ := (H.set r o).incEach o.2.refs
    H₂ r = some o ∧
      (∀ c, c ≠ r → H₂ c = H.incEach o.2.refs c) ∧
      (∀ c, Reachable H₂ (· = a) c → c ≠ r ∧ Reachable H (· = a) c) ∧
      (∀ c, DropExhausts H₂ a c → c ≠ r ∧ DropExhausts H a c) ∧
      (∀ c, DropExhausts H₂ a c → DropExhausts (H.incEach o.2.refs) a c) ∧
      (∀ d od, (H.set r o) d = some od → incIter od.1.rc (o.2.refs.count d) ≠ od.1.rc →
        d ≠ r ∧ Reachable H (· = a) d ∧ H d = some od) := by
  intro H₂
  have hcnt : o.2.refs.count r = 0 := List.count_eq_zero_of_not_mem fun hm => by
    have := hcl.live ha (hws r hm); rw [hr] at this; cases this
  have hrange₁ : ∀ c o', (H.set r o) c = some o' → RcRange o'.1.rc := fun c o' hc => by
    by_cases hcr : c = r
    · subst hcr; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
      rw [hrc]; exact ⟨by decide, by decide⟩
    · simp only [LeanHeap.set, hcr, ite_false] at hc; exact hrange c o' hc
  refine ⟨by simp [H₂, LeanHeap.incEach, LeanHeap.set, hcnt, incIter],
    fun c hc => by simp [H₂, LeanHeap.incEach, LeanHeap.set, hc],
    fun c hc => reachable_set_fresh hr har hcl hc.of_incEach,
    fun c hc => dropExhausts_set_fresh hr hrc har hcl (hc.of_incEach hrange₁), fun c hc => ?_,
    fun d od hd hne => ?_⟩
  · -- the heap after the increments, with the fresh object added
    have hH₂ : H₂ = (H.incEach o.2.refs).set r o := funext fun d => by
      by_cases hdr : d = r
      · subst hdr; simp [H₂, LeanHeap.incEach, LeanHeap.set, hcnt, incIter]
      · simp [H₂, LeanHeap.incEach, LeanHeap.set, hdr]
    have hcl' : ReachClosed (H.incEach o.2.refs) a := fun c oc hc hoc x hx => by
      obtain ⟨o₁, ho₁, rfl⟩ := LeanHeap.incEach_some hoc
      have := hcl c o₁ hc.of_incEach ho₁ x hx
      cases hx' : H x with
      | none => rw [hx'] at this; cases this
      | some ox => rw [LeanHeap.incEach_of_some hx']; rfl
    rw [hH₂] at hc
    exact (dropExhausts_set_fresh (by rw [LeanHeap.incEach_none]; exact hr) hrc har hcl' hc).2
  have hpos : 0 < o.2.refs.count d := by
    rcases Nat.eq_zero_or_pos (o.2.refs.count d) with h0 | h0
    · rw [h0] at hne; exact absurd rfl hne
    · exact h0
  have hR := hws d (List.count_pos_iff.mp hpos)
  have hdr : d ≠ r := fun e => by have := hcl.live ha hR; rw [e, hr] at this; cases this
  exact ⟨hdr, hR, by simpa [LeanHeap.set, hdr] using hd⟩

/-- The drop's domain over the global invariant, what it can free read
on the heap after the increments (`DropPreGlobalAt`), is
`DropPreGlobal` after the copy's writes and increments: a fresh object
`o` at `r` (count 1) whose references `a` reaches, then `lean_inc` of
each of its references (`IncEach`), with the invariant after them
given. What the drop can exhaust after the writes and increments it
can exhaust on the heap after the increments alone
(`freshIncEach_heap`), and each such object keeps its encoding, its
count rewritten (`ObjAt.withRc`). Every
object of the heap has an extent of at least a header and a count in
`m_rc`'s range, and nothing `a` reaches refers to an address without an
object. -/
theorem DropPreGlobalAt.freshIncEach {E : RuntimeEnv}
    (h : DropPreGlobalAt (V.heap.incEach o.2.refs) held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc) (hcl : ReachClosed V.heap a)
    (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent) (hrc : o.1.rc = 1)
    (hws : ∀ w ∈ o.2.refs, Reachable V.heap (· = a) w)
    (hinc : IncEach o.2.refs (V.addObj r o) rd₁ V₂ rd₂)
    (hG : GlobalInv V₂ held₂ L₂ D) (hown₂ : ∀ q, own₂ q ≤ held₂ q) (ha₂ : 1 ≤ own₂ a)
    (hL₂ : ∀ x ∈ L₂, x ∈ L ∨ ∃ c oc, x = .skippedInc c ∧ V₂.heap c = some oc ∧
      (rcKind oc.1.rc).logical = none) :
    V.heap r = none ∧ a ≠ r ∧ DropPreGlobal held₂ own₂ L₂ D a V₂ rd₂ := by
  obtain ⟨hn0, -, -, hap, hpap, hbap⟩ := hf
  have hrnone : V.heap r = none := by
    cases hH : V.heap r with
    | none => rfl
    | some o' => have := hap r o' hH; have := hext r o' hH; omega
  obtain ⟨-, oa, hoa⟩ := h.live
  have har : a ≠ r := fun e => by rw [e, hrnone] at hoa; cases hoa
  have hH₂ : V₂.heap = (V.heap.set r o).incEach o.2.refs := by rw [hinc.1]; rfl
  have hB₂ : V₂.blocks = (r, o.extent) :: V.blocks := by rw [hinc.1]; rfl
  have hP₂ : V₂.pending = V.pending := by rw [hinc.1]; rfl
  obtain ⟨hV₂r, hV₂c, hreach₂, hexh₂, hexhI, hchg⟩ :=
    freshIncEach_heap hrnone hrc har hcl (by simp [hoa]) hws hrange
  rw [← hH₂] at hV₂r hV₂c hreach₂ hexh₂
  have hobj₂ : ∀ c o₂, c ≠ r → V₂.heap c = some o₂ → ∃ o₁, V.heap c = some o₁ ∧
      o₂ = ({ o₁.1 with rc := incIter o₁.1.rc (o.2.refs.count c) }, o₁.2) := fun c o₂ hcr hc =>
    LeanHeap.incEach_some (by rw [← hV₂c c hcr]; exact hc)
  have hadd : ∀ c, c ≠ r → (V.addObj r o).heap c = V.heap c := fun c hc => by
    simp [AllocView.addObj, LeanHeap.set, hc]
  obtain ⟨⟨hG₀, hGb⟩, hown, ha, hLok, hlay, hbod, hcnt, hblk, hsole, hsto⟩ := h
  -- an object of the heap is apart from the fresh block
  have hag₁ : ∀ c oc, V.heap c = some oc → Agree rd rd₁ c oc.extent := fun c oc hc y h1 h2 =>
    hw y (by rcases hap c oc hc with h3 | h3 <;> omega)
  -- the increments write the counts of what `a` reaches, which are apart
  have hag₂ : ∀ c oc, Reachable V.heap (· = a) c → V.heap c = some oc → ∀ x, c ≤ x →
      x < c + oc.extent → (incIter oc.1.rc (o.2.refs.count c) ≠ oc.1.rc → c + 4 ≤ x) →
      rd₂ x = rd₁ x := fun c oc hR hoc x h1 h2 h3 => hinc.2.1 x fun d od hd hne => by
    obtain ⟨hdr, hdR, hd'⟩ := hchg d od hd hne
    by_cases hdc : d = c
    · subst hdc; rw [hoc] at hd'; cases hd'; exact .inr (h3 hne)
    · have := hext d od hd'
      rcases (hlay c oc hR hoc).2 d od hdR hd' (Ne.symm hdc) with h4 | h4 <;> omega
  refine ⟨hrnone, har, hG, hown₂, ha₂, fun x hx c hc => ?_, fun c oc hc hoc => ?_,
    fun c oc hc hoc => ?_, fun c oc hc hoc => ?_, fun c n hc hb => ?_, fun c n hc hb => ?_,
    fun c hc oc hoc hl => ?_⟩
  · -- the ledger: the old entries, and skipped increments on untracked counts
    obtain ⟨hcr, hE⟩ := hexh₂ c hc
    rcases hL₂ x hx with hx | ⟨c', oc', rfl, hoc', hn'⟩
    · exact hLok x hx c (by rw [hH₂] at hc; exact hexhI c hc)
    · refine ⟨fun ht => ?_, by simp [InFlight.src]⟩
      simp only [InFlight.target] at ht; subst ht
      cases hc with
      | mk _ hoc hn _ _ _ => rw [hoc'] at hoc; cases hoc; rw [hn'] at hn; cases hn
  · obtain ⟨hcr, hR⟩ := hreach₂ c hc
    obtain ⟨o₁, ho₁, rfl⟩ := hobj₂ c oc hcr hoc
    refine ⟨by rw [Obj.extent_setRc]; exact (hlay c o₁ hR ho₁).1, fun d od hd hod hne => ?_⟩
    obtain ⟨hdr, hdR⟩ := hreach₂ d hd
    obtain ⟨o₁', ho₁', rfl⟩ := hobj₂ d od hdr hod
    simp only [Obj.extent_setRc]; exact (hlay c o₁ hR ho₁).2 d o₁' hdR ho₁' hne
  · -- what the drop can free keeps its encoding, its count rewritten
    obtain ⟨hcr, hE⟩ := hexh₂ c hc
    obtain ⟨o₁, ho₁, rfl⟩ := hobj₂ c oc hcr hoc
    have hR := hE.reachable
    have hoa₁ := (hbod c o₁ (by rw [hH₂] at hc; exact hexhI c hc) ho₁).frame (hag₁ c o₁ ho₁)
    by_cases hch : incIter o₁.1.rc (o.2.refs.count c) = o₁.1.rc
    · rw [hch]
      exact hoa₁.frame fun x h1 h2 => hag₂ c o₁ hR ho₁ x h1 h2 fun hne => absurd hch hne
    · have hr₁ := Obj.rcRange hoa₁.2.1
      have hb := hinc.2.2 c o₁ (by rw [hadd c hcr]; exact ho₁) hch
      obtain ⟨hd₁, b₁⟩ := o₁
      exact hoa₁.withRc (incIter_countStep hr₁ _).2 hb
        fun x h1 h2 => hag₂ c _ hR ho₁ x (by omega) h2 fun _ => h1
  · -- the counts the drop reads
    obtain ⟨hcr, hR⟩ := hreach₂ c hc
    obtain ⟨o₁, ho₁, rfl⟩ := hobj₂ c oc hcr hoc
    by_cases hch : incIter o₁.1.rc (o.2.refs.count c) = o₁.1.rc
    · show BytesAt rd₂ c (rcBytes (incIter o₁.1.rc (o.2.refs.count c)))
      rw [hch]
      have h8 := hext c o₁ ho₁
      refine BytesAt.frame (n := 4) (fun x h1 h2 => hag₂ c o₁ hR ho₁ x h1 (by omega)
        fun hne => absurd hch hne) (Nat.le_refl _) (by rw [rcBytes_length]; omega) ?_
      exact BytesAt.frame (hag₁ c o₁ ho₁) (Nat.le_refl _) (by rw [rcBytes_length]; omega)
        (hcnt c o₁ hR ho₁)
    · exact hinc.2.2 c o₁ (by rw [hadd c hcr]; exact ho₁) hch
  · -- the blocks the drop can free: the old ones, apart from the fresh block
    obtain ⟨hcr, hE⟩ := hexh₂ c hc
    have hb' : (c, n) ∈ V.blocks := by
      rw [hB₂] at hb
      rcases List.mem_cons.mp hb with e | hb
      · cases e; exact absurd rfl hcr
      · exact hb
    obtain ⟨⟨o₁, ho₁, hle₁⟩, hapart, hpend, hok⟩ := hblk c n (by rw [hH₂] at hc; exact hexhI c hc) hb'
    refine ⟨⟨_, by rw [hV₂c c hcr]; exact LeanHeap.incEach_of_some ho₁,
      by rw [Obj.extent_setRc]; exact hle₁⟩, fun d od hd hne => ?_, by rw [hP₂]; exact hpend, hok⟩
    by_cases hdr : d = r
    · subst hdr; rw [hV₂r] at hd; cases hd
      rcases hbap _ hb' with h3 | h3 <;> simp only at h3 ⊢ <;> omega
    · obtain ⟨o₁', ho₁', rfl⟩ := hobj₂ d od hdr hd
      rw [Obj.extent_setRc]; exact hapart d o₁' ho₁' hne
  · obtain ⟨hcr, hE⟩ := hexh₂ c hc
    have hb' : (c, n) ∈ V.blocks := by
      rw [hB₂] at hb
      rcases List.mem_cons.mp hb with e | hb
      · cases e; exact absurd rfl hcr
      · exact hb
    obtain ⟨hs1, hs2⟩ := hsole c n (by rw [hH₂] at hc; exact hexhI c hc) hb'
    refine ⟨fun m hm => ?_, fun b hb₂ hne => ?_⟩
    · rw [hB₂] at hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact absurd rfl hcr
      · exact hs1 m hm
    · rw [hB₂] at hb₂
      rcases List.mem_cons.mp hb₂ with rfl | hb₂
      · rcases hbap _ hb' with h3 | h3 <;> simp only at h3 ⊢ <;> omega
      · exact hs2 b hb₂ hne
  · obtain ⟨hcr, hR⟩ := hreach₂ c hc
    obtain ⟨o₁, ho₁, rfl⟩ := hobj₂ c oc hcr hoc
    have hl₁ : (rcKind o₁.1.rc).logical.isSome := by
      obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hl
      obtain ⟨n, hn, -⟩ := incIter_logical (hrange c o₁ ho₁) _ hn'
      simp [hn]
    obtain ⟨hab, hpk, hk⟩ := hsto c hR o₁ ho₁ hl₁
    exact ⟨hab.transfer rfl (Obj.extent_setRc _ _ _) fun n hn => by
      rw [hB₂]; exact List.mem_cons_of_mem _ hn, hpk, hk⟩

end Transport

/-- A drop of `a` keeps an object `r ≠ a` that it cannot exhaust and
that nothing it can exhaust refers to. -/
theorem DecRef.keeps_of {V V' : AllocView} {rd rd' : ByteReader} {a r : Nat} {o : Obj}
    (hd : DecRef a V rd (.ok (V', rd'))) (har : a ≠ r) (hr : V.heap r = some o)
    (hnex : ¬ DropExhausts V.heap a r)
    (hno : ∀ R : List Nat, (∀ b ∈ R, DropExhausts V.heap a b) → edgesFrom V.heap R r = 0) :
    V'.heap r = some o := by
  obtain ⟨oa, hoa, hm⟩ := hd
  split at hm
  · split at hm
    · obtain ⟨rfl, rfl⟩ := hm; exact hr
    · obtain ⟨-, -, rfl, -, -⟩ := hm
      simp [LeanHeap.setRc, Ne.symm har, hr]
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    have hrF : r ∉ F := fun hm => hnex (hD.dropExhausts hm)
    obtain ⟨rc', hdec, h'⟩ := hD.survivors r o hr hrF
    rw [hno F fun b hb => hD.dropExhausts hb] at hdec; cases hdec
    simpa using h'

/-- An object at the single-threaded count 1 is one its drop can exhaust. -/
theorem DropExhausts.of_rc_one {H : LeanHeap} {a : Nat} {o : Obj} (ha : H a = some o)
    (hrc : o.1.rc = 1) : DropExhausts H a a :=
  .mk (n := 1) [] ha (by rw [hrc]; decide) List.nodup_nil (fun _ h => by cases h) (by simp [edgesFrom])

/-! ## The array copy -/

/-- `lean_copy_expand_array_nonlinear(a, expand)`'s domain over the
global invariant, split by path (object.cpp:2424-2456). On both: the
invariant holds, the invocation owns its reference to `a` (among `held`,
one of `own`), `a` is an array encoded in the bytes `rd` the call starts
from (`lean_is_exclusive` reads its count, the copy its size and
elements), the copy's block size `24 + 8 * cap'` is within
`lean_alloc_array`'s checked arithmetic, and no ledger entry is from `a`
(each slot the copy reads is an owning edge, not a `stale` one whose
target may have been freed and its address reused: the shared path
increments it, the exclusive one moves it).
- **Exclusive** (`m_rc == 1`): the elements move to the copy with no
  count and `a`'s block is freed (`lean_dealloc`). The domain asks what
  that free asks (as `FreeRightGlobal`): every entry about `a` a `stale`
  edge (`StaleOnly`, the `lean_is_exclusive` premise; with the
  invocation's reference, `a` is `GlobalExclusive`), and `a`'s block
  allocated with its extent (`lean_dealloc` passes the size from the
  header, `AllocBacked`), valid (`AllocView.BlockOK`) and the only block
  at `a`, apart from every other (`AllocView.SoleBlock`). None of the
  recursive drop's checks on the objects `a` reaches is made (no count
  of theirs is read or written, and nothing of theirs is freed); what
  `GlobalInv` and `a`'s block's validity imply of them (its elements
  live and not being deleted, `a`'s block apart from their extents)
  still holds.
- **Shared** (any other count): each element is an allocated object
  not being deleted, with a count in `m_rc`'s range and its extent apart
  from every other object (its count is incremented: the model's
  increment is the runtime's only on that range, and `IncEach` changes
  no other object, which the write of its `m_rc` must then not touch),
  and the drop of `a` that ends the call is within the drop's
  domain over the global invariant, what that drop can free read on the
  heap after the copy's increments (`DropPreGlobalAt`). What the drop
  reaches is constrained as in `DropPreGlobal`: its layout and counts in
  the bytes, and `DropPre`'s storage conditions (allocator-backed,
  packable, not a task or external object) on every object it reaches
  with a tracked count, a survivor included; those are kept so that the
  drop after the increments is in `DropPreGlobal`, and with an empty
  ledger the domain is within `CopyExpandArrayPre`. -/
def CopyArrayPreGlobal (held own : Nat → Nat) (L : List InFlight) (D : List Nat) (a : Nat)
    (expand : Bool) (V : AllocView) (rd : ByteReader) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own a ∧
  ∃ h cap elems, V.heap a = some (h, .array cap elems) ∧ ObjAt rd a (h, .array cap elems) ∧
    Layout.arrayDataOff + 8 * expandCap cap expand < 2 ^ 64 ∧ (∀ x ∈ L, x.src ≠ some a) ∧
    (h.rc = 1 → StaleOnly L a ∧ (a, Obj.extent (h, .array cap elems)) ∈ V.blocks ∧
      V.BlockOK (a, Obj.extent (h, .array cap elems)) ∧
      V.SoleBlock a (Obj.extent (h, .array cap elems))) ∧
    (h.rc ≠ 1 → (∀ c ∈ (ObjBody.array cap elems).refs, c ∉ D ∧
        ∃ oc, V.heap c = some oc ∧ RcRange oc.1.rc ∧
          ∀ d od, V.heap d = some od → d ≠ c → c + oc.extent ≤ d ∨ d + od.extent ≤ c) ∧
      DropPreGlobalAt (V.heap.incEach (ObjBody.array cap elems).refs) held own L D a V rd)

section Copy

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a r : Nat} {expand : Bool}
  {V V' : AllocView} {rd rd' : ByteReader} {E : RuntimeEnv}

/-- The empty ledger, on the shared path: with nothing in flight and
nothing being deleted, the domain implies `CopyExpandArrayPre` (not
conversely: `RCSoundMT` allows a count above its references). -/
theorem CopyArrayPreGlobal.toCopyExpandArrayPre_nil
    (h : CopyArrayPreGlobal held own [] [] a expand V rd)
    (hrc : ∀ o, V.heap a = some o → o.1.rc ≠ 1) : CopyExpandArrayPre held own a expand V := by
  obtain ⟨-, -, -, hdr, cap, elems, ha, -, hsz, -, -, hsh⟩ := h
  exact ⟨⟨hdr, cap, elems, ha, hsz⟩, (hsh (hrc _ ha)).2.toDropPre_nil⟩

/-- The empty ledger, on the exclusive path: the invocation owns its
reference to `a` (`OwnsRef`), and `a` is allocator-backed with its
extent: what `CopyExpandArrayPre`'s `DropPre` says of `a` there, but
that `a` is packable, which only the deletion worklist needs. (`DropPre`
also asks the storage conditions of every object `a` reaches with a
tracked count, which the exclusive path neither frees nor reads the
count of.) -/
theorem CopyArrayPreGlobal.exclusive_nil (h : CopyArrayPreGlobal held own [] [] a expand V rd)
    {o : Obj} (ho : V.heap a = some o) (hrc : o.1.rc = 1) :
    OwnsRef V held own a ∧ AllocBacked V a o := by
  obtain ⟨hG, hown, ha, hdr, cap, elems, ha', -, -, -, hx, -⟩ := h
  rw [ho] at ha'; cases ha'
  exact ⟨⟨hG.1.rcSoundMT_nil, hown, ha⟩, (hx hrc).2.1⟩

/-- An exclusive argument of the copy is `GlobalExclusive`, and nothing
in the ledger is from it. -/
theorem CopyArrayPreGlobal.exclusive (h : CopyArrayPreGlobal held own L D a expand V rd) {o : Obj}
    (ho : V.heap a = some o) (hrc : o.1.rc = 1) :
    GlobalExclusive V.heap held own L a ∧ ∀ x ∈ L, x.src ≠ some a := by
  obtain ⟨hG, hown, ha, hdr, cap, elems, ha', -, -, hns, hx, -⟩ := h
  rw [ho] at ha'; cases ha'
  exact ⟨hG.exclusive hown ha (hx hrc).1 ho hrc, hns⟩

/-- The shared path up to the drop: the copy's writes and increments,
as one step, keep the invariant (the fresh reference held and owned, the
increments' skips as `skippedInc` entries on untracked counts), and the
drop of `a` that ends the call is in its domain. -/
theorem CopyArrayPreGlobal.afterInc {V₂ : AllocView} {rd₁ rd₂ : ByteReader} {o : Obj}
    {hdr : ObjHdr} {cap : Nat} {elems : List Nat}
    (h : CopyArrayPreGlobal held own L D a expand V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc) (hcl : ReachClosed V.heap a)
    (ha : V.heap a = some (hdr, .array cap elems)) (h1 : hdr.rc ≠ 1)
    (hf : V.FreshBlock E o.extent r)
    (hw : WritesOnly rd rd₁ r o.extent) (hrefs : o.2.refs = (ObjBody.array cap elems).refs)
    (hrc : o.1.rc = 1) (hinc : IncEach o.2.refs (V.addObj r o) rd₁ V₂ rd₂) :
    V.heap r = none ∧ a ≠ r ∧ V₂.heap = (V.heap.set r o).incEach o.2.refs ∧
      ∃ L₃, (∀ x ∈ L₃, ∃ c oc, x = .skippedInc c ∧ V₂.heap c = some oc ∧
          (rcKind oc.1.rc).logical = none) ∧
        DropPreGlobal (fun c => held c + single r c) (fun c => own c + single r c) (L ++ L₃) D a
          V₂ rd₂ := by
  obtain ⟨-, -, -, hdr₀, cap₀, elems₀, ha₀, -, -, -, -, hsh⟩ := h
  rw [ha] at ha₀; cases ha₀
  obtain ⟨hlive, hd⟩ := hsh h1
  have hrnone : V.heap r = none := by
    cases hH : V.heap r with
    | none => rfl
    | some o' => have := hf.2.2.2.1 r o' hH; have := hext r o' hH; have := hf.1; omega
  have har : a ≠ r := fun e => by rw [e, hrnone] at ha; cases ha
  have hws : ∀ w ∈ o.2.refs, w ∉ D ∧ (V.heap w).isSome := fun w hw => by
    obtain ⟨hwD, ow, how, -, -⟩ := hlive w (hrefs ▸ hw); exact ⟨hwD, by simp [how]⟩
  have hG₁ := hd.1.1.publishFresh hrnone o (by rw [hrc]; decide) hws
  obtain ⟨L₃, hL₃, hG₂⟩ := hG₁.commitEach (L := L) fun w hw => by
    obtain ⟨hwD, ow, how, hwr', -⟩ := hlive w (hrefs ▸ hw)
    have hwr : w ≠ r := fun e => by rw [e, hrnone] at how; cases how
    exact ⟨hwD, ow, by simp [LeanHeap.set, hwr, how], hwr'⟩
  have hH₂ : V₂.heap = (V.heap.set r o).incEach o.2.refs := by rw [hinc.1]; rfl
  have hB₂ : V₂.blocks = (r, o.extent) :: V.blocks := by rw [hinc.1]; rfl
  have hGI₂ : GlobalInv V₂ (fun c => held c + single r c) (L ++ L₃) D :=
    ⟨by rw [hH₂]; exact hG₂, fun c hc => by
      rw [hB₂]; obtain ⟨n, hn⟩ := hd.1.2 c hc; exact ⟨n, List.mem_cons_of_mem _ hn⟩⟩
  have hwsR : ∀ w ∈ o.2.refs, Reachable V.heap (· = a) w := fun w hw =>
    .edge (.root rfl) ha (hrefs ▸ hw)
  have hL₃' : ∀ x ∈ L₃, ∃ c oc, x = .skippedInc c ∧ V₂.heap c = some oc ∧
      (rcKind oc.1.rc).logical = none := fun x hx => by
    obtain ⟨c, oc, e, hoc, hn⟩ := hL₃ x hx
    exact ⟨c, oc, e, by rw [hH₂]; exact hoc, hn⟩
  rw [← hrefs] at hd
  obtain ⟨-, -, h₂⟩ := hd.freshIncEach (own₂ := fun c => own c + single r c) hext hrange hcl hf hw
    hrc hwsR hinc hGI₂ (fun q => Nat.add_le_add_right (hd.2.1 q) _)
    (by simp only [single_ne har, Nat.add_zero]; exact hd.2.2.1) fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · exact .inr (hL₃' x hx)
  exact ⟨hrnone, har, hH₂, L₃, hL₃', h₂⟩

/-- `lean_copy_expand_array_nonlinear` in its domain over the global
invariant, as one step: the invariant holds after it, `a`'s reference
consumed and the copy's produced, owned by the invocation; the copy,
`a`'s elements at count 1, is unchanged by what ends the call, and the
invocation holds the one reference to it (`GlobalExclusive`).

On the exclusive path the elements move without a count
(`GlobalCount.moveFresh`) and the ledger is unchanged. On the shared
path the copy's edges are written before their increments
(`GlobalCount.publishFresh`, each an `incPending` entry), the increments
settle them (`GlobalCount.commitEach`, leaving `skippedInc` entries on
frozen counts), and the drop of `a` (`DropPreGlobal.decRef`, in its
domain after the increments, `DropPreGlobalAt.freshIncEach`) adds its
entries. The entries added are stated only to be `skippedInc` or
`skippedDrop` ones, not which skips they record. Every object of the heap has an extent of at least a
header and a count in `m_rc`'s range, and, when `a` is shared, nothing
`a` reaches refers to an address without an object. -/
theorem CopyArrayPreGlobal.copy (h : CopyArrayPreGlobal held own L D a expand V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hcl : ∀ o, V.heap a = some o → o.1.rc ≠ 1 → ReachClosed V.heap a)
    (hc : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    ∃ hdr cap elems, V.heap a = some (hdr, .array cap elems) ∧ V.heap r = none ∧ a ≠ r ∧
      ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) ∧ (hdr.rc = 1 → L₂ = []) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some (copyArrayObj hdr (expandCap cap expand) elems) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  have hx₀ := fun {o : Obj} => h.exclusive (o := o)
  have h' := h
  obtain ⟨hG, hown₀, hown₁, hdr, cap, elems, ha₀, -, -, -, -, -⟩ := h
  obtain ⟨hdr', cap', elems', ha, hf, rd₁, hw, ho, hrest⟩ := hc
  rw [ha₀] at ha; cases ha
  generalize hodef : copyArrayObj hdr (expandCap cap expand) elems = o at hf hw ho hrest
  have hrefs : o.2.refs = (ObjBody.array cap elems).refs := by subst hodef; rfl
  have hrc : o.1.rc = 1 := by subst hodef; rfl
  have hrnone : V.heap r = none := by
    cases hH : V.heap r with
    | none => rfl
    | some o' => have := hf.2.2.2.1 r o' hH; have := hext r o' hH; have := hf.1; omega
  have har : a ≠ r := fun e => by rw [e, hrnone] at ha₀; cases ha₀
  have hUr := hG.1.unref (.inr hrnone)
  have hrD : r ∉ D := fun hm => by
    obtain ⟨_, e⟩ := hG.1.deleting_live hm; rw [hrnone] at e; cases e
  have hownr : own r = 0 := by have := hown₀ r; have := hUr.1; omega
  have hsr : single a r = 0 := single_ne (Ne.symm har)
  refine ⟨hdr, cap, elems, ha₀, hrnone, har, ?_⟩
  split at hrest
  · -- exclusive: the elements move to the copy, and `a`'s block is freed
    next h1 =>
    obtain ⟨rfl, -⟩ := hrest
    obtain ⟨hx, hns⟩ := hx₀ ha₀ h1
    have hG₁ := hG.1.moveFresh ha₀ h1 hx.2.2.1 hx.staleOnly hns hrnone o (by rw [hrc]; decide)
      hrefs
    have hr' : ((V.addObj r o).freeObj a).heap r = some o := by
      simp [AllocView.freeObj, AllocView.addObj, LeanHeap.erase, LeanHeap.set, Ne.symm har]
    have haD : a ∉ D := (hG.1.held_live (Nat.le_trans hown₁ (hown₀ a))).1
    have hG' : GlobalInv ((V.addObj r o).freeObj a) (fun c => held c + single r c - single a c)
        L D := ⟨hG₁, fun c hc => by
      obtain ⟨n, hn⟩ := hG.2 c hc
      have hca : c ≠ a := fun e => haD (e ▸ hc)
      exact ⟨n, by simp [AllocView.freeObj, AllocView.addObj, hn, hca]⟩⟩
    have hown' : ∀ q, own q + single r q - single a q ≤ held q + single r q - single a q :=
      fun q => by have := hown₀ q; omega
    refine ⟨[], by simp, fun _ => rfl, by simpa using hG', hown', by rw [hr', hodef], ?_⟩
    simp only [List.append_nil]
    exact hG₁.exclusive hown' (by simp [hownr, hsr]) hUr.2.1 hr' hrc
  · -- shared: the copy's edges, their increments, then the drop of `a`
    next h1 =>
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    rw [← hrefs] at hinc
    have hcl := hcl _ ha₀ h1
    have hwsR : ∀ w ∈ o.2.refs, Reachable V.heap (· = a) w := fun w hw =>
      .edge (.root rfl) ha₀ (hrefs ▸ hw)
    obtain ⟨-, -, hH₂, L₃, hL₃, h₂⟩ :=
      CopyArrayPreGlobal.afterInc h' hext hrange hcl ha₀ h1 hf hw hrefs hrc hinc
    obtain ⟨L₄, hL₄, hG', hown', -⟩ := h₂.decRef hdec
    -- the copy survives the drop
    obtain ⟨hV₂r, -, hreach₂, hexh₂, -, -⟩ :=
      freshIncEach_heap hrnone hrc har hcl (by simp [ha₀]) hwsR hrange
    rw [← hH₂] at hV₂r hreach₂ hexh₂
    have hr' : V'.heap r = some o := hdec.keeps_of har hV₂r (fun hE => (hexh₂ r hE).1 rfl)
      fun R hR => by
        rw [hH₂, edgesFrom_incEach]
        exact edgesFrom_set_fresh hrnone hcl fun b hb =>
          let k := hexh₂ b (hR b hb); ⟨k.1, k.2.reachable⟩
    have hheld : (fun c => held c + single r c - single a c) r = 1 := by
      simp [hUr.1, hsr]
    have hst₃ : StaleOnly (L ++ L₃) r := fun x hx hxr => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hUr.2.1 x hx hxr
      · obtain ⟨c, oc, rfl, hoc, hn⟩ := hL₃ x hx
        simp only [InFlight.target] at hxr; subst hxr
        rw [hV₂r] at hoc; cases hoc; rw [hrc] at hn; cases hn
    have hstale : StaleOnly (L ++ L₃ ++ L₄) r := hG'.1.staleOnly_append hr' hrD hrc hheld hst₃
      fun x hx => by obtain ⟨c, _, rfl, -⟩ := hL₄ x hx; rfl
    refine ⟨L₃ ++ L₄, fun x hx => ?_, fun e => absurd e h1, by rw [← List.append_assoc]; exact hG',
      hown', by rw [hr', hodef], ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨c, _, rfl, -⟩ := hL₃ x hx; exact ⟨c, .inl rfl⟩
      · obtain ⟨c, _, rfl, -⟩ := hL₄ x hx; exact ⟨c, .inr rfl⟩
    · rw [← List.append_assoc]
      exact hG'.exclusive hown' (by simp [hownr, hsr]) hstale hr' hrc

end Copy

/-! ## `lean_ensure_exclusive_array` -/

/-- `lean_ensure_exclusive_array(a)`'s domain over the global invariant
(`ArrayEnsureExclusivePre` with `GlobalInv` for `RCSoundMT`): the
invariant holds, the invocation owns its reference to `a` (the result is
that reference when `a` is exclusive), and `a` is an array (the copy's
domain has it encoded in the bytes; an exclusive `a` is returned
without its payload read, so an array whose slots are not all
initialized yet is accepted); an `a` that `lean_is_exclusive`
finds exclusive (`m_rc == 1`, read from its `m_rc` field, at an
object address and holding the count) has only `stale` entries in the ledger
(`StaleOnly`), which makes it `GlobalExclusive`; any other `a` is
copied at its capacity, in that copy's domain over the global
invariant. -/
def ArrayEnsureExclusivePreGlobal (held own : Nat → Nat) (L : List InFlight) (D : List Nat)
    (a : Nat) (V : AllocView) (rd : ByteReader) : Prop :=
  GlobalInv V held L D ∧ (∀ q, own q ≤ held q) ∧ 1 ≤ own a ∧
    ∃ hdr cap elems, V.heap a = some (hdr, .array cap elems) ∧
      (hdr.rc = 1 → StaleOnly L a ∧ ObjAddrOK a 8 ∧ BytesAt rd a (rcBytes hdr.rc)) ∧
      (hdr.rc ≠ 1 → CopyArrayPreGlobal held own L D a false V rd)

section Ensure

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a r : Nat}
  {V V' : AllocView} {rd rd' : ByteReader} {E : RuntimeEnv}

theorem ArrayEnsureExclusivePreGlobal.toArrayEnsureExclusivePre_nil
    (h : ArrayEnsureExclusivePreGlobal held own [] [] a V rd) : ArrayEnsureExclusivePre held own a V := by
  obtain ⟨hG, hown, ha, hdr, cap, elems, ho, -, hc⟩ := h
  exact ⟨⟨hG.1.rcSoundMT_nil, hown, ha⟩, _, ho, fun hne => (hc hne).toCopyExpandArrayPre_nil
    fun o' ho' => by rw [ho] at ho'; cases ho'; exact hne⟩

theorem ArrayEnsureExclusivePreGlobal.exclusive (h : ArrayEnsureExclusivePreGlobal held own L D a V rd)
    {o : Obj} (ho : V.heap a = some o) (hrc : o.1.rc = 1) : GlobalExclusive V.heap held own L a := by
  obtain ⟨hG, hown, ha, hdr, cap, elems, ho', hx, -⟩ := h
  rw [ho] at ho'; cases ho'
  exact hG.exclusive hown ha (hx hrc).1 ho hrc

/-- `lean_ensure_exclusive_array` in its domain over the global
invariant, as one step: the invariant holds after it, `a`'s reference
replaced by the result's, the invocation owning it, and the invocation
holds the one reference to the result (`GlobalExclusive`, in the state
after the call). An exclusive `a` is returned as is, nothing changed;
otherwise the result is a fresh copy of `a`'s elements at its capacity
(`CopyArrayPreGlobal.copy`). -/
theorem ArrayEnsureExclusivePreGlobal.facts (h : ArrayEnsureExclusivePreGlobal held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hcl : ∀ o, V.heap a = some o → o.1.rc ≠ 1 → ReachClosed V.heap a)
    (he : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    ∃ L₂, (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r ∧
      ∃ hdr cap elems, V.heap a = some (hdr, .array cap elems) ∧
        (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd ∧ L₂ = []) ∧
        (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copyArrayObj hdr cap elems)) := by
  obtain ⟨hG, hown, ha, hdr, cap, elems, ho, hx, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · next hrc =>
    cases hm
    refine ⟨[], (fun _ h => by cases h), ?_, ?_, ?_, hdr, cap, elems, ho,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd hrc e⟩
    · simp only [List.append_nil, add_single_sub_single]; exact hG
    · intro q; have := hown q; omega
    · simp only [List.append_nil, add_single_sub_single]; exact hG.exclusive hown ha (hx hrc).1 ho hrc
  · next hrc =>
    obtain ⟨hdr', cap0, elems', ha', hrn, -, L₂, hL₂, -, hG', hown', hr, hx'⟩ :=
      (hc hrc).copy hext hrange hcl hm
    rw [ho] at ha'; cases ha'
    exact ⟨L₂, hL₂, hG', hown', hx', hdr, cap, elems, ho, fun e => absurd e hrc,
      fun _ => ⟨hrn, by simpa [expandCap] using hr⟩⟩

end Ensure

/-! ## Values through the array copy -/

/-- What a fresh copy `r` of `a`'s references reaches is `r` or what
`a` reaches, in a heap whose reach from `a` is closed. -/
theorem reachable_fresh_copy {H : LeanHeap} {a r : Nat} {o oa : Obj} (hcl : ReachClosed H a)
    (ha : H a = some oa) (hr : H r = none) (hsub : ∀ x ∈ o.2.refs, x ∈ oa.2.refs) {c : Nat}
    (h : Reachable (H.set r o) (· = r) c) : c = r ∨ Reachable H (· = a) c := by
  induction h with
  | root e => exact .inl e
  | @edge b c ob _ hb hm ih =>
    rcases ih with rfl | hR
    · simp only [LeanHeap.set, ite_true, Option.some.injEq] at hb; subst hb
      exact .inr (.edge (.root rfl) ha (hsub _ hm))
    · have hbr : b ≠ r := fun e => by
        have := hcl.live (by simp [ha]) hR; rw [e, hr] at this; cases this
      simp only [LeanHeap.set, hbr, ite_false] at hb
      exact .inr (.edge hR hb hm)

/-- An array representation at `a` is one at a fresh `r` holding the
same elements, in a closed heap. -/
theorem IsArray.to_fresh {α : Type} [LeanRepr α] [LeanRepr.Local α] {H : LeanHeap} {a r cap cap' : Nat}
    {hdr hdr' : ObjHdr} {elems : List Nat} {xs : Array α} (hcl : H.Closed) (hrn : H r = none)
    (ha : H a = some (hdr, .array cap elems)) (hptr : IsObjPtr r) (htag : hdr'.tag = Layout.tagArray)
    (hx : IsArray H a xs) : IsArray (H.set r (hdr', .array cap' elems)) r xs := by
  obtain ⟨-, hd, cap₀, ws, ho, -, hlen, hel⟩ := hx
  rw [ha] at ho; cases ho
  refine ⟨hptr, hdr', cap', elems, by simp [LeanHeap.set], htag, hlen, fun i hi hxi => ?_⟩
  refine LeanRepr.Local.frame (fun c hc => ?_) (hel i hi hxi)
  have href : ∃ b ob, H b = some ob ∧ c ∈ ob.2.refs := by
    cases hc with
    | root h =>
      obtain ⟨rfl, hns⟩ := h
      exact ⟨a, _, ha, array_refs_of_field (List.getElem_mem hi) hns⟩
    | edge _ hb hm => exact ⟨_, _, hb, hm⟩
  obtain ⟨b, ob, hb, hm⟩ := href
  have hcr : c ≠ r := fun e => by
    have := hcl b ob hb c hm; rw [e] at this; simp [LeanHeap.Live, hrn] at this
  unfold SameShape; simp [LeanHeap.set, hcr]

section Values

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a r : Nat} {expand : Bool}
  {V V' : AllocView} {rd rd' : ByteReader} {E : RuntimeEnv}

/-- `lean_copy_expand_array_nonlinear` from a consistent view, in its
domain over the global invariant:
- an `Array` that `a` represents, when no `stale` source is reachable
  from `a`, the copy represents too, read from the bytes after the call
  (on the exclusive path, through the heap before the free; on the
  shared path, through the heap before the drop);
- a value some thread still holds after the call, at another word,
  whose graph has no `stale` source, is read after the call as before and
  holds after it. -/
theorem CopyArrayPreGlobal.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] (hV : V.WF rd)
    (h : CopyArrayPreGlobal held own L D a expand V rd)
    (hc : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    (∀ xs : Array α, IsArray V.heap a xs →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = a) b) →
      (r ⇝[rd'] xs) ∧ IsArray V'.heap r xs) ∧
    ∀ {β : Type} [LeanRepr β] [LeanRepr.Local β] (x : β) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  have hcl := hV.1.2.1
  have hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent := fun c o hc =>
    Obj.extent_ge (hV.1.objAt hc).2.1
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o hc =>
    Obj.rcRange (hV.1.objAt hc).2.1
  have hx₀ := fun {o : Obj} => h.exclusive (o := o)
  have h' := h
  obtain ⟨hG, -, -, hdr, cap, elems, ha₀, -, -, -, -, -⟩ := h
  obtain ⟨hdr', cap', elems', ha, hf, rd₁, hw, ho, hrest⟩ := hc
  rw [ha₀] at ha; cases ha
  generalize hodef : copyArrayObj hdr (expandCap cap expand) elems = o at hf hw ho hrest
  have hrefs : o.2.refs = (ObjBody.array cap elems).refs := by subst hodef; rfl
  have hrc : o.1.rc = 1 := by subst hodef; rfl
  have htag : o.1.tag = Layout.tagArray := by subst hodef; rfl
  have hob : o = (o.1, .array (expandCap cap expand) elems) := by subst hodef; rfl
  have hlive : ∀ x ∈ o.2.refs, V.heap.Live x := fun x hx => hcl a _ ha₀ x (hrefs ▸ hx)
  obtain ⟨hV₁, hrnone⟩ := hV.addObj hf hw ho hlive
  have har : a ≠ r := fun e => by rw [e, hrnone] at ha₀; cases ha₀
  have hptr : IsObjPtr r := by
    have hok := ho.1; have := hf.1
    exact ⟨hok.1, hok.2.1, by have := hok.2.2; simp only [addrSpace] at this; omega⟩
  have hsub : ∀ x ∈ o.2.refs, x ∈ (hdr, ObjBody.array cap elems).2.refs := fun x hx => hrefs ▸ hx
  -- the representation at the fresh copy, before what ends the call
  have hfresh : ∀ xs : Array α, IsArray V.heap a xs → IsArray (V.heap.set r o) r xs := fun xs hx => by
    rw [hob]; exact hx.to_fresh hcl hrnone ha₀ hptr htag
  -- what a value at another word reaches avoids the fresh copy
  have hnr : ∀ p, p ≠ r → ∀ c, Reachable V.heap (· = p) c → c ≠ r := fun p hpr c hc => by
    cases hc with
    | root e => rw [e]; exact hpr
    | @edge b _ ob _ hb hm =>
      intro e; subst e
      have := hcl b ob hb _ hm; simp [LeanHeap.Live, hrnone] at this
  have hset : ∀ c, c ≠ r → (V.heap.set r o) c = V.heap c := fun c hc => by
    simp [LeanHeap.set, hc]
  split at hrest
  · -- exclusive: the copy, then the free of `a`'s block
    next h1 =>
    obtain ⟨rfl, hw'⟩ := hrest
    obtain ⟨hx, -⟩ := hx₀ ha₀ h1
    have hH' : ((V.addObj r o).freeObj a).heap = (V.heap.set r o).erase a := rfl
    have ha₁ : (V.heap.set r o) a = some (hdr, .array cap elems) := by rw [hset a har]; exact ha₀
    -- bytes outside `a`'s block are kept by the free
    have hkeep : ∀ c oc, (V.heap.set r o) c = some oc → c ≠ a → Agree rd₁ rd' c oc.extent :=
      fun c oc hc hca y h1 h2 => hw' y (by
        rcases hV₁.1.2.2 c a oc _ hc ha₁ hca with h3 | h3 <;> omega)
    refine ⟨fun xs hxs hsta => ?_, fun x p hpr hxp hp hst => ?_⟩
    · -- the copy reaches neither `a` nor what it was not built from
      have hna : ∀ c, Reachable (V.heap.set r o) (· = r) c → c ≠ a := by
        intro c hc
        induction hc with
        | root e => rw [e]; exact Ne.symm har
        | @edge b c ob hR hb hm ih =>
          intro e; rw [e] at hm
          -- the edge to `a` is from an object of the heap reachable from `a`
          have key : ∃ b' ob', V.heap b' = some ob' ∧ a ∈ ob'.2.refs ∧ Reachable V.heap (· = a) b' := by
            rcases reachable_fresh_copy (hcl.reachClosed a) ha₀ hrnone hsub hR with rfl | hbR
            · simp only [LeanHeap.set, ite_true, Option.some.injEq] at hb; subst hb
              exact ⟨a, _, ha₀, hsub _ hm, .root rfl⟩
            · have hbr : b ≠ r := hnr a har b hbR
              exact ⟨b, ob, by rw [← hset b hbr]; exact hb, hm, hbR⟩
          obtain ⟨b', ob', hb', hm', hbR'⟩ := key
          have k := hx.2.2.2.2.2 b' ob' hb'
          have hpos := List.count_pos_iff.mpr hm'
          rw [k] at hpos
          exact hsta _ (List.count_pos_iff.mp hpos) b' rfl hbR'
      have hx₁ := hfresh xs hxs
      refine ⟨⟨V.heap.set r o, (hV₁.1.toView).congr fun c oc hr hc s hs => ?_, hx₁⟩, ?_⟩
      · have hca := hna c (hr.reachable hV₁.1 (by simp [hc]))
        have hoa := hV₁.1.objAt hc
        exact BytesAt.agree (hoa.footAt s hs) ((hoa.frame (hkeep c oc hc hca)).footAt s hs)
      · refine LeanRepr.Local.frame (x := xs) (fun c hc => ?_) hx₁
        have hca := hna c hc.reachable
        unfold SameShape; rw [hH']; simp [LeanHeap.erase, hca]
    · have hpa : p ≠ a := fun e => by
        subst e; have := hp (by simp [ha₀]); rw [hx.2.2.1, single_self] at this; omega
      have hna : ∀ c, Reachable V.heap (· = p) c → c ≠ a := fun c hc e =>
        hx.not_reachable hpa hst (e ▸ hc)
      refine ⟨⟨V.heap, (hV.1.toView).congr fun c oc hr hc s hs => ?_, hxp⟩,
        LeanRepr.Local.frame (fun c hc => ?_) hxp⟩
      · have hR := hr.reachable hV.1 (by simp [hc])
        have hcr := hnr p hpr c hR
        have hoa := hV.1.objAt hc
        have hag₁ : Agree rd rd₁ c oc.extent := fun y h1 h2 =>
          hw y (by rcases hf.2.2.2.1 c oc hc with h3 | h3 <;> omega)
        refine BytesAt.agree (hoa.footAt s hs)
          (((hoa.frame hag₁).frame (hkeep c oc (by rw [hset c hcr]; exact hc) (hna c hR))).footAt s hs)
      · have hR := hc.reachable
        unfold SameShape; rw [hH']
        simp [LeanHeap.erase, hna c hR, LeanHeap.set, hnr p hpr c hR]
  · -- shared: the copy and its increments, then the drop of `a`
    next h1 =>
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    rw [← hrefs] at hinc
    obtain ⟨-, -, hH₂, L₃, hL₃, h₂⟩ :=
      CopyArrayPreGlobal.afterInc h' hext hrange (hcl.reachClosed a) ha₀ h1 hf hw hrefs hrc hinc
    have hV₂ := hV₁.incEach hinc
    have hst₃ : ∀ y ∈ L₃, y.src = none := fun y hy => by
      obtain ⟨c, _, rfl, -⟩ := hL₃ y hy; rfl
    have hshape₂ : ∀ c, SameShape (V.heap.set r o) V₂.heap c := fun c => by
      rw [hH₂]; exact LeanHeap.incEach_sameShape _ _ c
    refine ⟨fun xs hxs hsta => ?_, fun x p hpr hxp hp hst => ?_⟩
    · have hx₂ : LeanRepr.boxed V₂.heap xs r :=
        LeanRepr.Local.frame (x := xs) (fun c _ => hshape₂ c) (hfresh xs hxs)
      refine h₂.valueAt hV₂ hdec hx₂ (fun _ => by simp [single_ne (Ne.symm har)])
        fun y hy b hb hR => ?_
      rcases List.mem_append.mp hy with hy | hy
      · rw [hH₂] at hR
        rcases reachable_fresh_copy (hcl.reachClosed a) ha₀ hrnone hsub hR.of_incEach with rfl | hbR
        · -- no `stale` entry is from the fresh copy
          cases y with
          | stale src c =>
            simp only [InFlight.src, Option.some.injEq] at hb; subst hb
            have k1 := List.count_pos_iff.mpr hy
            have k2 := hG.1.stale_le src c
            rw [hrnone] at k2; simp only [Option.map_none, Option.getD_none] at k2; omega
          | _ => simp [InFlight.src] at hb
        · exact hsta y hy b hb hbR
      · rw [hst₃ y hy] at hb; cases hb
    · have hx₂ : LeanRepr.boxed V₂.heap x p := LeanRepr.Local.frame (fun c hc => by
        have hcr := hnr p hpr c hc.reachable
        unfold SameShape at hshape₂ ⊢; rw [← hshape₂ c, hset c hcr]) hxp
      refine h₂.valueAt hV₂ hdec hx₂ (fun hl => ?_) fun y hy b hb hR => ?_
      · have hl' : (V.heap p).isSome := by
          rw [hH₂] at hl
          rw [← hset p hpr]; exact Option.isSome_iff_ne_none.mpr fun e =>
            by rw [LeanHeap.incEach_none.mpr e] at hl; cases hl
        have := hp hl'; simp only [single_ne hpr]; omega
      · rcases List.mem_append.mp hy with hy | hy
        · rw [hH₂] at hR
          exact hst y hy b hb (reachable_set_fresh hrnone hpr (hcl.reachClosed p) hR.of_incEach).2
        · rw [hst₃ y hy] at hb; cases hb

/-- `lean_ensure_exclusive_array` from a consistent view, in its domain
over the global invariant: as `CopyArrayPreGlobal.valueAt`, the result
`a` itself when `a` is exclusive. -/
theorem ArrayEnsureExclusivePreGlobal.valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α]
    (hV : V.WF rd) (h : ArrayEnsureExclusivePreGlobal held own L D a V rd)
    (he : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    (∀ xs : Array α, IsArray V.heap a xs →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = a) b) →
      (r ⇝[rd'] xs) ∧ IsArray V'.heap r xs) ∧
    ∀ {β : Type} [LeanRepr β] [LeanRepr.Local β] (x : β) (p : Nat), p ≠ r →
      LeanRepr.boxed V.heap x p → ((V.heap p).isSome → single a p < held p) →
      (∀ y ∈ L, ∀ b, y.src = some b → ¬ Reachable V.heap (· = p) b) →
      (p ⇝[rd'] x) ∧ LeanRepr.boxed V'.heap x p := by
  obtain ⟨-, -, -, hdr, cap, elems, ho, -, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · cases hm
    exact ⟨fun xs hx _ => ⟨⟨_, hV.1.toView, hx⟩, hx⟩, fun x _ _ hx _ _ => ⟨⟨_, hV.1.toView, hx⟩, hx⟩⟩
  · next hrc => exact (hc hrc).valueAt hV hm

end Values

end LeanObjectModel
