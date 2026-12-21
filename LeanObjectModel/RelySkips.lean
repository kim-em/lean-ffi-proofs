/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ArrayGlobal

/-!
# The skips an RC primitive records, exactly (milestone 5)

The step lemmas of the drops (`DropPreGlobal.decRef`,
`DropPreGlobal.decRefCold`), the copies (`CopySarrayPreGlobal.copy`,
`CopyStringPreGlobal.copy`, `CopyArrayPreGlobal.copy`) and the
`ensure_exclusive` functions (`.facts`) state the ledger entries they add
(`L₂`, the ledger after the step being `L ++ L₂`) only by kind:
`skippedDrop` entries, and `skippedInc` ones for the array copy. Any list
of those kinds that keeps `GlobalInv` would do, and a pair
`[.skippedInc c, .skippedDrop c]` cancels in `GlobalInv`. It does not
cancel in `StaleOnly` or `DropLedgerOK`, which decide which steps may run
next. This file states which skips each step records, as predicates on
the transition alone (the heaps before and after it, the argument and
the result), and proves them exact:

- **The specifications.** `DropSkips H H' a L₂`: a drop of `a` from `H`
  to `H'`. When `a` survives, the live decrement's skip
  (`[.skippedDrop a]` exactly when its count is a raw one the decrement
  left unchanged); when `a` is deleted (`Deletion H a F H'`), for each
  object `c`, one `skippedDrop c` per edge to `c` from the freed objects
  when `c` survives at a sticky or frozen raw count, and none otherwise
  (`deletionSkipped`). `IncEachSkips H ws L₃`: the increments of each
  reference of `ws` (`IncEach`), for each object the skips its
  successive `lean_inc` calls make (`incEachSkipped`). The copies and
  `ensure_exclusive` compose them on the heaps the steps run on, which
  are functions of the transition: the fresh copy at `r` is the one
  after the call (`H' r`). `FreshDropSkips` is the scalar copies'
  (a fresh object, then the drop of `a`), `ArraySharedSkips` the array
  copy's shared path (a fresh object, its references' increments, then
  the drop), and `CopyArraySkips` and `EnsureSkips` split by path, the
  exclusive one (`m_rc == 1`) recording nothing. The counts are stated
  with `List.count`, so order does not matter.
- **Uniqueness.** Two lists meeting a specification for the same
  transition are permutations of each other (`DropSkips.perm`,
  `FreshDropSkips.perm`, `IncEachSkips.perm`, `ArraySharedSkips.perm`,
  `CopyArraySkips.perm`, `EnsureSkips.perm`): each admits exactly one
  multiset. In particular no entries can be added to a list that meets
  it (`DropSkips.append_eq_nil` and the others).
- **The step lemmas, exactly.** With the hypotheses of the existing ones,
  each concludes what it does with a list that also meets the
  specification: `GlobalInv.decRef_skips`, `DropPreGlobal.decRef_skips`,
  `DropPreGlobal.decRefCold_skips`, `freshThenDrop_skips`,
  `CopySarrayPreGlobal.copy_skips`, `CopyStringPreGlobal.copy_skips`,
  `CopyArrayPreGlobal.copy_skips`, `SarrayEnsureExclusivePreGlobal.facts_skips`,
  `StringEnsureExclusivePreGlobal.facts_skips` and
  `ArrayEnsureExclusivePreGlobal.facts_skips`. The counts come from what
  the step lemmas already prove: `GlobalCount.deletion`'s ledger of each
  object, `GlobalCount.dropLive`'s list, and the lists the increments
  build (`GlobalCount.commitEach_skips`, `commitEach`'s with its
  counts).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The specifications -/

/-- The drops a deletion of the objects `F` from `H` skips at `c`: one
per edge to `c` from `F` when `c` survives at a raw count that is not
tracked (a sticky or frozen one, which a drop leaves unchanged), none
otherwise, and none where `H` has no object (`GlobalCount.deletion`). -/
def deletionSkipped (H : LeanHeap) (F : List Nat) (c : Nat) : Nat :=
  ((H c).map fun oc =>
    if c ∉ F ∧ (rawCount oc.1.rc).isSome ∧ (rcKind oc.1.rc).logical = none then
      edgesFrom H F c else 0).getD 0

/-- The skips a drop of `a` (`lean_dec_ref`, `lean_dec_ref_cold`) from
the heap `H` to `H'` records, as a function of the transition:
- when `a` survives (an object before and after), the live decrement's:
  `[.skippedDrop a]` exactly when `a`'s count is a raw one the decrement
  left unchanged, else none (`GlobalCount.dropLive`);
- when `a` is deleted, freeing the objects `F` (`Deletion H a F H'`,
  which determines `F` up to order, `Deletion.perm`), only `skippedDrop`
  entries, `deletionSkipped H F c` of them on each `c`. -/
def DropSkips (H H' : LeanHeap) (a : Nat) (L₂ : List InFlight) : Prop :=
  (∃ o o', H a = some o ∧ H' a = some o' ∧
    L₂ = if (rawCount o.1.rc).isSome ∧ o'.1.rc = o.1.rc then [.skippedDrop a] else []) ∨
  (∃ F, Deletion H a F H' ∧ (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
    ∀ c, L₂.count (.skippedDrop c) = deletionSkipped H F c)

/-- The skips of `k` successive `lean_inc` calls on a count `rc`: the
`i`-th, from `incIter rc i`, skips `incSkipped (incIter rc i) 1`. -/
def incEachSkipped (rc : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => incEachSkipped rc k + incSkipped (incIter rc k) 1

/-- The skips the increments of each reference of `ws` from the heap `H`
(`IncEach ws`, `lean_copy_expand_array`'s `lean_inc` of each element)
record: only `skippedInc` entries, `incEachSkipped rc (ws.count c)` of
them on each object `c` at the count `rc`, none where `H` has no object
(`GlobalCount.commitEach_skips`). -/
def IncEachSkips (H : LeanHeap) (ws : List Nat) (L₃ : List InFlight) : Prop :=
  (∀ x ∈ L₃, ∃ c, x = .skippedInc c) ∧
    ∀ c, L₃.count (.skippedInc c) = ((H c).map fun o => incEachSkipped o.1.rc (ws.count c)).getD 0

/-- The skips of a fresh object at `r` and then the drop of `a` (the
scalar-array and string copies) from `H` to `H'`: the drop's, on the heap
it runs on, `H` with the fresh object, which is the one at `r` after the
call (the drop leaves it unchanged). -/
def FreshDropSkips (H H' : LeanHeap) (a r : Nat) (L₂ : List InFlight) : Prop :=
  ∃ o, H' r = some o ∧ DropSkips (H.set r o) H' a L₂

/-- The skips of the array copy's shared path from `H` to `H'`: a fresh
object at `r` (the one after the call), the increments of its references
on `H` with the fresh object (`IncEachSkips`), then the drop of `a` on
the heap after them (`DropSkips`); the list is, up to order, the
increments' entries then the drop's. -/
def ArraySharedSkips (H H' : LeanHeap) (a r : Nat) (L₂ : List InFlight) : Prop :=
  ∃ o, H' r = some o ∧ ∃ L₃ L₄, IncEachSkips (H.set r o) o.2.refs L₃ ∧
    DropSkips ((H.set r o).incEach o.2.refs) H' a L₄ ∧ L₂.Perm (L₃ ++ L₄)

/-- The skips of `lean_copy_expand_array_nonlinear(a, expand)` and of
`lean_ensure_exclusive_array(a)`, from `H` to `H'` with the result `r`:
none on the exclusive path (`a` at the single-threaded count 1), the
shared path's (`ArraySharedSkips`) otherwise. -/
def CopyArraySkips (H H' : LeanHeap) (a r : Nat) (L₂ : List InFlight) : Prop :=
  ∃ oa, H a = some oa ∧ (oa.1.rc = 1 → L₂ = []) ∧ (oa.1.rc ≠ 1 → ArraySharedSkips H H' a r L₂)

/-- The skips of `lean_sarray_ensure_exclusive(a)` and
`lean_string_ensure_exclusive(a)`, from `H` to `H'` with the result `r`:
none on the exclusive path (`a` at the single-threaded count 1), the
copy's (`FreshDropSkips`) otherwise. -/
def EnsureSkips (H H' : LeanHeap) (a r : Nat) (L₂ : List InFlight) : Prop :=
  ∃ oa, H a = some oa ∧ (oa.1.rc = 1 → L₂ = []) ∧ (oa.1.rc ≠ 1 → FreshDropSkips H H' a r L₂)

/-! ## Uniqueness -/

/-- Two lists of entries all satisfying `P`, with the same count of each
entry satisfying `P`, are permutations of each other. -/
theorem perm_of_count {P : InFlight → Prop} {L L' : List InFlight} (h : ∀ x ∈ L, P x)
    (h' : ∀ x ∈ L', P x) (hc : ∀ x, P x → L.count x = L'.count x) : L.Perm L' :=
  List.perm_iff_count.mpr fun x => by
    by_cases hx : P x
    · exact hc x hx
    · rw [List.count_eq_zero_of_not_mem (fun hm => hx (h x hm)),
        List.count_eq_zero_of_not_mem (fun hm => hx (h' x hm))]

/-- A list is a permutation of no longer one. -/
theorem eq_nil_of_perm_append {L L₃ : List InFlight} (h : L.Perm (L ++ L₃)) : L₃ = [] := by
  have := h.length_eq
  rw [List.length_append] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- The objects a deletion frees are those it takes out of the heap. -/
theorem Deletion.mem_iff {H H' : LeanHeap} {a : Nat} {F : List Nat} (hD : Deletion H a F H')
    (c : Nat) : c ∈ F ↔ (H c).isSome ∧ H' c = none := by
  constructor
  · intro hc
    obtain ⟨o, ho⟩ := hD.mem_live hc
    exact ⟨by simp [ho], hD.freed c hc⟩
  · rintro ⟨hl, hn⟩
    refine Classical.byContradiction fun hcF => ?_
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨rc', -, h'⟩ := hD.survivors c o ho hcF
    rw [hn] at h'; cases h'

/-- A transition determines the objects its deletion frees, up to order. -/
theorem Deletion.perm {H H' : LeanHeap} {a : Nat} {F F' : List Nat} (hD : Deletion H a F H')
    (hD' : Deletion H a F' H') : F.Perm F' :=
  (List.perm_ext_iff_of_nodup hD.nodup hD'.nodup).mpr fun c => by rw [hD.mem_iff, hD'.mem_iff]

theorem deletionSkipped_perm {H : LeanHeap} {F F' : List Nat} (hp : F.Perm F') :
    deletionSkipped H F = deletionSkipped H F' := funext fun c => by
  simp only [deletionSkipped, edgesFrom_perm hp, hp.mem_iff]

/-- `DropSkips` admits one multiset. -/
theorem DropSkips.perm {H H' : LeanHeap} {a : Nat} {L₂ L₂' : List InFlight}
    (h : DropSkips H H' a L₂) (h' : DropSkips H H' a L₂') : L₂.Perm L₂' := by
  rcases h with ⟨o, o', ho, ho', rfl⟩ | ⟨F, hD, hk, hc⟩ <;>
    rcases h' with ⟨p, p', hp, hp', rfl⟩ | ⟨F', hD', hk', hc'⟩
  · rw [ho] at hp; cases hp; rw [ho'] at hp'; cases hp'; exact List.Perm.refl _
  · rw [hD'.freed a hD'.root_mem] at ho'; cases ho'
  · rw [hD.freed a hD.root_mem] at hp'; cases hp'
  · refine perm_of_count hk hk' fun x ⟨c, hx⟩ => ?_
    subst hx
    rw [hc, hc', deletionSkipped_perm (hD.perm hD')]

/-- Every entry `DropSkips` admits is a `skippedDrop`. -/
theorem DropSkips.mem {H H' : LeanHeap} {a : Nat} {L₂ : List InFlight} (h : DropSkips H H' a L₂)
    {x : InFlight} (hx : x ∈ L₂) : ∃ c, x = .skippedDrop c := by
  rcases h with ⟨o, o', -, -, rfl⟩ | ⟨F, -, hk, -⟩
  · split at hx
    · exact ⟨a, List.mem_singleton.mp hx⟩
    · cases hx
  · exact hk x hx

/-- On a deletion, `DropSkips` has `deletionSkipped` of each object's
skipped drops, for any order of the freed objects. -/
theorem DropSkips.count_eq {H H' : LeanHeap} {a : Nat} {F : List Nat} {L₂ : List InFlight}
    (h : DropSkips H H' a L₂) (hD : Deletion H a F H') (c : Nat) :
    L₂.count (.skippedDrop c) = deletionSkipped H F c := by
  rcases h with ⟨o, o', -, ho', -⟩ | ⟨F', hD', -, hc⟩
  · rw [hD.freed a hD.root_mem] at ho'; cases ho'
  · rw [hc, deletionSkipped_perm (hD'.perm hD)]

theorem DropSkips.append_eq_nil {H H' : LeanHeap} {a : Nat} {L₂ L₃ : List InFlight}
    (h : DropSkips H H' a L₂) (h' : DropSkips H H' a (L₂ ++ L₃)) : L₃ = [] :=
  eq_nil_of_perm_append (h.perm h')

/-- `IncEachSkips` admits one multiset. -/
theorem IncEachSkips.perm {H : LeanHeap} {ws : List Nat} {L₃ L₃' : List InFlight}
    (h : IncEachSkips H ws L₃) (h' : IncEachSkips H ws L₃') : L₃.Perm L₃' :=
  perm_of_count h.1 h'.1 fun x ⟨c, hx⟩ => by subst hx; rw [h.2, h'.2]

/-- `FreshDropSkips` admits one multiset. -/
theorem FreshDropSkips.perm {H H' : LeanHeap} {a r : Nat} {L₂ L₂' : List InFlight}
    (h : FreshDropSkips H H' a r L₂) (h' : FreshDropSkips H H' a r L₂') : L₂.Perm L₂' := by
  obtain ⟨o, ho, hS⟩ := h
  obtain ⟨o', ho', hS'⟩ := h'
  rw [ho] at ho'; cases ho'
  exact hS.perm hS'

theorem FreshDropSkips.append_eq_nil {H H' : LeanHeap} {a r : Nat} {L₂ L₃ : List InFlight}
    (h : FreshDropSkips H H' a r L₂) (h' : FreshDropSkips H H' a r (L₂ ++ L₃)) : L₃ = [] :=
  eq_nil_of_perm_append (h.perm h')

/-- `ArraySharedSkips` admits one multiset. -/
theorem ArraySharedSkips.perm {H H' : LeanHeap} {a r : Nat} {L₂ L₂' : List InFlight}
    (h : ArraySharedSkips H H' a r L₂) (h' : ArraySharedSkips H H' a r L₂') : L₂.Perm L₂' := by
  obtain ⟨o, ho, L₃, L₄, hI, hS, hp⟩ := h
  obtain ⟨o', ho', L₃', L₄', hI', hS', hp'⟩ := h'
  rw [ho] at ho'; cases ho'
  exact hp.trans ((List.Perm.append (hI.perm hI') (hS.perm hS')).trans hp'.symm)

theorem ArraySharedSkips.append_eq_nil {H H' : LeanHeap} {a r : Nat} {L₂ L₃ : List InFlight}
    (h : ArraySharedSkips H H' a r L₂) (h' : ArraySharedSkips H H' a r (L₂ ++ L₃)) : L₃ = [] :=
  eq_nil_of_perm_append (h.perm h')

/-- `CopyArraySkips` admits one multiset. -/
theorem CopyArraySkips.perm {H H' : LeanHeap} {a r : Nat} {L₂ L₂' : List InFlight}
    (h : CopyArraySkips H H' a r L₂) (h' : CopyArraySkips H H' a r L₂') : L₂.Perm L₂' := by
  obtain ⟨oa, ha, h1, h2⟩ := h
  obtain ⟨oa', ha', h1', h2'⟩ := h'
  rw [ha] at ha'; cases ha'
  by_cases e : oa.1.rc = 1
  · rw [h1 e, h1' e]
  · exact (h2 e).perm (h2' e)

theorem CopyArraySkips.append_eq_nil {H H' : LeanHeap} {a r : Nat} {L₂ L₃ : List InFlight}
    (h : CopyArraySkips H H' a r L₂) (h' : CopyArraySkips H H' a r (L₂ ++ L₃)) : L₃ = [] :=
  eq_nil_of_perm_append (h.perm h')

/-- `EnsureSkips` admits one multiset. -/
theorem EnsureSkips.perm {H H' : LeanHeap} {a r : Nat} {L₂ L₂' : List InFlight}
    (h : EnsureSkips H H' a r L₂) (h' : EnsureSkips H H' a r L₂') : L₂.Perm L₂' := by
  obtain ⟨oa, ha, h1, h2⟩ := h
  obtain ⟨oa', ha', h1', h2'⟩ := h'
  rw [ha] at ha'; cases ha'
  by_cases e : oa.1.rc = 1
  · rw [h1 e, h1' e]
  · exact (h2 e).perm (h2' e)

theorem EnsureSkips.append_eq_nil {H H' : LeanHeap} {a r : Nat} {L₂ L₃ : List InFlight}
    (h : EnsureSkips H H' a r L₂) (h' : EnsureSkips H H' a r (L₂ ++ L₃)) : L₃ = [] :=
  eq_nil_of_perm_append (h.perm h')

/-! ## The drops -/

/-- The ledger of `skippedDrop` entries on `c` is their count. -/
theorem ledgerAt_eq_count_skippedDrop {L : List InFlight} (h : ∀ x ∈ L, ∃ c, x = .skippedDrop c)
    (c : Nat) : ledgerAt L c = (L.count (.skippedDrop c) : Int) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨d, rfl⟩ := h x List.mem_cons_self
    rw [ledgerAt_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.count_cons]
    by_cases e : d = c
    · subst e; simp [InFlight.target, InFlight.weight]; omega
    · simp [InFlight.target, e]

section Drops

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a : Nat}
  {V V' : AllocView} {rd rd' : ByteReader}

/-- `GlobalInv.decRef` with its skips exact (`DropSkips`). -/
theorem GlobalInv.decRef_skips (h : GlobalInv V held L D) (ha : 1 ≤ held a)
    (hL : ∀ F H', Deletion V.heap a F H' → ∀ x ∈ L,
      (x.target ∈ F → x.src.isSome) ∧ ∀ c ∈ F, x.src ≠ some c)
    (hd : DecRef a V rd (.ok (V', rd'))) :
    ∃ L₂, DropSkips V.heap V'.heap a L₂ ∧
      (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧ (rawCount oc.1.rc).isSome) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D := by
  obtain ⟨o, ho, hm⟩ := hd
  split at hm
  · next rc' hdec =>
    obtain ⟨L₂, hL₂e, hL₂, hG⟩ := h.1.dropLive ho ha hdec
    have hk : ∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome := fun x hx => ⟨a, o, hL₂ x hx, ho, by
      subst hL₂e; split at hx
      · next hy => exact hy.1
      · cases hx⟩
    split at hm
    · next he =>
      obtain ⟨rfl, rfl⟩ := hm
      rw [he, LeanHeap.setRc_self ho] at hG
      refine ⟨L₂, .inl ⟨o, o, ho, ho, ?_⟩, hk, hG, h.2⟩
      rw [hL₂e, he]
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ho] at h₀; cases h₀
      refine ⟨L₂, .inl ⟨o, ({ o.1 with rc := rc' }, o.2), ho, by simp [LeanHeap.setRc, ho], hL₂e⟩,
        hk, hG, h.2⟩
  · obtain ⟨F, H', hDel, rfl, -⟩ := hm
    obtain ⟨hDF, L₂, hL₂, hcnt, hG⟩ := h.1.deletion hDel ha (hL F H' hDel)
    have hk : ∀ x ∈ L₂, ∃ c, x = .skippedDrop c := fun x hx =>
      let ⟨c, _, e, _⟩ := hL₂ x hx; ⟨c, e⟩
    refine ⟨L₂, .inr ⟨F, hDel, hk, fun c => ?_⟩, fun x hx => ?_, hG, fun c hc => ?_⟩
    · have e := ledgerAt_eq_count_skippedDrop hk c
      unfold deletionSkipped
      cases hoc : V.heap c with
      | none =>
        exact List.count_eq_zero_of_not_mem fun hm => by
          obtain ⟨d, od, e1, -, e2, -⟩ := hL₂ _ hm
          cases e1; rw [hoc] at e2; cases e2
      | some oc =>
        have k := hcnt c oc hoc
        simp only [Option.map_some, Option.getD_some]
        split <;> split at k <;> (try contradiction) <;> omega
    · obtain ⟨c, oc, h1, -, h2, h3, -⟩ := hL₂ x hx
      exact ⟨c, oc, h1, h2, h3⟩
    · obtain ⟨n, hn⟩ := h.2 c hc
      exact ⟨n, List.mem_filter.mpr ⟨hn, by simp [hDF c hc]⟩⟩

/-- `DropPreGlobal.decRef` with its skips exact (`DropSkips`). -/
theorem DropPreGlobal.decRef_skips (h : DropPreGlobal A held own L D a V rd)
    (hd : DecRef a V rd (.ok (V', rd'))) :
    ∃ L₂, DropSkips V.heap V'.heap a L₂ ∧
      (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D ∧
      (∀ q, own q - single a q ≤ held q - single a q) ∧
      ∀ c, (V.heap c).isSome → V'.heap c = none →
        held c = single a c ∧
        (∀ b ob, V.heap b = some ob → (V'.heap b).isSome → ob.2.refs.count c = L.count (.stale b c)) ∧
        ∀ S', Support V'.heap S' →
          (edgesFrom V'.heap S' c : Int) + (held c - single a c : Nat) + ledgerAt (L ++ L₂) c = 0 := by
  obtain ⟨L₂, hS, hL₂, hG⟩ := h.1.decRef_skips h.held_pos (fun _ _ hD => h.2.2.2.1.deletion hD) hd
  refine ⟨L₂, hS, hL₂, hG, fun q => Nat.sub_le_sub_right (h.2.1 q) _, fun c hc hc' => ?_⟩
  have hzero : ∀ S', Support V'.heap S' →
      (edgesFrom V'.heap S' c : Int) + (held c - single a c : Nat) + ledgerAt (L ++ L₂) c = 0 :=
    fun S' hS' => (hG.1.unref (.inr hc')).balance hS' (hG.1.stale_le · c)
  obtain ⟨o, ho, hm⟩ := hd
  split at hm
  · -- no deletion: nothing is freed
    exfalso
    split at hm
    · obtain ⟨rfl, -⟩ := hm; rw [hc'] at hc; cases hc
    · obtain ⟨o₀, -, rfl, -, -⟩ := hm
      simp only [LeanHeap.setRc] at hc'
      split at hc'
      · next e => subst e; rw [ho] at hc'; cases hc'
      · rw [hc'] at hc; cases hc
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    have hcF : c ∈ F := Classical.byContradiction fun hcF => by
      obtain ⟨oc, hoc⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨rc', -, h'⟩ := hD.survivors c oc hoc hcF
      simp only at hc'; rw [hc'] at h'; cases h'
    obtain ⟨h1, -, h3, -⟩ := h.freed hD hcF
    refine ⟨h1, fun b ob hb hb' => h3 b ob hb fun hbF => ?_, hzero⟩
    simp only [hD.freed b hbF] at hb'; cases hb'

/-- `DropPreGlobal.decRefCold` with its skips exact (`DropSkips`). -/
theorem DropPreGlobal.decRefCold_skips (h : DropPreGlobal A held own L D a V rd)
    (hroot : ∀ o, V.heap a = some o → o.1.rc = 1 ∨ o.1.rc < 0)
    (hd : DecRefCold a V rd (.ok (V', rd'))) :
    ∃ L₂, DropSkips V.heap V'.heap a L₂ ∧
      (∀ x ∈ L₂, ∃ c oc, x = .skippedDrop c ∧ V.heap c = some oc ∧
        (rawCount oc.1.rc).isSome) ∧
      GlobalInv V' (fun c => held c - single a c) (L ++ L₂) D ∧
      ∀ q, own q - single a q ≤ held q - single a q :=
  let ⟨L₂, h0, h1, h2, h3, _⟩ := h.decRef_skips (DecRefCold.toDecRef hroot hd)
  ⟨L₂, h0, h1, h2, h3⟩

end Drops

/-! ## The scalar copies and their `ensure_exclusive` -/

section Scalar

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a r cap : Nat} {o : Obj}
  {V V' : AllocView} {rd rd₁ rd' : ByteReader} {E : RuntimeEnv A}

/-- `freshThenDropGlobal` with its skips exact (`FreshDropSkips`). -/
theorem freshThenDrop_skips (h : DropPreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hf : V.FreshBlock E o.extent r) (hw : WritesOnly rd rd₁ r o.extent) (ho : ObjAt A rd₁ r o)
    (hrefs : o.2.refs = []) (hrc : o.1.rc = 1)
    (hd : DecRef a (V.addObj r o) rd₁ (.ok (V', rd'))) :
    V.heap r = none ∧ a ≠ r ∧ ∃ L₂, FreshDropSkips V.heap V'.heap a r L₂ ∧
      (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some o ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  obtain ⟨hrnone, har, -, -, -, -, hr', -⟩ := freshThenDropGlobal h hext hf hw ho hrefs hrc hd
  have hown₀ := h.2.1
  obtain ⟨-, -, h₁⟩ := h.addFresh hext hf hw ho hrefs hrc
  have hUr := h.1.1.unref (.inr hrnone)
  obtain ⟨L₂, hS, hL₂, hG, hown, -⟩ := h₁.decRef_skips hd
  have hheld : held r = 0 := hUr.1
  have hownr : own r = 0 := by have := hown₀ r; omega
  have hrD : r ∉ D := fun hm => by
    obtain ⟨_, e⟩ := h.1.1.deleting_live hm; rw [hrnone] at e; cases e
  have hsr : single a r = 0 := single_ne (Ne.symm har)
  have hstale : StaleOnly (L ++ L₂) r :=
    hG.1.staleOnly_append hr' hrD hrc (by simp [hheld, hsr]) hUr.2.1
      (fun x hx => by obtain ⟨c, _, rfl, -⟩ := hL₂ x hx; rfl)
  have hx := hG.exclusive (own := fun c => own c + single r c - single a c) hown
    (by simp [hownr, hsr]) hstale hr' hrc
  exact ⟨hrnone, har, L₂, ⟨o, hr', hS⟩, fun x hx => let ⟨c, _, e, _⟩ := hL₂ x hx; ⟨c, e⟩,
    hG, hown, hr', hx⟩

/-- `CopySarrayPreGlobal.copy` with its skips exact (`FreshDropSkips`). -/
theorem CopySarrayPreGlobal.copy_skips (h : CopySarrayPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopySarray E a cap V rd (.ok (r, V', rd'))) :
    ∃ hdr cap0 data, V.heap a = some (hdr, .sarray cap0 data) ∧ V.heap r = none ∧ a ≠ r ∧
      ∃ L₂, FreshDropSkips V.heap V'.heap a r L₂ ∧ (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some (copySarrayObj hdr cap data) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  obtain ⟨hdr, cap0, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  exact ⟨hdr, cap0, data, ha, freshThenDrop_skips h.2 hext hf hw ho
    (by simp [copySarrayObj, ObjBody.refs, ObjBody.fields]) rfl hd⟩

/-- `CopyStringPreGlobal.copy` with its skips exact (`FreshDropSkips`). -/
theorem CopyStringPreGlobal.copy_skips (h : CopyStringPreGlobal A held own L D a cap V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hc : CopyString E a cap V rd (.ok (r, V', rd'))) :
    ∃ hdr cap0 len data, V.heap a = some (hdr, .string cap0 len data) ∧ V.heap r = none ∧ a ≠ r ∧
      ∃ L₂, FreshDropSkips V.heap V'.heap a r L₂ ∧ (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some (copyStringObj hdr cap len data) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  obtain ⟨hdr, cap0, len, data, ha, hf, rd₁, hw, ho, hd⟩ := hc
  exact ⟨hdr, cap0, len, data, ha, freshThenDrop_skips h.2 hext hf hw ho
    (by simp [copyStringObj, ObjBody.refs, ObjBody.fields]) rfl hd⟩

/-- `SarrayEnsureExclusivePreGlobal.facts` with its skips exact
(`EnsureSkips`). -/
theorem SarrayEnsureExclusivePreGlobal.facts_skips
    (h : SarrayEnsureExclusivePreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (he : SarrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    ∃ L₂, EnsureSkips V.heap V'.heap a r L₂ ∧ (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r ∧
      ∃ hdr cap data, V.heap a = some (hdr, .sarray cap data) ∧
        (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd ∧ L₂ = []) ∧
        (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copySarrayObj hdr cap data)) := by
  obtain ⟨hG, hown, ha, hdr, cap, data, ho, hx, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · next hrc =>
    cases hm
    refine ⟨[], ⟨_, ho, fun _ => rfl, fun e => absurd hrc e⟩, (fun _ h => by cases h), ?_, ?_, ?_,
      hdr, cap, data, ho, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd hrc e⟩
    · simp only [List.append_nil, add_single_sub_single]; exact hG
    · intro q; have := hown q; omega
    · simp only [List.append_nil, add_single_sub_single]; exact hG.exclusive hown ha (hx hrc).1 ho hrc
  · next hrc =>
    obtain ⟨hdr', cap0, data', ha', hrn, -, L₂, hS, hL₂, hG', hown', hr, hx'⟩ :=
      (hc hrc).copy_skips hext hm
    rw [ho] at ha'; cases ha'
    exact ⟨L₂, ⟨_, ho, fun e => absurd e hrc, fun _ => hS⟩, hL₂, hG', hown', hx', hdr, cap, data,
      ho, fun e => absurd e hrc, fun _ => ⟨hrn, hr⟩⟩

/-- `StringEnsureExclusivePreGlobal.facts` with its skips exact
(`EnsureSkips`). -/
theorem StringEnsureExclusivePreGlobal.facts_skips
    (h : StringEnsureExclusivePreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (he : StringEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    ∃ L₂, EnsureSkips V.heap V'.heap a r L₂ ∧ (∀ x ∈ L₂, ∃ c, x = .skippedDrop c) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r ∧
      ∃ hdr cap len data, V.heap a = some (hdr, .string cap len data) ∧
        (hdr.rc = 1 → r = a ∧ V' = V ∧ rd' = rd ∧ L₂ = []) ∧
        (hdr.rc ≠ 1 → V.heap r = none ∧ V'.heap r = some (copyStringObj hdr cap len data)) := by
  obtain ⟨hG, hown, ha, hdr, cap, len, data, ho, hx, hc⟩ := h
  obtain ⟨o, ho', hm⟩ := he
  rw [ho] at ho'; cases ho'
  split at hm
  · next hrc =>
    cases hm
    refine ⟨[], ⟨_, ho, fun _ => rfl, fun e => absurd hrc e⟩, (fun _ h => by cases h), ?_, ?_, ?_,
      hdr, cap, len, data, ho, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd hrc e⟩
    · simp only [List.append_nil, add_single_sub_single]; exact hG
    · intro q; have := hown q; omega
    · simp only [List.append_nil, add_single_sub_single]; exact hG.exclusive hown ha (hx hrc).1 ho hrc
  · next hrc =>
    obtain ⟨hdr', cap0, len', data', ha', hrn, -, L₂, hS, hL₂, hG', hown', hr, hx'⟩ :=
      (hc hrc).copy_skips hext hm
    rw [ho] at ha'; cases ha'
    exact ⟨L₂, ⟨_, ho, fun e => absurd e hrc, fun _ => hS⟩, hL₂, hG', hown', hx', hdr, cap, len,
      data, ho, fun e => absurd e hrc, fun _ => ⟨hrn, hr⟩⟩

end Scalar

/-! ## The array copy and `lean_ensure_exclusive_array` -/

section IncEach

variable {H : LeanHeap} {held : Nat → Nat} {D : List Nat}

/-- `GlobalCount.commitEach` with its skips exact (`IncEachSkips`). -/
theorem GlobalCount.commitEach_skips {ws : List Nat}
    (hws : ∀ w ∈ ws, w ∉ D ∧ ∃ o, H w = some o ∧ RcRange o.1.rc) :
    ∀ {L : List InFlight}, GlobalCount H held (ws.map .incPending ++ L) D →
      ∃ L₃, IncEachSkips H ws L₃ ∧ (∀ x ∈ L₃, ∃ c o, x = .skippedInc c ∧ H.incEach ws c = some o ∧
          (rcKind o.1.rc).logical = none) ∧
        GlobalCount (H.incEach ws) held (L ++ L₃) D := by
  induction ws with
  | nil =>
    intro L h
    refine ⟨[], ⟨by simp, fun c => ?_⟩, by simp, by simpa [LeanHeap.incEach_nil] using h⟩
    cases H c <;> rfl
  | cons w ws ih =>
    intro L h
    obtain ⟨hwD, o, hwo, hwr⟩ := hws w List.mem_cons_self
    have h' : GlobalCount H held (ws.map .incPending ++ (.incPending w :: L)) D :=
      h.perm List.perm_middle.symm
    obtain ⟨L₃, hI, hL₃, hG⟩ := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx)) h'
    have hw' := LeanHeap.incEach_of_some (ws := ws) hwo
    have hr' : RcRange (incIter o.1.rc (ws.count w)) := (incIter_countStep hwr _).2
    have h₂ := hG.commitPending (L := L ++ L₃) hw' hwD hr'
    rw [← LeanHeap.incEach_cons hwo] at h₂
    refine ⟨L₃ ++ List.replicate (incSkipped (incIter o.1.rc (ws.count w)) 1) (.skippedInc w),
      ⟨fun x hx => ?_, fun c => ?_⟩, fun x hx => ?_, by rw [← List.append_assoc]; exact h₂⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hI.1 x hx
      · exact ⟨w, List.eq_of_mem_replicate hx⟩
    · rw [List.count_append, hI.2 c, List.count_replicate, List.count_cons]
      by_cases hcw : c = w
      · subst hcw; simp [hwo, incEachSkipped]
      · have : (w == c) = false := beq_false_of_ne (Ne.symm hcw)
        simp [this, Ne.symm hcw]
    · rcases List.mem_append.mp hx with hx | hx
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

section Array

variable {held own : Nat → Nat} {L : List InFlight} {D : List Nat} {a r : Nat} {expand : Bool}
  {V V' : AllocView} {rd rd' : ByteReader} {E : RuntimeEnv A}

/-- `CopyArrayPreGlobal.afterInc` with the increments' skips exact
(`IncEachSkips`, on the heap with the fresh object). -/
theorem CopyArrayPreGlobal.afterInc_skips {V₂ : AllocView} {rd₁ rd₂ : ByteReader} {o : Obj}
    {hdr : ObjHdr} {cap : Nat} {elems : List Nat}
    (h : CopyArrayPreGlobal A held own L D a expand V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (ha : V.heap a = some (hdr, .array cap elems)) (h1 : hdr.rc ≠ 1)
    (hf : V.FreshBlock E o.extent r)
    (hw : WritesOnly rd rd₁ r o.extent) (hrefs : o.2.refs = (ObjBody.array cap elems).refs)
    (hrc : o.1.rc = 1) (hinc : IncEach o.2.refs (V.addObj r o) rd₁ V₂ rd₂) :
    V.heap r = none ∧ a ≠ r ∧ V₂.heap = (V.heap.set r o).incEach o.2.refs ∧
      ∃ L₃, IncEachSkips (V.heap.set r o) o.2.refs L₃ ∧
        (∀ x ∈ L₃, ∃ c oc, x = .skippedInc c ∧ V₂.heap c = some oc ∧
          (rcKind oc.1.rc).logical = none) ∧
        DropPreGlobal A (fun c => held c + single r c) (fun c => own c + single r c) (L ++ L₃) D a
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
    obtain ⟨hwD, ⟨ow, how, -⟩, -⟩ := hlive w (hrefs ▸ hw); exact ⟨hwD, by simp [how]⟩
  have hG₁ := hd.1.1.publishFresh hrnone o (by rw [hrc]; decide) hws
  obtain ⟨L₃, hI, hL₃, hG₂⟩ := hG₁.commitEach_skips (L := L) fun w hw => by
    obtain ⟨hwD, ⟨ow, how, -, hwr', -⟩, -⟩ := hlive w (hrefs ▸ hw)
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
  obtain ⟨-, -, h₂⟩ := hd.freshIncEach (own₂ := fun c => own c + single r c)
    (fun w hw => (hlive w (hrefs ▸ hw)).2) hext hrange hf hw hrc hwsR hinc hGI₂
    (fun q => Nat.add_le_add_right (hd.2.1 q) _)
    (by simp only [single_ne har, Nat.add_zero]; exact hd.2.2.1) fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · exact .inr (hL₃' x hx)
  exact ⟨hrnone, har, hH₂, L₃, hI, hL₃', h₂⟩

/-- `CopyArrayPreGlobal.copy` with its skips exact (`CopyArraySkips`):
none on the exclusive path, the increments' and the drop's on the shared
one. -/
theorem CopyArrayPreGlobal.copy_skips (h : CopyArrayPreGlobal A held own L D a expand V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hc : CopyExpandArray E a expand V rd (.ok (r, V', rd'))) :
    ∃ hdr cap elems, V.heap a = some (hdr, .array cap elems) ∧ V.heap r = none ∧ a ≠ r ∧
      ∃ L₂, CopyArraySkips V.heap V'.heap a r L₂ ∧
      (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) ∧ (hdr.rc = 1 → L₂ = []) ∧
      GlobalInv V' (fun c => held c + single r c - single a c) (L ++ L₂) D ∧
      (∀ q, own q + single r q - single a q ≤ held q + single r q - single a q) ∧
      V'.heap r = some (copyArrayObj hdr (expandCap cap expand) elems) ∧
      GlobalExclusive V'.heap (fun c => held c + single r c - single a c)
        (fun c => own c + single r c - single a c) (L ++ L₂) r := by
  obtain ⟨hdr, cap, elems, ha₀, hrnone, har, L₂₀, hk₀, h1₀, hG₀, hown', hr₀, hx₀⟩ :=
    h.copy hext hrange hc
  refine ⟨hdr, cap, elems, ha₀, hrnone, har, ?_⟩
  by_cases h1 : hdr.rc = 1
  · -- exclusive: the old lemma's list is already empty
    have e := h1₀ h1; subst e
    exact ⟨[], ⟨_, ha₀, fun _ => rfl, fun e => absurd h1 e⟩, hk₀, h1₀, hG₀, hown', hr₀, hx₀⟩
  · -- shared: the copy's edges, their increments, then the drop of `a`
    have h' := h
    obtain ⟨hG, hown₀, -, -, -, -, -, -, -, -, -, -⟩ := h
    obtain ⟨hdr', cap', elems', ha, hf, rd₁, hw, ho, hrest⟩ := hc
    rw [ha₀] at ha; cases ha
    generalize hodef : copyArrayObj hdr (expandCap cap expand) elems = o at hf hw ho hrest hr₀
    have hrefs : o.2.refs = (ObjBody.array cap elems).refs := by subst hodef; rfl
    have hrc : o.1.rc = 1 := by subst hodef; rfl
    simp only [h1, ↓reduceIte] at hrest
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    rw [← hrefs] at hinc
    obtain ⟨hex, hnr⟩ := h'.shared_fresh ha₀ h1 hrnone
    rw [← hrefs] at hex hnr
    have hwsR : ∀ w ∈ o.2.refs, Reachable V.heap (· = a) w := fun w hw =>
      .edge (.root rfl) ha₀ (hrefs ▸ hw)
    obtain ⟨-, -, hH₂, L₃, hI, hL₃, h₂⟩ :=
      CopyArrayPreGlobal.afterInc_skips h' hext hrange ha₀ h1 hf hw hrefs hrc hinc
    obtain ⟨L₄, hS₄, hL₄, hG', hown'', -⟩ := h₂.decRef_skips hdec
    obtain ⟨hV₂r, -, -, -, -⟩ := freshIncEach_heap hrc har hrnone hex hnr hwsR hrange
    rw [← hH₂] at hV₂r
    have hUr := hG.1.unref (.inr hrnone)
    have hrD : r ∉ D := fun hm => by
      obtain ⟨_, e⟩ := hG.1.deleting_live hm; rw [hrnone] at e; cases e
    have hownr : own r = 0 := by have := hown₀ r; have := hUr.1; omega
    have hsr : single a r = 0 := single_ne (Ne.symm har)
    have hheld : (fun c => held c + single r c - single a c) r = 1 := by
      simp [hUr.1, hsr]
    have hst₃ : StaleOnly (L ++ L₃) r := fun x hx hxr => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hUr.2.1 x hx hxr
      · obtain ⟨c, oc, rfl, hoc, hn⟩ := hL₃ x hx
        simp only [InFlight.target] at hxr; subst hxr
        rw [hV₂r] at hoc; cases hoc; rw [hrc] at hn; cases hn
    have hstale : StaleOnly (L ++ L₃ ++ L₄) r := hG'.1.staleOnly_append hr₀ hrD hrc hheld hst₃
      fun x hx => by obtain ⟨c, _, rfl, -⟩ := hL₄ x hx; rfl
    refine ⟨L₃ ++ L₄, ⟨_, ha₀, fun e => absurd e h1, fun _ =>
      ⟨o, hr₀, L₃, L₄, hI, hH₂ ▸ hS₄, List.Perm.refl _⟩⟩, fun x hx => ?_, fun e => absurd e h1,
      by rw [← List.append_assoc]; exact hG', hown'', hr₀, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨c, _, rfl, -⟩ := hL₃ x hx; exact ⟨c, .inl rfl⟩
      · obtain ⟨c, _, rfl, -⟩ := hL₄ x hx; exact ⟨c, .inr rfl⟩
    · rw [← List.append_assoc]
      exact hG'.exclusive hown'' (by simp [hownr, hsr]) hstale hr₀ hrc

/-- `ArrayEnsureExclusivePreGlobal.facts` with its skips exact
(`CopyArraySkips`). -/
theorem ArrayEnsureExclusivePreGlobal.facts_skips
    (h : ArrayEnsureExclusivePreGlobal A held own L D a V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (he : ArrayEnsureExclusive E a V rd (.ok (r, V', rd'))) :
    ∃ L₂, CopyArraySkips V.heap V'.heap a r L₂ ∧
      (∀ x ∈ L₂, ∃ c, x = .skippedInc c ∨ x = .skippedDrop c) ∧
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
    refine ⟨[], ⟨_, ho, fun _ => rfl, fun e => absurd hrc e⟩, (fun _ h => by cases h), ?_, ?_, ?_,
      hdr, cap, elems, ho, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd hrc e⟩
    · simp only [List.append_nil, add_single_sub_single]; exact hG
    · intro q; have := hown q; omega
    · simp only [List.append_nil, add_single_sub_single]; exact hG.exclusive hown ha (hx hrc).1 ho hrc
  · next hrc =>
    obtain ⟨hdr', cap0, elems', ha', hrn, -, L₂, hS, hL₂, -, hG', hown', hr, hx'⟩ :=
      (hc hrc).copy_skips hext hrange hm
    rw [ho] at ha'; cases ha'
    exact ⟨L₂, hS, hL₂, hG', hown', hx', hdr, cap, elems, ho, fun e => absurd e hrc,
      fun _ => ⟨hrn, by simpa [expandCap] using hr⟩⟩

end Array

end LeanObjectModel
