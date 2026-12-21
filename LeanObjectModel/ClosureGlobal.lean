/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySkips
public import LeanObjectModel.Force

/-!
# A closure's release, `fix_args` and `apply_oversat`'s arms as global steps (milestone 5)

The closure contracts of `Closure.lean` that change counts without
running code, each as one step over the global invariant (`GlobalInv`),
with the ledger it leaves exact: the ledger after the step is the one
before with the skips the step's primitives record appended, as the
transition determines them (`IncEachSkips`, `DropSkips`,
`RelySkips.lean`), the way `DropGlobal.lean` and `ArrayGlobal.lean` state
their primitives.

- **Increments of a list of references** (`IncEach`, `lean_inc` of each
  of a closure's fixed arguments): `GlobalInv.incEach_skips`. The
  references are acquired as `incPending` entries
  (`GlobalCount.acquireEach`) and committed (`GlobalCount.commitEach_skips`),
  leaving the skips of `IncEachSkips`; the thread holds one more reference
  per occurrence. `GlobalInv.commitEach_skips` commits entries already
  pending.
- **`ReleaseClosure`** (apply.cpp's release of a closure whose fixed
  arguments move to the callee): `ReleaseClosure.globalInv`. Exclusive
  (`m_rc == 1`): the closure's block is freed (`GlobalCount.freeOwned`)
  and its references become the thread's, with no entry added. Shared:
  each fixed argument incremented, then the closure dropped
  (`GlobalInv.decRef_skips`): the increments' skips, then the drop's.
  Either way the thread holds the closure's references and not the
  closure's. `ReleaseClosure.globalInv_pending` is the same step from a
  state in which the fixed arguments' references were already written
  elsewhere, awaiting their increments (`fix_args`'s fresh closure).
- **`FixArgs`** (`fix_args`): the fresh closure holds the fixed
  arguments (pending, as `incPending` entries, `GlobalCount.fillFresh`)
  and the new ones (moved from the thread), then the old closure is
  released: `FixArgs.globalInv`.
- **`OverCall`'s arms** (`apply_oversat` and `lean_apply_m` before the
  call): the release (`OverCall.globalInv_release`), the exclusive
  closure's block retired with its references moved to the thread
  (`OverCall.globalInv_retire`, no entry added), and the shared closure's
  increments, the closure kept (`OverCall.globalInv_shared`); and
  `OverReturn`'s after it: nothing, the retired block freed, or the kept
  closure dropped (`OverReturn.globalInv_release`, `_retired`, `_shared`).
  `DecEach` (`lean_apply`'s drops of erased arguments, a sequence of
  drops each in its own domain) is `CallGlobal.lean`'s
  (`DecEach.globalInv`).
- **Borrowed reads**: `lean_thunk_get` of a forced thunk and
  `lean_task_get` of a completed task change nothing
  (`ThunkGet.globalInv`, `TaskGet.globalInv`, `ThunkGetAny.globalInv_forced`).
  The owned `ThunkGetOwn` (the read, then a `lean_inc` of the value) is
  `CallGlobal.lean`'s (`ThunkGetOwn.globalInv_forced`).

The domains are stated over `GlobalInv` directly: the references given
up are among those the threads hold (`held`, all threads' together); an
exclusive closure's entries are `stale` edges (`StaleOnly`) and none is
from it (`x.src ≠ some f`, as `CopyArrayPreGlobal` asks of the array),
so its references are to live objects not being deleted; a shared
closure's fixed arguments are allocated, not being deleted, at counts in
`m_rc`'s range (`RcRange`), entries from it allowed, and the drop that
ends the shared release has `DropPreGlobal`'s ledger condition
(`DropLedgerOK`) on the heap after the increments. Running the
closure's code, and the calls that compose these steps with it, are not
here; a call's operations, from which a closure's code is built, keep
the invariant over a legal run (`CallGlobal.lean`, `LegalRun.callGlobal`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Acquiring, committing and settling a list of references -/

section Lists

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

/-- A thread acquires one reference per occurrence in `ws`, each to an
allocated object not being deleted, before the counts say so: one
`incPending` entry each (`GlobalCount.acquire`, for a list). -/
theorem GlobalCount.acquireEach (h : GlobalCount H held L D) {ws : List Nat}
    (hws : ∀ w ∈ ws, w ∉ D ∧ (H w).isSome) :
    GlobalCount H (fun c => held c + ws.count c) (ws.map .incPending ++ L) D := by
  refine h.ledger (fun c => ?_) (fun c hc hU => ?_) (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_map_incPending]; push_cast; omega
  · have hcn : c ∉ ws := fun hm => by
      obtain ⟨hcD, hcl⟩ := hws c hm
      rcases hc with hc | hc
      · exact hcD hc
      · rw [hc] at hcl; cases hcl
    refine hU.of_ledger (by simp [List.count_eq_zero_of_not_mem hcn]) (fun x hx hxc => ?_)
      (fun src => ?_)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact absurd (by simpa [InFlight.target] using hxc ▸ hw) hcn
      · exact .inl hx
    · rw [List.count_append, count_map_incPending_stale, Nat.zero_add]
  · rw [List.count_append, count_map_incPending_stale, Nat.zero_add]
    exact h.stale_le src c

/-- Edges written before their increments (`incPending` entries) settled
by references the thread holds: the thread's references move into the
edges, and no count changes. -/
theorem GlobalCount.settleHeld {ws : List Nat} (h : GlobalCount H held (ws.map .incPending ++ L) D)
    (hws : ∀ c, ws.count c ≤ held c) :
    GlobalCount H (fun c => held c - ws.count c) L D := by
  refine h.ledger (fun c => ?_) (fun c _ hU => ?_) (fun src c => ?_)
  · rw [ledgerAt_append, ledgerAt_map_incPending]; have := hws c; push_cast; omega
  · refine hU.of_ledger (by have := hU.1; omega) (fun x hx _ => .inl (List.mem_append_right _ hx))
      (fun src => ?_)
    rw [List.count_append, count_map_incPending_stale, Nat.zero_add]
  · have := h.stale_le src c
    rw [List.count_append, count_map_incPending_stale, Nat.zero_add] at this
    exact this

/-- A fresh object `o` at `r` (count 1, held by the allocating thread)
whose references are `ws`, written before their increments (`incPending`
entries, as `GlobalCount.publishFresh`), and `ms`, references the
thread holds moved into it (`lean_closure_set` of an owned argument). -/
theorem GlobalCount.fillFresh (h : GlobalCount H held L D) {r : Nat} (hr : H r = none) (o : Obj)
    (hrc : rawCount o.1.rc = some 1) {ws ms : List Nat} (hrefs : o.2.refs.Perm (ws ++ ms))
    (hws : ∀ w ∈ ws, w ∉ D ∧ (H w).isSome) (hms : ∀ c, ms.count c ≤ held c) :
    GlobalCount (H.set r o) (fun c => held c + single r c - ms.count c) (ws.map .incPending ++ L)
      D := by
  have hlive : ∀ w ∈ o.2.refs, w ∉ D ∧ (H w).isSome := fun w hw => by
    rcases List.mem_append.mp (hrefs.mem_iff.mp hw) with hw | hw
    · exact hws w hw
    · have := hms w; have := List.count_pos_iff.mpr hw
      obtain ⟨hwD, ow, how⟩ := h.held_live (a := w) (by omega)
      exact ⟨hwD, by simp [how]⟩
  have h₁ := (h.publishFresh hr o hrc hlive).perm (L' := ms.map .incPending ++ (ws.map .incPending ++ L))
    (by
      rw [← List.append_assoc]
      refine List.Perm.append_right _ ?_
      exact ((hrefs.map _).trans (by rw [List.map_append]; exact List.perm_append_comm)))
  exact h₁.settleHeld fun c => by have := hms c; omega

end Lists

section IncEach

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat}

/-- `IncEach ws` (`lean_inc` of each reference of `ws`) commits pending
increments of `ws`, with the skips `IncEachSkips` gives, on counts the
increments leave untracked. Each pending entry is about an allocated
object not being deleted (`GlobalCount.target_live`). -/
theorem GlobalInv.commitEach_skips {ws : List Nat} (h : GlobalInv V held (ws.map .incPending ++ L) D)
    (hr : ∀ w ∈ ws, ∀ o, V.heap w = some o → RcRange o.1.rc) (hI : IncEach ws V rd V' rd') :
    ∃ L₃, IncEachSkips V.heap ws L₃ ∧
      (∀ x ∈ L₃, ∃ c o, x = .skippedInc c ∧ V'.heap c = some o ∧ (rcKind o.1.rc).logical = none) ∧
      GlobalInv V' held (L ++ L₃) D := by
  have hws : ∀ w ∈ ws, w ∉ D ∧ ∃ o, V.heap w = some o ∧ RcRange o.1.rc := fun w hw => by
    obtain ⟨hwD, o, ho⟩ := h.1.target_live (x := .incPending w)
      (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) rfl
    exact ⟨hwD, o, ho, hr w hw o ho⟩
  obtain ⟨L₃, hI₃, hL₃, hG⟩ := h.1.commitEach_skips hws
  have hH : V'.heap = V.heap.incEach ws := by rw [hI.1]; rfl
  have hB : V'.blocks = V.blocks := by rw [hI.1]
  exact ⟨L₃, hI₃, by rw [hH]; exact hL₃, by rw [hH]; exact hG, by rw [hB]; exact h.2⟩

/-- `IncEach ws` in its domain over the global invariant (each reference
of `ws` to an allocated object not being deleted, at a count in `m_rc`'s
range): the thread acquires one reference per occurrence, and the
ledger gains exactly the skips of `IncEachSkips`. -/
theorem GlobalInv.incEach_skips {ws : List Nat} (h : GlobalInv V held L D)
    (hws : ∀ w ∈ ws, w ∉ D ∧ ∃ o, V.heap w = some o ∧ RcRange o.1.rc)
    (hI : IncEach ws V rd V' rd') :
    ∃ L₃, IncEachSkips V.heap ws L₃ ∧
      (∀ x ∈ L₃, ∃ c o, x = .skippedInc c ∧ V'.heap c = some o ∧ (rcKind o.1.rc).logical = none) ∧
      GlobalInv V' (fun c => held c + ws.count c) (L ++ L₃) D := by
  have hA := h.1.acquireEach (ws := ws) fun w hw => by
    obtain ⟨hwD, o, ho, -⟩ := hws w hw; exact ⟨hwD, by simp [ho]⟩
  exact GlobalInv.commitEach_skips ⟨hA, h.2⟩
    (fun w hw o ho => by obtain ⟨-, o', ho', hr⟩ := hws w hw; rw [ho] at ho'; cases ho'; exact hr)
    hI

end IncEach

/-! ## The ledger condition after increments -/

/-- Skipped increments on untracked counts are about no object a drop
can exhaust (`DropExhausts` asks for a tracked count), so appending them
keeps `DropLedgerOK`. -/
theorem DropLedgerOK.append_untracked {L L₃ : List InFlight} {H : LeanHeap} {a : Nat}
    (h : DropLedgerOK L H a)
    (h₃ : ∀ x ∈ L₃, ∃ c o, x = .skippedInc c ∧ H c = some o ∧ (rcKind o.1.rc).logical = none) :
    DropLedgerOK (L ++ L₃) H a := by
  intro x hx c hc
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx c hc
  · obtain ⟨c', o, rfl, ho, hn⟩ := h₃ x hx
    refine ⟨fun e => ?_, by simp [InFlight.src]⟩
    simp only [InFlight.target] at e; subst e
    cases hc with
    | mk R ho' hn' _ _ _ => rw [ho] at ho'; cases ho'; rw [hn] at hn'; cases hn'

/-! ## The release of a closure -/

section Release

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {f : Nat}

/-- An object's references, when no entry is from it and some thread
holds it, are to allocated objects not being deleted: an address
without an object, or one being deleted, is `Unreferenced`, so the edges
to it are `stale` entries, and none is from this object. -/
theorem GlobalCount.refs_live {H : LeanHeap} {D : List Nat} (h : GlobalCount H held L D) {o : Obj}
    (ho : H f = some o) (hsrc : ∀ x ∈ L, x.src ≠ some f) :
    ∀ w ∈ o.2.refs, w ∉ D ∧ ∃ ow, H w = some ow := by
  intro w hw
  have key : ¬ (w ∈ D ∨ H w = none) := fun hm => by
    have e := (h.unref hm).2.2 f o ho
    rw [List.count_eq_zero_of_not_mem (fun hm => hsrc _ hm rfl)] at e
    exact absurd (List.count_pos_iff.mpr hw) (by omega)
  refine ⟨fun hm => key (.inl hm), ?_⟩
  cases hH : H w with
  | none => exact absurd (.inr hH) key
  | some ow => exact ⟨ow, rfl⟩

/-- The free of an exclusive object `p` (count 1, entries about it only
`stale` edges, none from it) that no thread but this one holds, as one
step: its references become the thread's, with no entry added
(`GlobalCount.freeOwned`, whose `stale` corrections are empty here). -/
theorem GlobalCount.freeOwned_noSrc {H : LeanHeap} {D : List Nat} (h : GlobalCount H held L D)
    {p : Nat} {op : Obj} (hp : H p = some op) (hrc : op.1.rc = 1) (hheld : 1 ≤ held p)
    (hL : StaleOnly L p) (hsrc : ∀ x ∈ L, x.src ≠ some p) :
    p ∉ op.2.refs ∧ held p = 1 ∧ p ∉ D ∧
      GlobalCount (H.erase p) (fun c => held c + op.2.refs.count c - single p c) L D := by
  have hst0 : ∀ c, L.count (.stale p c) = 0 := fun c =>
    List.count_eq_zero_of_not_mem fun hm => hsrc _ hm rfl
  have hx := h.exclusive (own := held) (fun _ => Nat.le_refl _) hheld hL hp hrc
  have hself : op.2.refs.count p = L.count (.stale p p) := hx.2.2.2.2.2 p op hp
  have hnp : p ∉ op.2.refs := fun hm => by
    have := List.count_pos_iff.mpr hm; rw [hself, hst0] at this; omega
  have hG := h.freeOwned hp hrc hx.2.2.1 hL hself
  have hf : L.filter (fun x => x.src ≠ some p) = L :=
    List.filter_eq_self.mpr fun x hx => by simp [hsrc x hx]
  rw [hf] at hG
  refine ⟨hnp, hx.2.2.1, (h.held_live hheld).1, ?_⟩
  simpa only [hst0, Nat.sub_zero] using hG

/-- **`ReleaseClosure` from pending fixed arguments.** The closure at `f`
(the object `o`) is released, its fixed arguments' references (its
references, `o.2.refs`) already written elsewhere and awaiting their
increments (`incPending` entries, as `fix_args`'s fresh closure leaves
them). Exclusive (`m_rc == 1`, the closure's entries `stale` edges, none
from it, and `f` not among its own references): the closure's block is freed and its
references settle the pending entries, with no entry added. Shared: the
increments commit the pending entries (`IncEachSkips`), and the drop of
`f` adds its skips (`DropSkips`, on the heap after the increments). The
thread's reference to `f` is consumed. -/
theorem ReleaseClosure.globalInv_pending {o : Obj} (h : GlobalInv V held (o.2.refs.map .incPending ++ L) D)
    (ho : V.heap f = some o) (hf : 1 ≤ held f)
    (hex : o.1.rc = 1 → StaleOnly L f ∧ f ∉ o.2.refs ∧ ∀ x ∈ L, x.src ≠ some f)
    (hsh : o.1.rc ≠ 1 → (∀ w ∈ o.2.refs, ∀ ow, V.heap w = some ow → RcRange ow.1.rc) ∧
      DropLedgerOK L (V.heap.incEach o.2.refs) f)
    (hr : ReleaseClosure f V rd V' rd') :
    ∃ L₂, (o.1.rc = 1 → L₂ = []) ∧
      (o.1.rc ≠ 1 → ∃ L₃ L₄, IncEachSkips V.heap o.2.refs L₃ ∧
        DropSkips (V.heap.incEach o.2.refs) V'.heap f L₄ ∧ L₂ = L₃ ++ L₄) ∧
      GlobalInv V' (fun c => held c - single f c) (L ++ L₂) D := by
  obtain ⟨hdr, fn, ar, fixed, ho', hrel⟩ := hr
  rw [ho] at ho'; cases ho'
  split at hrel
  · -- exclusive: the block is freed, its references settle the pending edges
    next h1 =>
    obtain ⟨hL, hnf, hsrc⟩ := hex h1
    obtain ⟨o', n, ho', hn, rfl, -⟩ := hrel
    have hL' : StaleOnly ((ObjBody.closure fn ar fixed).refs.map .incPending ++ L) f :=
      fun x hx hxf => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
          simp only [InFlight.target] at hxf; subst hxf; exact absurd hw hnf
        · exact hL x hx hxf
    have hsrc' : ∀ x ∈ (ObjBody.closure fn ar fixed).refs.map .incPending ++ L, x.src ≠ some f :=
      fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx; simp [InFlight.src]
        · exact hsrc x hx
    obtain ⟨-, -, hfD, hG⟩ := h.1.freeOwned_noSrc ho h1 hf hL' hsrc'
    dsimp only at hG
    have hG' := hG.settleHeld (ws := (ObjBody.closure fn ar fixed).refs) fun c => by
      by_cases hc : c = f
      · subst hc; rw [List.count_eq_zero_of_not_mem hnf]; omega
      · simp only [single_ne hc]; omega
    refine ⟨[], fun _ => rfl, fun h' => absurd h1 h', ?_⟩
    refine ⟨?_, fun c hc => ?_⟩
    · simp only [AllocView.freeObj, List.append_nil]
      refine (hG'.ledger (fun c => by omega) (fun c _ hU => hU.of_ledger (by omega)
        (fun x hx _ => .inl hx) (fun _ => rfl)) (fun src c => hG'.stale_le src c))
    · obtain ⟨m, hm⟩ := h.2 c hc
      have hcf : c ≠ f := fun e => hfD (e ▸ hc)
      exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [hcf]⟩⟩
  · -- shared: the increments commit the pending edges, then `f` is dropped
    next h1 =>
    obtain ⟨hrange, hLok⟩ := hsh h1
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrel
    obtain ⟨L₃, hI₃, hL₃, hG₂⟩ := h.commitEach_skips hrange hinc
    have hH₂ : V₂.heap = V.heap.incEach (ObjBody.closure fn ar fixed).refs := by rw [hinc.1]; rfl
    have hLok₂ : DropLedgerOK (L ++ L₃) V₂.heap f := by
      rw [hH₂]; exact hLok.append_untracked fun x hx => by
        obtain ⟨c, oc, e, hoc, hn⟩ := hL₃ x hx; exact ⟨c, oc, e, hH₂ ▸ hoc, hn⟩
    obtain ⟨L₄, hD₄, -, hG'⟩ := hG₂.decRef_skips hf (fun F H' hD => hLok₂.deletion hD) hdec
    refine ⟨L₃ ++ L₄, fun h' => absurd h' h1, fun _ => ⟨L₃, L₄, hI₃, hH₂ ▸ hD₄, rfl⟩, ?_⟩
    rw [← List.append_assoc]; exact hG'

/-- **`ReleaseClosure` as one step over the global invariant.** The
threads hold a reference to the closure at `f` (the object `o`).
Exclusive (`m_rc == 1`, with only `stale` entries about it and none from
it): its block is freed and its references are the thread's, with no
entry added. Shared (its fixed arguments allocated, not being deleted,
at counts in `m_rc`'s range, and the drop's ledger condition on the heap
after the increments): each
fixed argument is incremented (`IncEachSkips`'s skips), then `f` dropped
(`DropSkips`'s). Either way the thread then holds one more reference per
occurrence among the closure's references, and none to `f` through the
one consumed. -/
theorem ReleaseClosure.globalInv (h : GlobalInv V held L D) (hf : 1 ≤ held f)
    (hex : ∀ o, V.heap f = some o → o.1.rc = 1 → StaleOnly L f ∧ ∀ x ∈ L, x.src ≠ some f)
    (hsh : ∀ o, V.heap f = some o → o.1.rc ≠ 1 →
      (∀ w ∈ o.2.refs, w ∉ D ∧ ∃ ow, V.heap w = some ow ∧ RcRange ow.1.rc) ∧
      DropLedgerOK L (V.heap.incEach o.2.refs) f)
    (hr : ReleaseClosure f V rd V' rd') :
    ∃ o, V.heap f = some o ∧ ∃ L₂, (o.1.rc = 1 → L₂ = []) ∧
      (o.1.rc ≠ 1 → ∃ L₃ L₄, IncEachSkips V.heap o.2.refs L₃ ∧
        DropSkips (V.heap.incEach o.2.refs) V'.heap f L₄ ∧ L₂ = L₃ ++ L₄) ∧
      GlobalInv V' (fun c => held c + o.2.refs.count c - single f c) (L ++ L₂) D := by
  have hr₀ := hr
  obtain ⟨hdr, fn, ar, fixed, ho, -⟩ := hr₀
  refine ⟨_, ho, ?_⟩
  have hlive : ∀ w ∈ (ObjBody.closure fn ar fixed).refs, w ∉ D ∧ ∃ ow, V.heap w = some ow := by
    by_cases h1 : hdr.rc = 1
    · exact h.1.refs_live ho (hex _ ho h1).2
    · intro w hw; obtain ⟨hwD, ow, how, -⟩ := (hsh _ ho h1).1 w hw; exact ⟨hwD, ow, how⟩
  have hA := h.1.acquireEach (ws := (ObjBody.closure fn ar fixed).refs) fun w hw => by
    obtain ⟨hwD, ow, how⟩ := hlive w hw; exact ⟨hwD, by simp [how]⟩
  have hnf : (hdr, ObjBody.closure fn ar fixed).1.rc = 1 →
      StaleOnly L f ∧ f ∉ (hdr, ObjBody.closure fn ar fixed).2.refs ∧ ∀ x ∈ L, x.src ≠ some f :=
    fun h1 => by
      obtain ⟨hL, hsrc⟩ := hex _ ho h1
      exact ⟨hL, (h.1.freeOwned_noSrc ho h1 hf hL hsrc).1, hsrc⟩
  have hsh' : (hdr, ObjBody.closure fn ar fixed).1.rc ≠ 1 →
      (∀ w ∈ (hdr, ObjBody.closure fn ar fixed).2.refs, ∀ ow, V.heap w = some ow →
        RcRange ow.1.rc) ∧
      DropLedgerOK L (V.heap.incEach (hdr, ObjBody.closure fn ar fixed).2.refs) f := fun h1 => by
    obtain ⟨hw, hLok⟩ := hsh _ ho h1
    refine ⟨fun w hm ow how => ?_, hLok⟩
    obtain ⟨-, ow', how', hrr⟩ := hw w hm
    rw [how] at how'; cases how'; exact hrr
  exact ReleaseClosure.globalInv_pending ⟨hA, h.2⟩ ho (by omega) hnf hsh' hr

end Release

/-! ## `fix_args` -/

section FixArgs

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {f : Nat}

/-- The increments of references none of which is `r`, on a heap with a
fresh object at `r`, skip as on the heap without it. -/
theorem IncEachSkips.of_set_fresh {H : LeanHeap} {r : Nat} {o : Obj} {ws : List Nat}
    {L₃ : List InFlight} (hr : H r = none) (hws : r ∉ ws) (h : IncEachSkips (H.set r o) ws L₃) :
    IncEachSkips H ws L₃ := by
  refine ⟨h.1, fun c => ?_⟩
  rw [h.2 c]
  by_cases hc : c = r
  · subst hc
    simp [LeanHeap.set, hr, List.count_eq_zero_of_not_mem hws, incEachSkipped]
  · simp [LeanHeap.set, hc]

/-- The references of `fix_args`'s fresh closure: the old closure's
(its fixed arguments that are not tagged scalars), then the new
arguments'. -/
theorem fixArgsObj_refs (fn ar : Nat) (fixed args : List Nat) :
    (fixArgsObj fn ar (fixed ++ args)).2.refs =
      (ObjBody.closure fn ar fixed).refs ++ args.filter fun w => !decide (IsScalar w) := by
  simp [fixArgsObj, ObjBody.refs, ObjBody.fields, List.filter_append]

/-- **`fix_args` as one step over the global invariant.** A fresh
closure at `r` (an address with no object: every object is at least a
header long) receives the old closure's fixed arguments and the new
arguments `args`. The new arguments' references (those that are not
tagged scalars) are the thread's, moved into the fresh closure; the
fixed arguments' edges are written before their increments, and the old
closure at `f`, which the thread holds besides, is then released
(`ReleaseClosure.globalInv_pending`, on the heap with the fresh closure):
exclusive, its references settle those edges, with no entry added;
shared, the increments commit them (`IncEachSkips`) and the drop of `f`
adds its skips (`DropSkips`, on the heap after the increments). The
thread then holds the fresh closure, and neither the new arguments'
references nor `f`'s. An exclusive `f`'s entries are `stale` edges,
none from it; a shared `f`'s fixed arguments are allocated, not being
deleted, at counts in `m_rc`'s range, and the drop's ledger condition holds on the heap the
drop runs on: after the increments, with the fresh closure at `r`. -/
theorem FixArgs.globalInv {E : RuntimeEnv A} {args : List Nat} {r : Nat}
    (h : GlobalInv V held L D) (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hargs : ∀ c, (args.filter fun w => !decide (IsScalar w)).count c + single f c ≤ held c)
    (hex : ∀ o, V.heap f = some o → o.1.rc = 1 → StaleOnly L f ∧ ∀ x ∈ L, x.src ≠ some f)
    (hsh : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → hdr.rc ≠ 1 →
      (∀ w ∈ (ObjBody.closure fn ar fixed).refs,
        w ∉ D ∧ ∃ ow, V.heap w = some ow ∧ RcRange ow.1.rc) ∧
      DropLedgerOK L
        ((V.heap.set r (fixArgsObj fn ar (fixed ++ args))).incEach (ObjBody.closure fn ar fixed).refs) f)
    (hr : FixArgs E f args V rd (.ok (r, V', rd'))) :
    ∃ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) ∧ V.heap r = none ∧
      ∃ L₂, (hdr.rc = 1 → L₂ = []) ∧
        (hdr.rc ≠ 1 → ∃ L₃ L₄, IncEachSkips V.heap (ObjBody.closure fn ar fixed).refs L₃ ∧
          DropSkips ((V.heap.set r (fixArgsObj fn ar (fixed ++ args))).incEach
            (ObjBody.closure fn ar fixed).refs) V'.heap f L₄ ∧ L₂ = L₃ ++ L₄) ∧
        GlobalInv V' (fun c => held c + single r c -
          (args.filter fun w => !decide (IsScalar w)).count c - single f c) (L ++ L₂) D := by
  obtain ⟨hdr, fn, ar, fixed, ho, hfr, rd₁, -, -, hrel⟩ := hr
  have hrn : V.heap r = none := hfr.heap_none hext
  have hrf : r ≠ f := fun e => by rw [e, ho] at hrn; cases hrn
  have hf : 1 ≤ held f := by have := hargs f; simp only [single_self] at this; omega
  have hlive : ∀ w ∈ (ObjBody.closure fn ar fixed).refs, w ∉ D ∧ ∃ ow, V.heap w = some ow := by
    by_cases h1 : hdr.rc = 1
    · exact h.1.refs_live ho (hex _ ho h1).2
    · intro w hw; obtain ⟨hwD, ow, how, -⟩ := (hsh _ _ _ _ ho h1).1 w hw; exact ⟨hwD, ow, how⟩
  have hrfr : r ∉ (ObjBody.closure fn ar fixed).refs := fun hm => by
    obtain ⟨-, ow, how⟩ := hlive r hm; rw [hrn] at how; cases how
  have hG₁ := h.1.fillFresh hrn (fixArgsObj fn ar (fixed ++ args)) (by simp [fixArgsObj]; decide)
    (ws := (ObjBody.closure fn ar fixed).refs) (ms := args.filter fun w => !decide (IsScalar w))
    (by rw [fixArgsObj_refs]) (fun w hw => by
      obtain ⟨hwD, ow, how⟩ := hlive w hw; exact ⟨hwD, by simp [how]⟩)
    (fun c => by have := hargs c; omega)
  have hGI₁ : GlobalInv (V.addObj r (fixArgsObj fn ar (fixed ++ args)))
      (fun c => held c + single r c - (args.filter fun w => !decide (IsScalar w)).count c)
      ((ObjBody.closure fn ar fixed).refs.map .incPending ++ L) D :=
    ⟨hG₁, fun c hc => by obtain ⟨m, hm⟩ := h.2 c hc; exact ⟨m, List.mem_cons_of_mem _ hm⟩⟩
  have ho₁ : (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap f =
      some (hdr, .closure fn ar fixed) := by
    simp [AllocView.addObj, LeanHeap.set, Ne.symm hrf, ho]
  have hnf : (hdr, ObjBody.closure fn ar fixed).1.rc = 1 →
      StaleOnly L f ∧ f ∉ (hdr, ObjBody.closure fn ar fixed).2.refs ∧ ∀ x ∈ L, x.src ≠ some f :=
    fun h1 => by
      obtain ⟨hL, hsrc⟩ := hex _ ho h1
      exact ⟨hL, (h.1.freeOwned_noSrc ho h1 hf hL hsrc).1, hsrc⟩
  have hsh₁ : (hdr, ObjBody.closure fn ar fixed).1.rc ≠ 1 →
      (∀ w ∈ (hdr, ObjBody.closure fn ar fixed).2.refs, ∀ ow,
        (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap w = some ow → RcRange ow.1.rc) ∧
      DropLedgerOK L ((V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap.incEach
        (hdr, ObjBody.closure fn ar fixed).2.refs) f := fun h1 => by
    obtain ⟨hrange, hLok⟩ := hsh hdr fn ar fixed ho h1
    refine ⟨fun w hw ow how => ?_, hLok⟩
    have hwr : w ≠ r := fun e => hrfr (e ▸ hw)
    simp only [AllocView.addObj, LeanHeap.set, hwr, ite_false] at how
    obtain ⟨-, ow', how', hrr⟩ := hrange w hw
    rw [how] at how'; cases how'; exact hrr
  obtain ⟨L₂, h₁, h₂, hG⟩ := ReleaseClosure.globalInv_pending hGI₁ ho₁
    (by simp only [single_ne (Ne.symm hrf)]; have := hargs f; simp only [single_self] at this
        omega) hnf hsh₁ hrel
  refine ⟨hdr, fn, ar, fixed, ho, hrn, L₂, h₁, fun hne => ?_, hG⟩
  obtain ⟨L₃, L₄, hI₃, hD₄, e⟩ := h₂ hne
  exact ⟨L₃, L₄, hI₃.of_set_fresh hrn hrfr, hD₄, e⟩

end FixArgs

/-! ## `apply_oversat`'s and `lean_apply_m`'s arms before the call -/

section OverCall

variable {V V₀ : AllocView} {rd rd₀ : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {f : Nat} {hdr : ObjHdr} {fn ar n : Nat} {fixed : List Nat}

/-- `lean_apply_m`'s arm (`f` released before the call):
`ReleaseClosure.globalInv`. -/
theorem OverCall.globalInv_release (h : GlobalInv V held L D) (hf : 1 ≤ held f)
    (hex : ∀ o, V.heap f = some o → o.1.rc = 1 → StaleOnly L f ∧ ∀ x ∈ L, x.src ≠ some f)
    (hsh : ∀ o, V.heap f = some o → o.1.rc ≠ 1 →
      (∀ w ∈ o.2.refs, w ∉ D ∧ ∃ ow, V.heap w = some ow ∧ RcRange ow.1.rc) ∧
      DropLedgerOK L (V.heap.incEach o.2.refs) f)
    (hc : OverCall true f hdr fn ar fixed n V rd V₀ rd₀) :
    ∃ o, V.heap f = some o ∧ ∃ L₂, (o.1.rc = 1 → L₂ = []) ∧
      (o.1.rc ≠ 1 → ∃ L₃ L₄, IncEachSkips V.heap o.2.refs L₃ ∧
        DropSkips (V.heap.incEach o.2.refs) V₀.heap f L₄ ∧ L₂ = L₃ ++ L₄) ∧
      GlobalInv V₀ (fun c => held c + o.2.refs.count c - single f c) (L ++ L₂) D :=
  ReleaseClosure.globalInv h hf hex hsh (by simpa only [OverCall, ite_true] using hc)

/-- `apply_oversat`'s exclusive arm: the closure's block is retired (no
longer an object, a reserved block the free after the call releases) and
its fixed arguments' references move to the thread (for the callee),
with no entry added. The thread holds `f`, whose count is the
single-threaded 1 with only `stale` entries about it, and no entry is
from it. -/
theorem OverCall.globalInv_retire (h : GlobalInv V held L D)
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (h1 : hdr.rc = 1) (hf : 1 ≤ held f)
    (hL : StaleOnly L f) (hsrc : ∀ x ∈ L, x.src ≠ some f)
    (hc : OverCall false f hdr fn ar fixed n V rd V₀ rd₀) :
    GlobalInv V₀ (fun c => held c + (ObjBody.closure fn ar fixed).refs.count c - single f c) L D := by
  simp only [OverCall, h1, ite_true, Bool.false_eq_true, ite_false] at hc
  obtain ⟨-, -, rfl, -⟩ := hc
  obtain ⟨-, -, hfD, hG⟩ := h.1.freeOwned_noSrc ho h1 hf hL hsrc
  refine ⟨hG, fun c hc => ?_⟩
  obtain ⟨m, hm⟩ := h.2 c hc
  have hcf : c ≠ f := fun e => hfD (e ▸ hc)
  exact ⟨m, List.mem_filter.mpr ⟨hm, by simp [hcf]⟩⟩

/-- `apply_oversat`'s shared arm: each fixed argument is incremented (for
the callee), the closure kept until after the call; the ledger gains
exactly `IncEachSkips`'s skips. The fixed arguments are allocated, not
being deleted, at counts in `m_rc`'s range. -/
theorem OverCall.globalInv_shared (h : GlobalInv V held L D) (h1 : hdr.rc ≠ 1)
    (hr : ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      w ∉ D ∧ ∃ ow, V.heap w = some ow ∧ RcRange ow.1.rc)
    (hc : OverCall false f hdr fn ar fixed n V rd V₀ rd₀) :
    ∃ L₃, IncEachSkips V.heap (ObjBody.closure fn ar fixed).refs L₃ ∧
      GlobalInv V₀ (fun c => held c + (ObjBody.closure fn ar fixed).refs.count c) (L ++ L₃) D := by
  simp only [OverCall, h1, ite_false, Bool.false_eq_true] at hc
  obtain ⟨L₃, hI₃, -, hG⟩ := h.incEach_skips hr hc
  exact ⟨L₃, hI₃, hG⟩

end OverCall

/-! ## What `apply_oversat` does with the closure after the call -/

section OverReturn

variable {V V' : AllocView} {rd rd' rd₀ : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {f : Nat} {hdr : ObjHdr} {n : Nat}

/-- `lean_apply_m`'s arm (`f` released before the call): nothing. -/
theorem OverReturn.globalInv_release (h : GlobalInv V held L D)
    (hc : OverReturn true f hdr n rd₀ V rd V' rd') : GlobalInv V' held L D := by
  simp only [OverReturn, ite_true] at hc
  obtain ⟨rfl, -⟩ := hc; exact h

/-- `apply_oversat`'s exclusive arm: the retired block is freed; no
object, count or entry changes (the invariant reads no pending block). -/
theorem OverReturn.globalInv_retired (h : GlobalInv V held L D) (h1 : hdr.rc = 1)
    (hc : OverReturn false f hdr n rd₀ V rd V' rd') : GlobalInv V' held L D := by
  simp only [OverReturn, h1, ite_true, Bool.false_eq_true, ite_false] at hc
  obtain ⟨-, -, rfl, -⟩ := hc
  exact h.freePending _

/-- `apply_oversat`'s shared arm: the closure kept over the call is
dropped (`GlobalInv.decRef_skips`, with `DropSkips`'s entries). -/
theorem OverReturn.globalInv_shared (h : GlobalInv V held L D) (h1 : hdr.rc ≠ 1)
    (hf : 1 ≤ held f) (hL : DropLedgerOK L V.heap f)
    (hc : OverReturn false f hdr n rd₀ V rd V' rd') :
    ∃ L₂, DropSkips V.heap V'.heap f L₂ ∧
      GlobalInv V' (fun c => held c - single f c) (L ++ L₂) D := by
  simp only [OverReturn, h1, ite_false, Bool.false_eq_true] at hc
  obtain ⟨L₂, hD, -, hG⟩ := h.decRef_skips hf (fun F H' hD => hL.deletion hD) hc
  exact ⟨L₂, hD, hG⟩

end OverReturn

/-! ## Borrowed reads of a thunk's and a task's value -/

section Reads

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {t r : Nat}

/-- `lean_thunk_get` of a forced thunk returns its value borrowed and
changes nothing: the invariant and the ledger are unchanged. -/
theorem ThunkGet.globalInv (h : GlobalInv V held L D) (hg : ThunkGet t V rd (.ok (r, V', rd'))) :
    GlobalInv V' held L D := by
  obtain ⟨-, -, -, -, -, rfl, -⟩ := hg; exact h

/-- `lean_task_get` of a completed task returns its value borrowed and
changes nothing. -/
theorem TaskGet.globalInv (h : GlobalInv V held L D) (hg : TaskGet t V rd (.ok (r, V', rd'))) :
    GlobalInv V' held L D := by
  obtain ⟨-, -, -, -, rfl, -⟩ := hg; exact h

/-- `lean_thunk_get` in `ThunkGetAny`'s form, on a forced thunk
(`ThunkGetPre`): `ThunkGet.globalInv`. Forcing an unforced thunk runs
its closure's code, which is not a step here. -/
theorem ThunkGetAny.globalInv_forced {S : CodeSpecs} {E : RuntimeEnv A} (h : GlobalInv V held L D)
    (hpre : ThunkGetPre t V) (hg : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    GlobalInv V' held L D := by
  obtain ⟨hdr, size, v, c, ht, hv⟩ := hpre
  obtain ⟨hdr', size', v', c', ht', hg⟩ := hg
  rw [ht] at ht'; cases ht'
  simp only [hv, ite_false] at hg
  exact ThunkGet.globalInv h hg

end Reads

end LeanObjectModel
