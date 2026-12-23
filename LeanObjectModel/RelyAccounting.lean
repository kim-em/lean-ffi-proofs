/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps

/-!
# Per-call accounting on the objects a call writes (milestone 5)

`Interference.lean` states the per-call ownership ledger (`CallBalanced`,
`CountsFollow`, accumulated by `CallRun`), and `RelySteps.lean` the
runtime's RC primitives as whole steps (`Prim`) and a call's run among
other threads (`GRun`). This file derives the ledger for each primitive
with the objects it writes, and accumulates it over a run.

**Owning edges.** `CallBalanced` counts physical slots (`edgesFrom`).
An edge with a `stale` entry in the ledger is not owned by its object:
its ownership is elsewhere and no count was written for it. A free
(`lean_free_object`, `mi_free`) hands the thread only the edges of the
freed object that are not `stale` (`Prim.freeObject`'s produced
references), so with physical slots the free of an object holding a
`stale` edge to `b` would record a release of `b` that the thread never
made. That is wrong as ownership accounting whatever `b`'s count; the
counts expose it when `b` survives at a tracked count, which then does
not move (`tests/LeanObjectModelTests/RelyAccounting.lean` has such a
free, which physical-only accounting cannot meet; at a persistent or
otherwise untracked count `CountsFollow` alone would not catch it). `ownedEdgesFrom H L W a` counts,
from each object at `W`, its slots to `a` less its `stale` entries to
`a` (at most the slots under the global invariant, so the difference is
exact there), and `CallOwnedBalanced` is `CallBalanced` over them, with
the ledger before and after the step. The only ledger terms it reads
are `stale src a` entries with `src ∈ W`. A step's other entries
(skipped increments and drops, pending transfers, corrections) are not
references from `W`: the logical change already counts a skipped
increment as an acquisition and a skipped drop as a release, and
`CountsFollow` lets the count stay where it skips.

**Write sets.** `WritesExactly H H' W`: `W` has no duplicates and lists
exactly the addresses whose object appears, disappears or changes body
from `H` to `H'` (`(H x).map Prod.snd ≠ (H' x).map Prod.snd`): only
bodies are compared, so an object whose count alone changes is not in
`W` (its count change is what the ledger accounts for), and one that
appears or disappears is. A transition determines its exact write set up to order
(`WritesExactly.perm`), and so the change: `StepAccounted.unique` fixes
`d` given both heaps, both ledgers and the consumed and produced
references `c` and `p` (the heaps alone do not: `lean_inc_ref_n` of a
persistent object by 1 or by 2 leaves the same heap and ledger, with
`d` 1 or 2).

**Per step** (`Prim.accounting`). Every primitive in its domain is
`StepAccounted`: for its exact write set `W`, its logical change `d`
is `CallOwnedBalanced` on `W` (consumed `c`, produced `p`), and the
physical counts of its surviving objects follow `d` by `CountStep`
(`CountsFollow`, its first disjunct). The write sets:
- `lean_inc_ref_n`, the live drop, a drop at a persistent or sticky
  count, `ensure_exclusive` of an exclusive argument: none;
- a drop that frees: the objects its deletion frees (`Deletion`);
- the frees: the freed object;
- the scalar-array and string copies, and the array copy's shared path:
  the fresh result and what the final drop of the argument frees;
- the array copy's exclusive path: the fresh result and the argument.
Only the frees need the `stale` adjustment: the other steps' write sets
have no `stale` entries before or after them (a deletion's freed
objects, by `DropLedgerOK`; a fresh object, by the global invariant;
the exclusive array source, by `CopyArrayPreGlobal`, whose whole step
moves its edges with it, the intermediate `stale` copies of
`lean_copy_expand_array`'s exclusive path being internal to the step).
Where the runtime skips a write, the count lands where `CountStep`
allows none: an increment of a frozen or persistent count
(`incRefN_countStep`), a drop of a sticky, frozen, stuck or persistent
count (`decN` leaves it), the shared array copy's increments of its
elements, by `incIter`, one per occurrence of the element, then the
final drop's decrements, one per edge from what it frees, so an
element occurring `k` times in the array moves by `k` less the edges
the drop removes (`incIter_countStep`, `CountStep.trans`).

**Over a run** (`TRun.accounting`). A run's trace (`TRun`: a `GRun`
with its steps labelled, the call's or another thread's, with their
consumed and produced references and the states after them,
`GRun.iff_trace`) fixes which steps are the call's. Along it, the
call's own steps, each `StepAccounted` from its states' heaps and
ledgers, accumulate with the run's consumed and produced references
(`ARun`); other threads' steps add nothing. The initial state and the
trace together fix the accumulated change (`ARun.unique`): the trace
records each step's post-state, not the state before the first, and
without the trace the same endpoints and totals can come from
interleavings with different changes (a drop of a shared constructor
that frees it when the call's drop is the second, and not when it is
the first). Its heaps' `CallRun` follows (`ARun.callRun`).
`TRun.balanced`: for a list `W` without duplicates (with a duplicate,
the edges from it would count twice), when the call's own steps write
only within `W` and the other threads' steps keep, at each address of
`W`, its object's body (or its absence) and its `stale` entries (as
`CallRun.balanced` asks of them, a `Rely` step on `W` keeping the
bodies, `Rely.bodies`), the accumulated change is `CallOwnedBalanced`
on `W` from the run's first state to its last (`ARun.balanced`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The definitions -/

/-- The owning edges to `a` from the objects at `W`: each object's
slots to `a`, less its `stale` entries to `a` in the ledger `L` (edges
whose ownership is elsewhere, with no count written for them). An
address without an object contributes none. -/
def ownedEdgesFrom (H : LeanHeap) (L : List InFlight) (W : List Nat) (a : Nat) : Nat :=
  (W.map fun b => ((H b).map fun o => o.2.refs.count a).getD 0 - L.count (.stale b a)).sum

/-- `CallBalanced` over owning edges: the logical ownership change `own`
of a step from `H` (ledger `L`) to `H'` (ledger `L'`) that writes the
objects at `W` is, on each object, the change in the owning edges to it
from `W`, less the references the step consumed, plus those it
produced. -/
def CallOwnedBalanced (H : LeanHeap) (L : List InFlight) (H' : LeanHeap) (L' : List InFlight)
    (W : List Nat) (consumed produced : Nat → Nat) (own : Nat → Int) : Prop :=
  ∀ a, own a = (ownedEdgesFrom H' L' W a : Int) - ownedEdgesFrom H L W a - consumed a + produced a

/-- `W` is exactly the write set of the step from `H` to `H'`: no
duplicates, and an address is in `W` exactly when its object appears,
disappears or changes body. Only bodies are compared
(`(H x).map Prod.snd`): an object whose count (or other header field)
alone changes is not in `W`, its count change being what the ledger
accounts for; an object that appears (absent in `H`) or disappears
(absent in `H'`) is. -/
def WritesExactly (H H' : LeanHeap) (W : List Nat) : Prop :=
  W.Nodup ∧ ∀ x, x ∈ W ↔ (H x).map Prod.snd ≠ (H' x).map Prod.snd

/-- A step of the call, from `H` (ledger `L`) to `H'` (ledger `L'`),
consuming `consumed` and producing `produced`, has the logical change
`own`: on its exact write set, the `stale` entries from every address
outside it are kept, `own` is balanced over owning edges, and the
physical counts of the objects surviving the step follow it. -/
def StepAccounted (H : LeanHeap) (L : List InFlight) (H' : LeanHeap) (L' : List InFlight)
    (consumed produced : Nat → Nat) (own : Nat → Int) : Prop :=
  ∃ W, WritesExactly H H' W ∧ (∀ b, b ∉ W → ∀ y, L'.count (.stale b y) = L.count (.stale b y)) ∧
    CallOwnedBalanced H L H' L' W consumed produced own ∧ CountsFollow H H' own

/-! ## Owning edges -/

section Owned

variable {H H' : LeanHeap} {L L' : List InFlight} {W W' : List Nat} {a : Nat}

theorem ownedEdgesFrom_nil (H : LeanHeap) (L : List InFlight) (a : Nat) :
    ownedEdgesFrom H L [] a = 0 := rfl

theorem ownedEdgesFrom_cons (H : LeanHeap) (L : List InFlight) (b : Nat) (W : List Nat) (a : Nat) :
    ownedEdgesFrom H L (b :: W) a =
      (((H b).map fun o => o.2.refs.count a).getD 0 - L.count (.stale b a)) +
        ownedEdgesFrom H L W a := by
  simp [ownedEdgesFrom]

theorem ownedEdgesFrom_append (H : LeanHeap) (L : List InFlight) (W W' : List Nat) (a : Nat) :
    ownedEdgesFrom H L (W ++ W') a = ownedEdgesFrom H L W a + ownedEdgesFrom H L W' a := by
  simp [ownedEdgesFrom]

theorem ownedEdgesFrom_perm (h : W.Perm W') (a : Nat) :
    ownedEdgesFrom H L W a = ownedEdgesFrom H L W' a := by
  unfold ownedEdgesFrom; exact (h.map _).sum_nat

/-- Addresses without an object own no edges. -/
theorem ownedEdgesFrom_none (h : ∀ b ∈ W, H b = none) (a : Nat) : ownedEdgesFrom H L W a = 0 := by
  induction W with
  | nil => rfl
  | cons b W ih =>
    rw [ownedEdgesFrom_cons, h b List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp

/-- With no `stale` entries from `W` to `a`, the owning edges are the
physical ones. -/
theorem ownedEdgesFrom_noStale (h : ∀ b ∈ W, L.count (.stale b a) = 0) :
    ownedEdgesFrom H L W a = edgesFrom H W a := by
  induction W with
  | nil => rfl
  | cons b W ih =>
    rw [ownedEdgesFrom_cons, edgesFrom_cons, h b List.mem_cons_self,
      ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp

/-- The owning edges from `W` depend only on the bodies at `W` and their
`stale` entries. -/
theorem ownedEdgesFrom_congr
    (h : ∀ b ∈ W, (H b).map Prod.snd = (H' b).map Prod.snd ∧ L.count (.stale b a) = L'.count (.stale b a)) :
    ownedEdgesFrom H L W a = ownedEdgesFrom H' L' W a := by
  induction W with
  | nil => rfl
  | cons b W ih =>
    rw [ownedEdgesFrom_cons, ownedEdgesFrom_cons, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    obtain ⟨hb, hs⟩ := h b List.mem_cons_self
    rw [hs]
    congr 2
    cases e : H b <;> cases e' : H' b <;> rw [e, e'] at hb <;> simp_all

/-- A list without duplicates containing another splits into it and the
rest. -/
theorem ownedEdgesFrom_split (hW : W.Nodup) (hW' : W'.Nodup) (hsub : ∀ x ∈ W', x ∈ W) (a : Nat) :
    ownedEdgesFrom H L W a =
      ownedEdgesFrom H L W' a + ownedEdgesFrom H L (W.filter fun x => decide (x ∉ W')) a := by
  have h₁ : (W.filter fun x => decide (x ∈ W')).Perm W' :=
    (List.perm_ext_iff_of_nodup (hW.filter _) hW').mpr fun x => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  have h₂ := List.filter_append_perm (fun x => decide (x ∈ W')) W
  rw [← ownedEdgesFrom_perm (H := H) (L := L) h₂ a, ownedEdgesFrom_append,
    ownedEdgesFrom_perm h₁ a]
  congr 2

end Owned

/-! ## Write sets -/

/-- An exact write set is empty exactly when the step writes nothing:
every object keeps its body, and none appears or disappears. -/
theorem WritesExactly.eq_nil_iff {H H' : LeanHeap} {W : List Nat} (h : WritesExactly H H' W) :
    W = [] ↔ ∀ x, (H x).map Prod.snd = (H' x).map Prod.snd := by
  constructor
  · rintro rfl x; exact Classical.byContradiction fun hn => by simpa using (h.2 x).mpr hn
  · intro hx
    cases W with
    | nil => rfl
    | cons b W => exact absurd (hx b) ((h.2 b).mp List.mem_cons_self)

theorem WritesExactly.perm {H H' : LeanHeap} {W W' : List Nat} (h : WritesExactly H H' W)
    (h' : WritesExactly H H' W') : W.Perm W' :=
  (List.perm_ext_iff_of_nodup h.1 h'.1).mpr fun x => by rw [h.2 x, h'.2 x]

/-- The logical change is a function of the transition, its ledgers and
its consumed and produced references. -/
theorem StepAccounted.unique {H H' : LeanHeap} {L L' : List InFlight} {c p : Nat → Nat}
    {d d' : Nat → Int} (h : StepAccounted H L H' L' c p d) (h' : StepAccounted H L H' L' c p d') :
    d = d' := by
  obtain ⟨W, hW, -, hb, -⟩ := h
  obtain ⟨W', hW', -, hb', -⟩ := h'
  have hp := hW.perm hW'
  funext a
  rw [hb a, hb' a, ownedEdgesFrom_perm (H := H) (L := L) hp, ownedEdgesFrom_perm (H := H') (L := L') hp]

/-- With no `stale` entries from `W`, before or after, the owning-edge
ledger is the physical one (`CallBalanced`). -/
theorem CallOwnedBalanced.callBalanced {H H' : LeanHeap} {L L' : List InFlight} {W : List Nat}
    {c p : Nat → Nat} {d : Nat → Int} (h : CallOwnedBalanced H L H' L' W c p d)
    (h0 : ∀ b ∈ W, ∀ a, L.count (.stale b a) = 0) (h0' : ∀ b ∈ W, ∀ a, L'.count (.stale b a) = 0) :
    CallBalanced H H' W c p d := fun a => by
  rw [h a, ownedEdgesFrom_noStale fun b hb => h0 b hb a, ownedEdgesFrom_noStale fun b hb => h0' b hb a]

/-- Two stretches of a call compose on a common `W`. -/
theorem CallOwnedBalanced.trans {H₁ H₂ H₃ : LeanHeap} {L₁ L₂ L₃ : List InFlight} {W : List Nat}
    {c₁ p₁ c₂ p₂ : Nat → Nat} {d₁ d₂ : Nat → Int} (h₁ : CallOwnedBalanced H₁ L₁ H₂ L₂ W c₁ p₁ d₁)
    (h₂ : CallOwnedBalanced H₂ L₂ H₃ L₃ W c₂ p₂ d₂) :
    CallOwnedBalanced H₁ L₁ H₃ L₃ W (fun a => c₁ a + c₂ a) (fun a => p₁ a + p₂ a)
      (fun a => d₁ a + d₂ a) := by
  intro a; have := h₁ a; have := h₂ a; push_cast; omega

/-- A step that keeps the bodies and the `stale` entries at `W` does not
change a ledger over `W`. -/
theorem CallOwnedBalanced.keep_left {H H' H'' : LeanHeap} {L L' L'' : List InFlight}
    {W : List Nat} {c p : Nat → Nat} {d : Nat → Int}
    (hk : ∀ b ∈ W, (H b).map Prod.snd = (H' b).map Prod.snd ∧ ∀ a, L'.count (.stale b a) = L.count (.stale b a))
    (h : CallOwnedBalanced H' L' H'' L'' W c p d) : CallOwnedBalanced H L H'' L'' W c p d := by
  intro a
  rw [h a, ownedEdgesFrom_congr (H := H') (H' := H) (L := L') (L' := L) fun b hb =>
    ⟨(hk b hb).1.symm, (hk b hb).2 a⟩]

/-- A `Rely` step on `W` keeps the bodies at `W`. -/
theorem Rely.bodies {held : Nat → Nat} {W : List Nat} {H H' : LeanHeap}
    (h : Rely (fun a => a ∈ W) held H H') : ∀ b ∈ W, (H b).map Prod.snd = (H' b).map Prod.snd :=
  fun b hb => by
    have hs := (h b hb).1
    unfold SameShape at hs
    cases e : H b <;> cases e' : H' b <;> rw [e, e'] at hs <;> simp_all

/-! ## Counts -/

/-- A count that survives `k` drops moved by `-k` (`decN_countStep`
without the range premise). -/
theorem decN_countStep' {rc rc' : Int} {k : Nat} (h : decN rc k = some rc') :
    CountStep (rcKind rc) (rcKind rc') (-(k : Int)) := by
  apply CountArith.countStep
  unfold CountArith
  by_cases h0 : 0 < rc
  · rw [decN_st h0] at h; split at h
    · cases h; left; omega
    · cases h
  · by_cases hm : rc < 0 ∧ Layout.rcStickyDrop < rc
    · rw [decN_mt hm.1 hm.2] at h; split at h
      · cases h
        right; left; refine ⟨hm.1, hm.2, by omega, by omega, by omega⟩
      · cases h
    · rw [decN_never (by omega)] at h; cases h
      right; right; left; refine ⟨rfl, .inr ?_⟩; omega

/-- A drop that leaves its object moves the count by `-1`. -/
theorem decRef_countStep {rc rc' : Int} (h : decRef rc = some rc') :
    CountStep (rcKind rc) (rcKind rc') (-1) := by
  have : decN rc 1 = some rc' := by simpa [decN] using h
  simpa using decN_countStep' this

theorem countStep_congr {k k' : RcKind} {d d' : Int} (h : CountStep k k' d) (e : d = d') :
    CountStep k k' d' := e ▸ h

/-! ## Heap moves -/

theorem setRc_body (H : LeanHeap) (a : Nat) (rc : Int) (x : Nat) :
    ((H.setRc a rc) x).map Prod.snd = (H x).map Prod.snd := by
  unfold LeanHeap.setRc; split
  · next e => subst e; cases H x <;> rfl
  · rfl

theorem setRc_other {H : LeanHeap} {a x : Nat} (rc : Int) (h : x ≠ a) : (H.setRc a rc) x = H x := by
  simp [LeanHeap.setRc, h]

theorem stale_count_append {L L₂ : List InFlight} (h : ∀ x ∈ L₂, x.src = none) (b y : Nat) :
    (L ++ L₂).count (.stale b y) = L.count (.stale b y) := by
  rw [List.count_append, List.count_eq_zero_of_not_mem (l := L₂) fun hm => by
    have := h _ hm; simp [InFlight.src] at this]
  rfl

/-- A ledger in which nothing is a `stale` entry from `b`. -/
theorem stale_count_zero {L : List InFlight} {b : Nat} (h : ∀ x ∈ L, x.src ≠ some b) (y : Nat) :
    L.count (.stale b y) = 0 :=
  List.count_eq_zero_of_not_mem fun hm => h _ hm rfl

/-- An address without an object has no `stale` entries from it, under
the global count invariant. -/
theorem GlobalCount.stale_none {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (h : GlobalCount H held L D) {b : Nat} (hb : H b = none) (y : Nat) : L.count (.stale b y) = 0 := by
  have := h.stale_le b y; rw [hb] at this; simpa using this

/-- What a drop's domain lets it free has no `stale` entries from it. -/
theorem DropLedgerOK.noStale {L : List InFlight} {H : LeanHeap} {a c : Nat} (h : DropLedgerOK L H a)
    (hc : DropExhausts H a c) (y : Nat) : L.count (.stale c y) = 0 :=
  stale_count_zero (fun x hx => (h x hx c hc).2) y

/-! ## Each primitive's accounting -/

/-- A step's accounting on a given write set `W` (a proof device): `W`
is exact, the `stale` entries from outside `W` are kept, and the counts
of the surviving objects follow the owning-edge change on `W`. -/
def AccountedOn (H : LeanHeap) (L : List InFlight) (H' : LeanHeap) (L' : List InFlight)
    (W : List Nat) (c p : Nat → Nat) : Prop :=
  WritesExactly H H' W ∧ (∀ b, b ∉ W → ∀ y, L'.count (.stale b y) = L.count (.stale b y)) ∧
    ∀ x o o', H x = some o → H' x = some o' →
      CountStep (rcKind o.1.rc) (rcKind o'.1.rc)
        ((ownedEdgesFrom H' L' W x : Int) - ownedEdgesFrom H L W x - c x + p x)

theorem AccountedOn.stepAccounted {H H' : LeanHeap} {L L' : List InFlight} {W : List Nat}
    {c p : Nat → Nat} (h : AccountedOn H L H' L' W c p) :
    StepAccounted H L H' L' c p
      (fun x => (ownedEdgesFrom H' L' W x : Int) - ownedEdgesFrom H L W x - c x + p x) :=
  ⟨W, h.1, h.2.1, fun _ => rfl, fun x o o' ho ho' => .inl (h.2.2 x o o' ho ho')⟩

theorem refsCount_some {H : LeanHeap} {b : Nat} {body : ObjBody} (h : (H b).map Prod.snd = some body)
    (y : Nat) : ((H b).map fun o => o.2.refs.count y).getD 0 = body.refs.count y := by
  cases e : H b with
  | none => rw [e] at h; cases h
  | some o => rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; simp [h]

theorem refsCount_none {H : LeanHeap} {b : Nat} (h : H b = none) (y : Nat) :
    ((H b).map fun o => o.2.refs.count y).getD 0 = 0 := by
  simp [h]

theorem body_none_iff {H : LeanHeap} {x : Nat} : (H x).map Prod.snd = none ↔ H x = none := by
  cases H x <;> simp

/-- What a drop (`lean_dec_ref`, `lean_dec_ref_cold`) does to the heap:
nothing, a count, or a deletion freeing `F`; every other object keeps
its body, and each survivor's count follows one drop per edge from `F`
and the dropped reference. -/
theorem DropBy.facts {f : Int → Option Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hf : ∀ o, V.heap a = some o → ∀ rc', f o.1.rc = some rc' →
      CountStep (rcKind o.1.rc) (rcKind rc') (-1))
    (h : DropBy f a V rd (.ok (V', rd'))) :
    ∃ F, F.Nodup ∧ (F = [] ∨ Deletion V.heap a F V'.heap) ∧
      (∀ x, x ∈ F ↔ ((V.heap x).isSome ∧ V'.heap x = none)) ∧
      (∀ x, x ∉ F → (V'.heap x).map Prod.snd = (V.heap x).map Prod.snd) ∧
      ∀ x o o', V.heap x = some o → V'.heap x = some o' →
        CountStep (rcKind o.1.rc) (rcKind o'.1.rc) (-(edgesFrom V.heap F x : Int) - single a x) := by
  obtain ⟨o, ho, hm⟩ := h
  split at hm
  · next rc' hrc =>
    split at hm
    · next he =>
      obtain ⟨rfl, -⟩ := hm
      refine ⟨[], List.nodup_nil, .inl rfl, fun x => ?_, fun _ _ => rfl, fun x o₁ o₂ h₁ h₂ => ?_⟩
      · simp only [List.not_mem_nil, false_iff, not_and]
        intro hs hn; rw [hn] at hs; cases hs
      · rw [h₁] at h₂; cases h₂
        by_cases e : x = a
        · subst e; rw [ho] at h₁; cases h₁
          have := hf o ho rc' hrc; rw [he] at this
          simpa [edgesFrom_nil] using this
        · simpa [single_ne e, edgesFrom_nil] using countStep_refl (rcKind o₁.1.rc)
    · obtain ⟨o₀, h₀, rfl, -, -⟩ := hm
      rw [ho] at h₀; cases h₀
      refine ⟨[], List.nodup_nil, .inl rfl, fun x => ?_, fun x _ => setRc_body _ _ _ x,
        fun x o₁ o₂ h₁ h₂ => ?_⟩
      · simp only [List.not_mem_nil, false_iff, not_and]
        intro hs hn
        have := setRc_body V.heap a rc' x
        rw [show (V.heap.setRc a rc') x = none from hn] at this
        rw [body_none_iff.mp this.symm] at hs; cases hs
      · by_cases e : x = a
        · subst e; rw [ho] at h₁; cases h₁
          simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at h₂
          subst h₂
          simpa [edgesFrom_nil] using hf o ho rc' hrc
        · change V.heap.setRc a rc' x = some o₂ at h₂
          rw [setRc_other _ e, h₁] at h₂; cases h₂
          simpa [single_ne e, edgesFrom_nil] using countStep_refl (rcKind o₁.1.rc)
  · obtain ⟨F, H', hD, rfl, -⟩ := hm
    refine ⟨F, hD.nodup, .inr hD, hD.mem_iff, fun x hx => ?_, fun x o₁ o₂ h₁ h₂ => ?_⟩
    · show (H' x).map Prod.snd = _
      cases e : V.heap x with
      | none => rw [hD.absent x e]
      | some ox =>
        obtain ⟨rc', -, h'⟩ := hD.survivors x ox e hx
        rw [h']; rfl
    · change H' x = some o₂ at h₂
      have hx : x ∉ F := fun hm => by rw [hD.freed x hm] at h₂; cases h₂
      obtain ⟨rc', hk, h'⟩ := hD.survivors x o₁ h₁ hx
      rw [h'] at h₂; cases h₂
      have hxa : x ≠ a := fun e => hx (e ▸ hD.root_mem)
      simpa [single_ne hxa] using decN_countStep' hk

/-- The drop's freed objects in its own domain's ledger have no `stale`
entries from them. -/
theorem DropBy.noStale {a : Nat} {V V' : AllocView} {L : List InFlight}
    {F : List Nat} (hF : F = [] ∨ Deletion V.heap a F V'.heap) (hL : DropLedgerOK L V.heap a) :
    ∀ b ∈ F, ∀ y, L.count (.stale b y) = 0 := fun b hb y => by
  rcases hF with rfl | hD
  · cases hb
  · exact hL.noStale (hD.dropExhausts hb) y

/-- The drop of `a` (`DropBy` with a count primitive moving by one),
from a domain whose ledger condition holds (`DropLedgerOK`), with skips
appended: its write set is what its deletion frees. -/
theorem DropBy.accountedOn {f : Int → Option Int} {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    {L L₂ : List InFlight}
    (hf : ∀ o, V.heap a = some o → ∀ rc', f o.1.rc = some rc' →
      CountStep (rcKind o.1.rc) (rcKind rc') (-1))
    (h : DropBy f a V rd (.ok (V', rd'))) (hL : DropLedgerOK L V.heap a)
    (hL₂ : ∀ x ∈ L₂, x.src = none) :
    ∃ W, AccountedOn V.heap L V'.heap (L ++ L₂) W (single a) (fun _ => 0) := by
  obtain ⟨F, hnd, hF, hmem, hbody, hcnt⟩ := DropBy.facts hf h
  have hns := DropBy.noStale hF hL
  refine ⟨F, ⟨hnd, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩, fun b _ y => stale_count_append hL₂ b y,
    fun x o o' ho ho' => ?_⟩
  · obtain ⟨hs, hn⟩ := (hmem x).mp hx
    rw [hn]; cases e : V.heap x
    · rw [e] at hs; cases hs
    · simp
  · exact Classical.byContradiction fun hxF => hx (hbody x hxF).symm
  · have h1 : ownedEdgesFrom V'.heap (L ++ L₂) F x = 0 :=
      ownedEdgesFrom_none (fun b hb => ((hmem b).mp hb).2) x
    have h2 : ownedEdgesFrom V.heap L F x = edgesFrom V.heap F x :=
      ownedEdgesFrom_noStale fun b hb => hns b hb x
    refine countStep_congr (hcnt x o o' ho ho') ?_
    rw [h1, h2]; dsimp only; omega

/-- `lean_free_object` or `mi_free` of an object `p`: its write set is
`p`, and it hands the thread the edges of `p` that are not `stale`. -/
theorem FreeObject.accountedOn {p : Nat} {op : Obj} {V V' : AllocView} {rd rd' : ByteReader}
    {L : List InFlight} (hop : V.heap p = some op) (h : FreeObject p V rd (.ok (V', rd'))) :
    AccountedOn V.heap L V'.heap (L.filter fun x => x.src ≠ some p) [p] (single p)
      (fun q => op.2.refs.count q - L.count (.stale p q)) := by
  obtain ⟨o, n, -, -, rfl, -⟩ := h
  have hH : (V.freeObj p).heap = V.heap.erase p := rfl
  refine ⟨⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x => ?_⟩, fun b hb y => ?_, fun x o₁ o₂ h₁ h₂ => ?_⟩
  · rw [hH, List.mem_singleton]
    by_cases e : x = p
    · subst e; simp [LeanHeap.erase, hop]
    · simp [LeanHeap.erase, e]
  · have hbp : b ≠ p := fun e => hb (by simp [e])
    exact List.count_filter (by simp [InFlight.src, hbp])
  · rw [hH] at h₂
    have hxp : x ≠ p := fun e => by subst e; simp [LeanHeap.erase] at h₂
    simp only [LeanHeap.erase, hxp, ite_false, h₁, Option.some.injEq] at h₂; subst h₂
    have h1 : ownedEdgesFrom (V.heap.erase p) (L.filter fun x => x.src ≠ some p) [p] x = 0 :=
      ownedEdgesFrom_none (fun b hb => by simp at hb; subst hb; simp [LeanHeap.erase]) x
    have h2 : ownedEdgesFrom V.heap L [p] x = op.2.refs.count x - L.count (.stale p x) := by
      simp [ownedEdgesFrom, hop]
    rw [hH, h1, h2]
    refine countStep_congr (countStep_refl _) ?_
    rw [single_ne hxp]; dsimp only; omega

/-- `lean_inc_ref_n`: no write, `n` references produced. -/
theorem IncRefN.accountedOn {a n : Nat} {o : Obj} {V V' : AllocView} {rd rd' : ByteReader}
    {L L₂ : List InFlight} (ho : V.heap a = some o) (hr : RcRange o.1.rc)
    (h : IncRefN a n V rd (.ok (V', rd'))) (hL₂ : ∀ x ∈ L₂, x.src = none) :
    AccountedOn V.heap L V'.heap (L ++ L₂) [] (fun _ => 0) (fun q => if q = a then n else 0) := by
  obtain ⟨o₀, h₀, rfl, -, -⟩ := h
  rw [ho] at h₀; cases h₀
  refine ⟨⟨List.nodup_nil, fun x => ?_⟩, fun b _ y => stale_count_append hL₂ b y,
    fun x o₁ o₂ h₁ h₂ => ?_⟩
  · simp only [List.not_mem_nil, false_iff, ne_eq, Decidable.not_not]
    exact (setRc_body _ _ _ x).symm
  · change V.heap.setRc a (incRefN o.1.rc n) x = some o₂ at h₂
    by_cases e : x = a
    · subst e; rw [ho] at h₁; cases h₁
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at h₂; subst h₂
      simpa [ownedEdgesFrom_nil] using incRefN_countStep hr n
    · rw [setRc_other _ e, h₁] at h₂; cases h₂
      simpa [ownedEdgesFrom_nil, e] using countStep_refl (rcKind o₁.1.rc)

/-- The live drop (`lean_dec_ref` leaving the object): no write, one
reference consumed. -/
theorem DecRefLive.accountedOn {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    {L L₂ : List InFlight} (h : DecRefLive a V rd (.ok (V', rd'))) (hL₂ : ∀ x ∈ L₂, x.src = none) :
    AccountedOn V.heap L V'.heap (L ++ L₂) [] (single a) (fun _ => 0) := by
  obtain ⟨o, rc', ho, hdec, o₀, h₀, rfl, -, -⟩ := h
  rw [ho] at h₀; cases h₀
  refine ⟨⟨List.nodup_nil, fun x => ?_⟩, fun b _ y => stale_count_append hL₂ b y,
    fun x o₁ o₂ h₁ h₂ => ?_⟩
  · simp only [List.not_mem_nil, false_iff, ne_eq, Decidable.not_not]
    exact (setRc_body _ _ _ x).symm
  · change V.heap.setRc a rc' x = some o₂ at h₂
    by_cases e : x = a
    · subst e; rw [ho] at h₁; cases h₁
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at h₂; subst h₂
      simpa [ownedEdgesFrom_nil] using decRef_countStep hdec
    · rw [setRc_other _ e, h₁] at h₂; cases h₂
      simpa [ownedEdgesFrom_nil, single_ne e] using countStep_refl (rcKind o₁.1.rc)

/-- A step that changes nothing, consuming and producing the same
references. -/
theorem AccountedOn.same (H : LeanHeap) (L : List InFlight) (c : Nat → Nat) :
    AccountedOn H L H (L ++ []) [] c c := by
  refine ⟨⟨List.nodup_nil, fun x => by simp⟩, fun b _ y => by simp, fun x o o' ho ho' => ?_⟩
  rw [ho] at ho'; cases ho'
  exact countStep_congr (countStep_refl _) (by simp [ownedEdgesFrom_nil]; omega)

/-- A fresh object `o` at `r` (count 1), the increments of its
references, then the drop of `a` (the array copy's shared path; with
no references, the scalar-array and string copies): its write set is
`r` and what the drop frees. An element occurring `k` times in `o` gets
`k` increments (`incIter`), then one drop per edge to it from what the
drop frees. -/
theorem freshIncDrop_accountedOn {a r : Nat} {o : Obj} {V V₂ V' : AllocView} {rd₂ rd' : ByteReader}
    {L L₂ : List InFlight}
    (hrn : V.heap r = none) (hrc : o.1.rc = 1) (har : a ≠ r) (hnr : r ∉ o.2.refs)
    (hex : ∀ c oc, DropExhausts (V.heap.incEach o.2.refs) a c →
      V.heap.incEach o.2.refs c = some oc → r ∉ oc.2.refs)
    (hLok : DropLedgerOK L (V.heap.incEach o.2.refs) a)
    (hrange : ∀ w ∈ o.2.refs, ∀ ow, V.heap w = some ow → RcRange ow.1.rc)
    (hnoR : ∀ y, L.count (.stale r y) = 0)
    (hH₂ : V₂.heap = (V.heap.set r o).incEach o.2.refs)
    (hd : DecRef a V₂ rd₂ (.ok (V', rd'))) (hL₂ : ∀ x ∈ L₂, x.src = none) :
    ∃ W, AccountedOn V.heap L V'.heap (L ++ L₂) W (single a) (single r) := by
  have hcnt : o.2.refs.count r = 0 := List.count_eq_zero_of_not_mem hnr
  have hH₂' : V₂.heap = (V.heap.incEach o.2.refs).set r o := by
    rw [hH₂]; funext d
    by_cases hdr : d = r
    · subst hdr; simp [LeanHeap.incEach, LeanHeap.set, hcnt, incIter]
    · simp [LeanHeap.incEach, LeanHeap.set, hdr]
  obtain ⟨F, hnd, hF, hmem, hbody, hcntF⟩ :=
    DropBy.facts (fun _ _ _ h => decRef_countStep h) hd
  have hFex : ∀ c ∈ F, c ≠ r ∧ DropExhausts (V.heap.incEach o.2.refs) a c := fun c hc => by
    rcases hF with rfl | hD
    · cases hc
    · have := hD.dropExhausts hc
      rw [hH₂'] at this
      exact dropExhausts_set_fresh hrc har hex this
  have hrF : r ∉ F := fun hm => (hFex r hm).1 rfl
  have hV₂r : V₂.heap r = some o := by rw [hH₂']; simp [LeanHeap.set]
  have hV₂x : ∀ x, x ≠ r → V₂.heap x = V.heap.incEach o.2.refs x := fun x hx => by
    rw [hH₂']; simp [LeanHeap.set, hx]
  have hbr : (V'.heap r).map Prod.snd = some o.2 := by rw [hbody r hrF, hV₂r]; rfl
  have hbx : ∀ x, x ≠ r → x ∉ F → (V'.heap x).map Prod.snd = (V.heap x).map Prod.snd :=
    fun x hx hxF => by
      rw [hbody x hxF, hV₂x x hx]; simp only [LeanHeap.incEach]; cases V.heap x <;> rfl
  refine ⟨r :: F, ⟨List.nodup_cons.mpr ⟨hrF, hnd⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩,
    fun b _ y => stale_count_append hL₂ b y, fun x o₁ o₂ h₁ h₂ => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · rw [hrn, hbr]; simp
    · obtain ⟨hs, hn⟩ := (hmem x).mp hx
      rw [hV₂x x (hFex x hx).1] at hs
      rw [hn]
      cases e : V.heap x with
      | none => rw [LeanHeap.incEach_none.mpr e] at hs; cases hs
      | some _ => simp
  · exact Classical.byContradiction fun hn =>
      hx (hbx x (fun e => hn (e ▸ List.mem_cons_self)) (fun hm => hn (List.mem_cons_of_mem _ hm))).symm
  · have hxr : x ≠ r := fun e => by rw [e, hrn] at h₁; cases h₁
    have hx₂ : V₂.heap x = some ({ o₁.1 with rc := incIter o₁.1.rc (o.2.refs.count x) }, o₁.2) := by
      rw [hV₂x x hxr, LeanHeap.incEach_of_some h₁]
    have hdrop := hcntF x _ o₂ hx₂ h₂
    have hinc : CountStep (rcKind o₁.1.rc)
        (rcKind (incIter o₁.1.rc (o.2.refs.count x))) (o.2.refs.count x) := by
      by_cases hk : o.2.refs.count x = 0
      · rw [hk]; exact countStep_refl _
      · exact (incIter_countStep (hrange x (List.count_pos_iff.mp (Nat.pos_of_ne_zero hk)) o₁ h₁) _).1
    have h1 : ownedEdgesFrom V'.heap (L ++ L₂) (r :: F) x = o.2.refs.count x := by
      rw [ownedEdgesFrom_cons, refsCount_some hbr, stale_count_append hL₂, hnoR,
        ownedEdgesFrom_none fun b hb => ((hmem b).mp hb).2]
      simp
    have he : edgesFrom V.heap F x = edgesFrom V₂.heap F x :=
      edgesFrom_congr (fun b hb => by
        rw [hV₂x b (hFex b hb).1]; exact (LeanHeap.incEach_refs _ _ _).symm) x
    have h2 : ownedEdgesFrom V.heap L (r :: F) x = edgesFrom V₂.heap F x := by
      rw [ownedEdgesFrom_cons, refsCount_none hrn,
        ownedEdgesFrom_noStale fun b hb => hLok.noStale (hFex b hb).2 x, he]
      simp
    refine countStep_congr (hinc.trans hdrop) ?_
    rw [h1, h2, single_ne hxr]; omega

/-- A fresh object without references at count 1, then the drop of `a`
(the scalar-array and string copies). -/
theorem freshDrop_accountedOn {held own : Nat → Nat} {D : List Nat} {a r : Nat} {o : Obj}
    {V V' : AllocView} {rd rd₁ rd' : ByteReader} {L L₂ : List InFlight}
    (hp : DropPreGlobal A held own L D a V rd) (hrn : V.heap r = none) (hrefs : o.2.refs = [])
    (hrc : o.1.rc = 1) (hd : DecRef a (V.addObj r o) rd₁ (.ok (V', rd')))
    (hL₂ : ∀ x ∈ L₂, x.src = none) :
    ∃ W, AccountedOn V.heap L V'.heap (L ++ L₂) W (single a) (single r) := by
  have har : a ≠ r := fun e => by
    obtain ⟨-, oa, hoa⟩ := hp.live; rw [e, hrn] at hoa; cases hoa
  have hex := hp.2.2.2.2.1.avoids hrn
  refine freshIncDrop_accountedOn hrn hrc har (by simp [hrefs]) ?_ ?_ (by simp [hrefs])
    (hp.1.1.stale_none hrn) ?_ hd hL₂
  · rw [hrefs, LeanHeap.incEach_nil]; exact hex
  · rw [hrefs, LeanHeap.incEach_nil]; exact hp.2.2.2.1
  · rw [hrefs, LeanHeap.incEach_nil]; rfl

/-- `lean_copy_expand_array_nonlinear` in its domain: on the exclusive
path its write set is the fresh copy and the freed source (the edges
move with no count change); on the shared path, the fresh copy and what
the final drop frees. -/
theorem CopyArrayPreGlobal.accountedOn {held own : Nat → Nat} {D : List Nat} {a r : Nat}
    {expand : Bool} {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {L L₂ : List InFlight} (h : CopyArrayPreGlobal A held own L D a expand V rd)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hc : CopyExpandArray E a expand V rd (.ok (r, V', rd')))
    (hL₂ : ∀ x ∈ L₂, x.src = none) (h1 : ∀ o, V.heap a = some o → o.1.rc = 1 → L₂ = []) :
    ∃ W, AccountedOn V.heap L V'.heap (L ++ L₂) W (single a) (single r) := by
  have h' := h
  obtain ⟨hG, -, -, hdr, cap, elems, ha₀, -, -, hns, -, hsh⟩ := h
  obtain ⟨hdr', cap', elems', ha, hf, rd₁, hw, ho, hrest⟩ := hc
  rw [ha₀] at ha; cases ha
  generalize hodef : copyArrayObj hdr (expandCap cap expand) elems = o at hf hw ho hrest
  have hrefs : o.2.refs = (ObjBody.array cap elems).refs := by subst hodef; rfl
  have hrc : o.1.rc = 1 := by subst hodef; rfl
  have hrn : V.heap r = none := hf.heap_none hext
  have har : a ≠ r := fun e => by rw [e, hrn] at ha₀; cases ha₀
  have hnoR := hG.1.stale_none hrn
  split at hrest
  · -- exclusive: the elements move to the copy, and `a`'s block is freed
    next hone =>
    obtain ⟨rfl, -⟩ := hrest
    rw [h1 _ ha₀ hone]
    have hH : ((V.addObj r o).freeObj a).heap = (V.heap.set r o).erase a := rfl
    refine ⟨[r, a], ⟨by simp [Ne.symm har], fun x => ?_⟩, fun b _ y => by simp, fun x o₁ o₂ h₁ h₂ => ?_⟩
    · rw [hH]
      by_cases exr : x = r
      · subst exr; simp [LeanHeap.erase, LeanHeap.set, Ne.symm har, hrn]
      · by_cases exa : x = a
        · subst exa; simp [LeanHeap.erase, ha₀]
        · simp [LeanHeap.erase, LeanHeap.set, exr, exa]
    · rw [hH] at h₂
      have hxa : x ≠ a := fun e => by subst e; simp [LeanHeap.erase] at h₂
      have hxr : x ≠ r := fun e => by rw [e, hrn] at h₁; cases h₁
      simp only [LeanHeap.erase, hxa, ite_false, LeanHeap.set, hxr, h₁, Option.some.injEq] at h₂
      subst h₂
      have e1 : ownedEdgesFrom ((V.heap.set r o).erase a) (L ++ []) [r, a] x = o.2.refs.count x := by
        simp [ownedEdgesFrom, LeanHeap.erase, LeanHeap.set, Ne.symm har, hnoR]
      have e2 : ownedEdgesFrom V.heap L [r, a] x = o.2.refs.count x := by
        simp [ownedEdgesFrom, hrn, ha₀, hrefs, stale_count_zero hns]
      rw [hH, e1, e2, single_ne hxa, single_ne hxr]
      exact countStep_congr (countStep_refl _) (by omega)
  · -- shared: the copy's edges, their increments, then the drop of `a`
    next hone =>
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrest
    rw [← hrefs] at hinc
    obtain ⟨hex, hnr⟩ := h'.shared_fresh ha₀ hone hrn
    obtain ⟨-, hdom⟩ := hsh hone
    have hLok := hdom.2.2.2.1
    rw [← hrefs] at hex hnr hLok
    obtain ⟨-, -, hH₂, -⟩ := CopyArrayPreGlobal.afterInc h' hext hrange ha₀ hone hf hw hrefs hrc hinc
    exact freshIncDrop_accountedOn hrn hrc har hnr hex hLok (fun w _ ow hw => hrange w ow hw) hnoR
      hH₂ hdec hL₂

/-- Skips are not `stale` entries. -/
theorem src_skippedDrop {L₂ : List InFlight} (h : ∀ x ∈ L₂, ∃ c, x = .skippedDrop c) :
    ∀ x ∈ L₂, x.src = none := fun x hx => by obtain ⟨c, rfl⟩ := h x hx; rfl

/-- Every primitive's accounting on its exact write set, keeping the
`stale` entries from outside it. -/
theorem Prim.accountedOn {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') :
    ∃ W, AccountedOn s.V.heap s.L V'.heap L' W c p := by
  cases h with
  | scratch => exact ⟨[], by simpa using AccountedOn.same s.V.heap s.L (fun _ => 0)⟩
  | @incRefN _ a n o _ _ _ ho hr _ _ _ hi =>
    exact ⟨[], hi.accountedOn ho hr fun x hx => by rw [(List.mem_replicate.mp hx).2]; rfl⟩
  | decRefLive _ _ _ _ hd =>
    exact ⟨[], hd.accountedOn fun x hx => by
      split at hx
      · rw [List.mem_singleton.mp hx]; rfl
      · cases hx⟩
  | decRef hp hd hL _ =>
    exact DropBy.accountedOn (fun _ _ _ h => decRef_countStep h) hd hp.2.2.2.1
      fun x hx => by obtain ⟨c, _, rfl, -⟩ := hL x hx; rfl
  | decRefCold hp hroot hd hL _ =>
    exact DropBy.accountedOn (fun o ho _ h => by
        rw [decRefCold_eq_decRef (hroot o ho)] at h; exact decRef_countStep h) hd hp.2.2.2.1
      fun x hx => by obtain ⟨c, _, rfl, -⟩ := hL x hx; rfl
  | freeObject _ hop hf => exact ⟨_, hf.accountedOn hop⟩
  | miFree hp hop hf =>
    rcases hf with ⟨n, hn, -⟩ | hf
    · exact absurd rfl (hp.2.2 _ hn)
    · exact ⟨_, hf.accountedOn hop⟩
  | copySarray hp hext hc hL _ =>
    obtain ⟨hdr, cap0, data, -, hf, rd₁, -, -, hd⟩ := hc
    exact freshDrop_accountedOn hp.2 (hf.heap_none hext)
      (by simp [copySarrayObj, ObjBody.refs, ObjBody.fields]) rfl hd (src_skippedDrop hL)
  | copyString hp hext hc hL _ =>
    obtain ⟨hdr, cap0, len, data, -, hf, rd₁, -, -, hd⟩ := hc
    exact freshDrop_accountedOn hp.2 (hf.heap_none hext)
      (by simp [copyStringObj, ObjBody.refs, ObjBody.fields]) rfl hd (src_skippedDrop hL)
  | copyArray hp hext hrange hc hL h1 _ =>
    exact hp.accountedOn hext hrange hc
      (fun x hx => by obtain ⟨c, rfl | rfl⟩ := hL x hx <;> rfl) h1
  | sarrayEnsure hp hext he hL h1 _ =>
    obtain ⟨-, -, -, hdr, cap, data, ha, -, hcp⟩ := hp
    obtain ⟨o, ho, hm⟩ := he
    rw [ha] at ho; cases ho
    split at hm
    · next hone =>
      cases hm; rw [h1 _ ha hone]; exact ⟨[], AccountedOn.same _ _ _⟩
    · next hone =>
      obtain ⟨hdr', cap0, data', -, hf, rd₁, -, -, hd⟩ := hm
      exact freshDrop_accountedOn (hcp hone).2 (hf.heap_none hext)
        (by simp [copySarrayObj, ObjBody.refs, ObjBody.fields]) rfl hd (src_skippedDrop hL)
  | stringEnsure hp hext he hL h1 _ =>
    obtain ⟨-, -, -, hdr, cap, len, data, ha, -, hcp⟩ := hp
    obtain ⟨o, ho, hm⟩ := he
    rw [ha] at ho; cases ho
    split at hm
    · next hone =>
      cases hm; rw [h1 _ ha hone]; exact ⟨[], AccountedOn.same _ _ _⟩
    · next hone =>
      obtain ⟨hdr', cap0, len', data', -, hf, rd₁, -, -, hd⟩ := hm
      exact freshDrop_accountedOn (hcp hone).2 (hf.heap_none hext)
        (by simp [copyStringObj, ObjBody.refs, ObjBody.fields]) rfl hd (src_skippedDrop hL)
  | arrayEnsure hp hext hrange he hL h1 _ =>
    obtain ⟨-, -, -, hdr, cap, elems, ha, -, hcp⟩ := hp
    obtain ⟨o, ho, hm⟩ := he
    rw [ha] at ho; cases ho
    split at hm
    · next hone =>
      cases hm; rw [h1 _ ha hone]; exact ⟨[], AccountedOn.same _ _ _⟩
    · next hone =>
      exact (hcp hone).accountedOn hext hrange hm
        (fun x hx => by obtain ⟨c, rfl | rfl⟩ := hL x hx <;> rfl) h1

/-- **Each primitive's accounting.** Every modelled RC primitive in its
domain, from the state `s` to the view `V'` and the ledger `L'`,
consuming `c` and producing `p`, is `StepAccounted`: on its exact write
set (what it allocates, frees or rewrites), its logical change is
balanced over owning edges, and the physical counts of the objects
surviving it follow that change by `CountStep`. -/
theorem Prim.accounting {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') :
    ∃ d, StepAccounted s.V.heap s.L V'.heap L' c p d :=
  let ⟨_, hW⟩ := h.accountedOn
  ⟨_, hW.stepAccounted⟩

/-- On a list `W` without duplicates containing a step's exact write
set, the step's accounting is balanced on `W` too: the objects at `W`
outside the write set keep their bodies and their `stale` entries. -/
theorem StepAccounted.balanced_of_sub {H H' : LeanHeap} {L L' : List InFlight} {W : List Nat}
    {c p : Nat → Nat} {d : Nat → Int} (h : StepAccounted H L H' L' c p d) (hW : W.Nodup)
    (hsub : ∀ x, (H x).map Prod.snd ≠ (H' x).map Prod.snd → x ∈ W) :
    CallOwnedBalanced H L H' L' W c p d := by
  obtain ⟨W₀, ⟨hnd, hmem⟩, hst, hb, -⟩ := h
  have hsub' : ∀ x ∈ W₀, x ∈ W := fun x hx => hsub x ((hmem x).mp hx)
  intro a
  rw [hb a, ownedEdgesFrom_split (H := H') (L := L') hW hnd hsub' a,
    ownedEdgesFrom_split (H := H) (L := L) hW hnd hsub' a]
  have : ownedEdgesFrom H' L' (W.filter fun x => decide (x ∉ W₀)) a =
      ownedEdgesFrom H L (W.filter fun x => decide (x ∉ W₀)) a :=
    ownedEdgesFrom_congr fun b hb => by
      have hb' : b ∉ W₀ := by simpa using (List.mem_filter.mp hb).2
      exact ⟨Classical.byContradiction fun hn => hb' ((hmem b).mpr (Ne.symm hn)), hst b hb' a⟩
  rw [this]; push_cast; omega

/-! ## The call's own marking -/

/-- A step of the call's own split marking (`OwnStepM.walk`), accounted:
it consumes and produces no reference and has no logical change; its
count writes are `lean_mark_mt`'s (`markMtRc` on the objects `N` it marks,
their bodies kept), and the ledger gains the sticky resets' corrections on
them (`markResetLedger`, for some support `S` and thread references
`held`). `CountStep` does not follow these writes (a single-threaded count
made multi-threaded with no reference moved), so it is not `StepAccounted`.
The witnesses `N`, `S` and `held` are existential: on its own this fixes
the shape of the writes and corrections, not that `N` is what
`lean_mark_mt` marks (a shared object it skips may be in `N`) nor that
`held` is the threads' references (a `held` closing every gap gives no
corrections). For an own step they are the step's: `OwnStepM.accounting`
takes them from the `MarkSplit` step's own writes and ledger. -/
def MarkAccounted (H : LeanHeap) (L : List InFlight) (H' : LeanHeap) (L' : List InFlight)
    (consumed produced : Nat → Nat) (own : Nat → Int) : Prop :=
  (∀ a, consumed a = 0) ∧ (∀ a, produced a = 0) ∧ (∀ a, own a = 0) ∧
    ∃ (N S : List Nat) (held : Nat → Nat),
      H' = H.markRc N markMtRc ∧ L' = L ++ markResetLedger H S held L N

/-- A step of the call's own, accounted: `StepAccounted`, or a step of its
own marking (`MarkAccounted`). -/
def OwnStepAccounted (H : LeanHeap) (L : List InFlight) (H' : LeanHeap) (L' : List InFlight)
    (consumed produced : Nat → Nat) (own : Nat → Int) : Prop :=
  StepAccounted H L H' L' consumed produced own ∨ MarkAccounted H L H' L' consumed produced own

section MarkAcc

variable {H H' : LeanHeap} {L L' : List InFlight} {W : List Nat}

/-- A marking step keeps every body. -/
theorem MarkAccounted.body {c p : Nat → Nat} {d : Nat → Int}
    (h : MarkAccounted H L H' L' c p d) (x : Nat) : (H x).map Prod.snd = (H' x).map Prod.snd := by
  obtain ⟨-, -, -, N, S, held, rfl, -⟩ := h
  unfold LeanHeap.markRc; split <;> cases H x <;> rfl

/-- A marking step keeps every `stale` entry: it adds resets only. -/
theorem MarkAccounted.stale {c p : Nat → Nat} {d : Nat → Int}
    (h : MarkAccounted H L H' L' c p d) (b y : Nat) :
    L'.count (.stale b y) = L.count (.stale b y) := by
  obtain ⟨-, -, -, N, S, held, -, rfl⟩ := h
  have h0 : (markResetLedger H S held L N).count (.stale b y) = 0 :=
    List.count_eq_zero.mpr fun hm => by obtain ⟨_, _, _, _, he⟩ := markResetLedger_mem hm; cases he
  rw [List.count_append, h0, Nat.add_zero]

/-- A marking step is balanced on every list: it moves no owning edge and
no reference. -/
theorem MarkAccounted.balanced {c p : Nat → Nat} {d : Nat → Int}
    (h : MarkAccounted H L H' L' c p d) (W : List Nat) : CallOwnedBalanced H L H' L' W c p d := by
  intro a
  rw [h.2.2.1 a, h.1 a, h.2.1 a, ownedEdgesFrom_congr (H := H') (H' := H) (L := L') (L' := L)
    fun b _ => ⟨(h.body b).symm, h.stale b a⟩]
  push_cast; omega

/-- A `StepAccounted` step keeping every body, consuming and producing
nothing, has no logical change: its write set is empty. -/
theorem StepAccounted.zero_of_body {c p : Nat → Nat} {d : Nat → Int}
    (h : StepAccounted H L H' L' c p d) (hb : ∀ x, (H x).map Prod.snd = (H' x).map Prod.snd)
    (hc : ∀ a, c a = 0) (hp : ∀ a, p a = 0) (a : Nat) : d a = 0 := by
  obtain ⟨W, ⟨-, hmem⟩, -, hB, -⟩ := h
  have hW : W = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => (hmem x).mp hx (hb x)
  subst hW
  rw [hB a, hc a, hp a]; simp [ownedEdgesFrom_nil]

/-- **An own step's accounted change is unique**, a marking's (`0`) or
not (`StepAccounted.unique`). -/
theorem OwnStepAccounted.unique {c p : Nat → Nat} {d d' : Nat → Int}
    (h : OwnStepAccounted H L H' L' c p d) (h' : OwnStepAccounted H L H' L' c p d') : d = d' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact h.unique h'
  · funext a; rw [h.zero_of_body h'.body h'.1 h'.2.1 a, h'.2.2.1 a]
  · funext a; rw [h.2.2.1 a, h'.zero_of_body h.body h.1 h.2.1 a]
  · funext a; rw [h.2.2.1 a, h'.2.2.1 a]

/-- `StepAccounted.balanced_of_sub` for an own step, a marking's balanced
on every list (`MarkAccounted.balanced`). -/
theorem OwnStepAccounted.balanced_of_sub {c p : Nat → Nat} {d : Nat → Int}
    (h : OwnStepAccounted H L H' L' c p d) (hW : W.Nodup)
    (hsub : ∀ x, (H x).map Prod.snd ≠ (H' x).map Prod.snd → x ∈ W) :
    CallOwnedBalanced H L H' L' W c p d :=
  h.elim (fun h => h.balanced_of_sub hW hsub) fun h => h.balanced W

end MarkAcc

/-! ## Over a run -/

/-- One step of a call's run, as recorded in its trace: whose step it is
(`own`: the call's, else another thread's), what it consumed and
produced, and the state after it. -/
structure RunStep where
  own : Bool
  c : Nat → Nat
  p : Nat → Nat
  post : RunState

/-- A run with its trace: `TRun own env tr c p s s'` is a `GRun own env c p
s s'` whose steps, in order, are the labelled steps `tr` (each own step
an `own` one, each other thread's an `env` one, with its consumed and
produced references and the state after it). The trace fixes the
interleaving: which steps are the call's. -/
inductive TRun (own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop) :
    List RunStep → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop
  | done (s : RunState) : TRun own env [] (fun _ => 0) (fun _ => 0) s s
  | own {tr : List RunStep} {c p c' p' : Nat → Nat} {s s₁ s₂ : RunState} : own c p s s₁ →
      TRun own env tr c' p' s₁ s₂ →
      TRun own env (⟨true, c, p, s₁⟩ :: tr) (fun q => c q + c' q) (fun q => p q + p' q) s s₂
  | env {tr : List RunStep} {c p c' p' : Nat → Nat} {s s₁ s₂ : RunState} : env c p s s₁ →
      TRun own env tr c' p' s₁ s₂ → TRun own env (⟨false, c, p, s₁⟩ :: tr) c' p' s s₂

/-- A run with its trace and each own step's accounting:
`ARun own env tr c p d s s'` is a `TRun own env tr c p s s'` in which
each own step from `s₁` to `s₂` also has the logical change `d₁`,
`OwnStepAccounted` from `s₁`'s heap and ledger to `s₂`'s (`StepAccounted`,
or a step of the call's own marking, `MarkAccounted`), and `d` is the
sum of the own steps' changes; other threads' steps add nothing. The
initial state `s` and the trace together fix `d` (`ARun.unique`). -/
inductive ARun (own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop) :
    List RunStep → (Nat → Nat) → (Nat → Nat) → (Nat → Int) → RunState → RunState → Prop
  | done (s : RunState) : ARun own env [] (fun _ => 0) (fun _ => 0) (fun _ => 0) s s
  | own {tr : List RunStep} {c p c' p' : Nat → Nat} {d d' : Nat → Int} {s s₁ s₂ : RunState} :
      own c p s s₁ → OwnStepAccounted s.g.V.heap s.g.L s₁.g.V.heap s₁.g.L c p d →
      ARun own env tr c' p' d' s₁ s₂ →
      ARun own env (⟨true, c, p, s₁⟩ :: tr) (fun q => c q + c' q) (fun q => p q + p' q)
        (fun q => d q + d' q) s s₂
  | env {tr : List RunStep} {c p c' p' : Nat → Nat} {d' : Nat → Int} {s s₁ s₂ : RunState} :
      env c p s s₁ → ARun own env tr c' p' d' s₁ s₂ →
      ARun own env (⟨false, c, p, s₁⟩ :: tr) c' p' d' s s₂

/-- The call's own steps of a run, as `CallRun` steps (`ARun.callRun`):
each is `OwnStepAccounted` for some ledgers before and after it
(`CallRun`'s steps carry heaps only; `ARun` keeps the run's states and
its trace). -/
abbrev OwnAccounted (H H' : LeanHeap) (c p : Nat → Nat) (d : Nat → Int) : Prop :=
  ∃ L L', OwnStepAccounted H L H' L' c p d

/-- The other threads' steps of a run, by their heaps. -/
abbrev EnvHeaps (env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop) (H H' : LeanHeap) :
    Prop :=
  ∃ c p s s', env c p s s' ∧ s.g.V.heap = H ∧ s'.g.V.heap = H'

section Runs

variable {own own' env env' : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
  {tr : List RunStep} {c p : Nat → Nat} {d : Nat → Int} {s s' : RunState}

theorem GRun.mono (ho : ∀ c p s s', own c p s s' → own' c p s s')
    (he : ∀ c p s s', env c p s s' → env' c p s s') (h : GRun own env c p s s') :
    GRun own' env' c p s s' := by
  induction h with
  | done s => exact .done s
  | own hs _ ih => exact .own (ho _ _ _ _ hs) ih
  | env hs _ ih => exact .env (he _ _ _ _ hs) ih

theorem TRun.mono (ho : ∀ c p s s', own c p s s' → own' c p s s')
    (he : ∀ c p s s', env c p s s' → env' c p s s') (h : TRun own env tr c p s s') :
    TRun own' env' tr c p s s' := by
  induction h with
  | done s => exact .done s
  | own hs _ ih => exact .own (ho _ _ _ _ hs) ih
  | env hs _ ih => exact .env (he _ _ _ _ hs) ih

theorem ARun.mono (ho : ∀ c p s s', own c p s s' → own' c p s s')
    (he : ∀ c p s s', env c p s s' → env' c p s s') (h : ARun own env tr c p d s s') :
    ARun own' env' tr c p d s s' := by
  induction h with
  | done s => exact .done s
  | own hs ha _ ih => exact .own (ho _ _ _ _ hs) ha ih
  | env hs _ ih => exact .env (he _ _ _ _ hs) ih

theorem TRun.grun (h : TRun own env tr c p s s') : GRun own env c p s s' := by
  induction h with
  | done s => exact .done s
  | own hs _ ih => exact .own hs ih
  | env hs _ ih => exact .env hs ih

/-- Traced runs one after the other are a traced run, their traces
concatenated. -/
theorem TRun.append {tr' : List RunStep} {c' p' : Nat → Nat} {s₂ : RunState}
    (h₁ : TRun own env tr c p s s') (h₂ : TRun own env tr' c' p' s' s₂) :
    TRun own env (tr ++ tr') (fun q => c q + c' q) (fun q => p q + p' q) s s₂ := by
  induction h₁ with
  | done => simpa using h₂
  | own hs _ ih =>
    have := TRun.own hs (ih h₂)
    simp only [Nat.add_assoc] at this ⊢; exact this
  | env hs _ ih => exact .env hs (ih h₂)

/-- **A traced run cut at one of its own steps**: a run whose trace is
`pre ++ st :: tail`, `st` an own step, is a run of `pre` to the last of
its states (the start's and the prefix's), the own step `st` from there,
and a run of `tail` from `st`'s state. -/
theorem TRun.cut {pre tail : List RunStep} {st : RunStep}
    (h : TRun own env (pre ++ st :: tail) c p s s') (hst : st.own = true) :
    ∃ cp pp ct pt, TRun own env pre cp pp s ((s :: pre.map RunStep.post).getLast (List.cons_ne_nil _ _)) ∧
      own st.c st.p ((s :: pre.map RunStep.post).getLast (List.cons_ne_nil _ _)) st.post ∧
      TRun own env tail ct pt st.post s' := by
  induction pre generalizing c p s with
  | nil =>
    cases h with
    | own hs ht => exact ⟨_, _, _, _, .done _, hs, ht⟩
    | env _ _ => cases hst
  | cons a pre ih =>
    cases h with
    | own hs ht =>
      obtain ⟨cp, pp, ct, pt, h1, h2, h3⟩ := ih ht
      simp only [List.map_cons, List.getLast_cons_cons]
      exact ⟨_, _, ct, pt, .own hs h1, h2, h3⟩
    | env hs ht =>
      obtain ⟨cp, pp, ct, pt, h1, h2, h3⟩ := ih ht
      simp only [List.map_cons, List.getLast_cons_cons]
      exact ⟨cp, pp, ct, pt, .env hs h1, h2, h3⟩

/-- **A side condition on the other threads' steps of a traced run, by
position**: each other thread's step of the trace, the `i`-th from the
`i`-th of the start's and the trace's states, meeting `R`, the run is
one whose other threads' steps meet it. -/
theorem TRun.restrictEnv {R : RunState → RunState → Prop} (h : TRun own env tr c p s s')
    (hk : ∀ i (hi : i < tr.length), tr[i].own = false →
      R ((s :: tr.map RunStep.post)[i]'(by simp only [List.length_cons, List.length_map]; omega))
        tr[i].post) :
    TRun own (fun c p v v' => env c p v v' ∧ R v v') tr c p s s' := by
  induction h with
  | done s => exact .done s
  | own hs _ ih => exact .own hs (ih fun i hi ho => hk (i + 1) (Nat.succ_lt_succ hi) ho)
  | env hs _ ih =>
    exact .env ⟨hs, hk 0 (Nat.zero_lt_succ _) rfl⟩
      (ih fun i hi ho => hk (i + 1) (Nat.succ_lt_succ hi) ho)

/-- Every run has a trace, and a traced run is a run. -/
theorem GRun.iff_trace : GRun own env c p s s' ↔ ∃ tr, TRun own env tr c p s s' := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.grun⟩
  induction h with
  | done s => exact ⟨_, .done s⟩
  | own hs _ ih => obtain ⟨tr, h⟩ := ih; exact ⟨_, .own hs h⟩
  | env hs _ ih => obtain ⟨tr, h⟩ := ih; exact ⟨_, .env hs h⟩

/-- An accounted run is a run with the same trace. -/
theorem ARun.trun (h : ARun own env tr c p d s s') : TRun own env tr c p s s' := by
  induction h with
  | done s => exact .done s
  | own hs _ _ ih => exact .own hs ih
  | env hs _ ih => exact .env hs ih

theorem ARun.grun (h : ARun own env tr c p d s s') : GRun own env c p s s' := h.trun.grun

/-- **The initial state and the trace fix the accumulated change.** Two
accounted runs from the same initial state with the same trace (and so
the same own steps, with the states before and after each) have the
same change: each own step's is fixed by its states
(`OwnStepAccounted.unique`). The trace alone does not fix it: it records
the states after the steps, and the same trace from another initial
state can have another change. -/
theorem ARun.unique (h : ARun own env tr c p d s s') {c' p' : Nat → Nat} {d' : Nat → Int}
    (h' : ARun own env tr c' p' d' s s') : d = d' := by
  induction h generalizing c' p' d' with
  | done s => cases h'; rfl
  | own _ ha _ ih =>
    cases h' with
    | own _ ha' h'' => rw [ha.unique ha', ih h'']
  | env _ _ ih =>
    cases h' with
    | env _ h'' => exact ih h''

/-- Its heaps' `CallRun`, the accumulated change the same. -/
theorem ARun.callRun (h : ARun own env tr c p d s s') :
    CallRun OwnAccounted (EnvHeaps env) s.g.V.heap s'.g.V.heap c p d := by
  induction h with
  | done s => exact .done _
  | own _ ha _ ih => exact .own ⟨_, _, ha⟩ ih
  | @env tr c p c' p' d' s₀ s₁ s₂ hs _ ih => exact .env ⟨c, p, s₀, s₁, hs, rfl, rfl⟩ ih

/-- **End to end.** For a list `W` without duplicates (with a
duplicate, the edges from it would count twice in `ownedEdgesFrom`, and
the run's change would not be balanced there), when every own step of
the call writes only within `W`, and every other thread's step keeps,
at each address of `W`, its object's body (or its absence) and its
`stale` entries, the accumulated change of an accounted run is
`CallOwnedBalanced` on `W` from the run's first state to its last. -/
theorem ARun.balanced {W : List Nat} (hW : W.Nodup)
    (hown : ∀ c p s₁ s₂, own c p s₁ s₂ →
      ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ W)
    (henv : ∀ c p s₁ s₂, env c p s₁ s₂ → ∀ b ∈ W,
      (s₁.g.V.heap b).map Prod.snd = (s₂.g.V.heap b).map Prod.snd ∧
        ∀ a, s₂.g.L.count (.stale b a) = s₁.g.L.count (.stale b a))
    (h : ARun own env tr c p d s s') :
    CallOwnedBalanced s.g.V.heap s.g.L s'.g.V.heap s'.g.L W c p d := by
  induction h with
  | done s => exact fun a => by simp
  | own hs ha _ ih => exact (ha.balanced_of_sub hW (hown _ _ _ _ hs)).trans ih
  | env hs _ ih => exact ih.keep_left (henv _ _ _ _ hs)

/-- A traced run whose own steps are each `OwnStepAccounted` from their
states' heaps and ledgers is an accounted run with the same trace. -/
theorem TRun.accounted
    (hacc : ∀ c p s₁ s₂, own c p s₁ s₂ →
      ∃ d, OwnStepAccounted s₁.g.V.heap s₁.g.L s₂.g.V.heap s₂.g.L c p d)
    (h : TRun own env tr c p s s') : ∃ d, ARun own env tr c p d s s' := by
  induction h with
  | done s => exact ⟨_, .done s⟩
  | own hs _ ih =>
    obtain ⟨d, hd⟩ := hacc _ _ _ _ hs
    obtain ⟨d', hd'⟩ := ih
    exact ⟨_, .own hs hd hd'⟩
  | env hs _ ih =>
    obtain ⟨d', hd'⟩ := ih
    exact ⟨_, .env hs hd'⟩

end Runs

/-- **An allocator step is accounted**, on its exact write set, from a
state of the global invariant: nothing but an adoption or a retirement
changes the heap; a retirement is accounted as `lean_free_object`'s
(`FreeObject.accountedOn`), every edge of the retired object owning (no
`stale` entry from it); and an adoption's new object, absent before, so with no `stale` entry
from its address (`GlobalCount.stale_none`; entries to it are kept and
counted as before), holds exactly the
references the step consumes (they move into its slots) and is the
reference it produces. -/
theorem AllocStep.accountedOn {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s')
    (hinv : s.Inv) : ∃ W, AccountedOn s.V.heap s.L s'.V.heap s'.L W c p := by
  have hst : ∀ x o, s.V.heap x = none → s'.V.heap x = some o → ∀ y, s.L.count (.stale x y) = 0 :=
    fun x _ hx _ y => hinv.1.stale_none hx y
  obtain ⟨hL, -, -⟩ := h.kept
  have hH := h.heap
  cases h with
  | @adopt _ _ a o _ _ ha _ _ _ hV =>
    have ha' : s'.V.heap a = some o := by rw [hV, AllocView.publish_heap]; simp [LeanHeap.set]
    have hne : ∀ x, x ≠ a → s'.V.heap x = s.V.heap x := fun x e => by
      rw [hV, AllocView.publish_heap]; simp [LeanHeap.set, e]
    refine ⟨[a], ⟨by simp, fun x => ?_⟩, fun b hb y => by rw [hL], fun x ox ox' hx hx' => ?_⟩
    · by_cases e : x = a
      · subst e; simp [ha, ha']
      · simp [e, hne x e]
    · have e : x ≠ a := fun e => by rw [e, ha] at hx; cases hx
      rw [hne x e, hx] at hx'; cases hx'
      refine countStep_congr (countStep_refl _) ?_
      simp [ownedEdgesFrom, ha, ha', hL, hst a o ha ha' x, single_ne e]
  | @retire _ _ a o ho _ _ hb _ hsrc hV =>
    -- the retired object is freed as `lean_free_object` frees it, its
    -- edges all owning (no `stale` entry from it)
    have hF : FreeObject a s.V s.rd (.ok (s.V.freeObj a, s.rd)) :=
      ⟨o, o.extent, ho, hb, rfl, fun _ _ => rfl⟩
    have k := FreeObject.accountedOn (L := s.L) ho hF
    have hfil : s.L.filter (fun x => x.src ≠ some a) = s.L :=
      List.filter_eq_self.mpr fun x hx => by simpa using hsrc x hx
    have e : (fun q => o.2.refs.count q - s.L.count (.stale a q)) = fun q => o.2.refs.count q :=
      funext fun q => by rw [List.count_eq_zero.mpr fun hm => hsrc _ hm rfl]; rfl
    have hH' : s'.V.heap = (s.V.freeObj a).heap := by rw [hV]; rfl
    rw [hfil, e] at k
    exact ⟨[a], by rw [hH', hL]; exact k⟩
  | _ =>
    have hH' : ∀ x, s'.V.heap x = s.V.heap x := fun x => by
      rcases hH x with e | ⟨-, -, -, -, -, e⟩ | ⟨-, -, -, -, e, -⟩
      · exact e
      · have := congrFun e x; simp at this
      · have := congrFun e x; simp at this
    refine ⟨[], ⟨by simp, fun x => by simp [hH']⟩, fun b _ y => by rw [hL],
      fun x ox ox' hx hx' => ?_⟩
    rw [hH', hx] at hx'; cases hx'
    exact countStep_congr (countStep_refl _) (by simp [ownedEdgesFrom])

/-- **An in-place update's accounting**: written exactly at its object
when its body changes (nowhere else), it moves no count, and its
logical change is nothing, the reference it takes out of the object
(`p`) and the one it stores (`c`) balancing the object's edges
(`UpdateAct.balance`; the object has no `stale` slot). -/
theorem UpdateStep.accountedOn {Q : Nat → Prop} {c p : Nat → Nat} {s s' : GState} {y : Nat}
    {o o' : Obj} (h : UpdateStep A Q c p s s' y o o') :
    ∃ W, AccountedOn s.V.heap s.L s'.V.heap s'.L W c p := by
  have hy := h.obj
  have hy' := h.heap_y
  refine ⟨if o'.2 = o.2 then [] else [y], ⟨by split <;> simp, fun x => ?_⟩,
    fun b _ z => by rw [h.ledger], fun x ox ox' hx hx' => ?_⟩
  · by_cases e : x = y
    · subst e; rw [hy, hy']
      split
      · next e => simp [e]
      · next e => simp only [List.mem_singleton, Option.map_some, ne_eq, Option.some.injEq, true_iff]
                  exact fun h' => e h'.symm
    · rw [h.heap_ne e]; split <;> simp [e]
  · have hb := h.act.balance x
    have hk : rcKind ox'.1.rc = rcKind ox.1.rc := by
      by_cases e : x = y
      · subst e; rw [hy] at hx; cases hx; rw [hy'] at hx'; cases hx'; rw [h.act.rc]
      · rw [h.heap_ne e, hx] at hx'; cases hx'; rfl
    rw [hk]
    refine countStep_congr (countStep_refl _) ?_
    split
    · next e => simp only [ownedEdgesFrom, List.map_nil, List.sum_nil]; rw [e] at hb; omega
    · simp only [ownedEdgesFrom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hy, hy',
        Option.map_some, Option.getD_some, h.ledger, h.noStale, Nat.sub_zero, Nat.add_zero]
      omega

/-- A shared thunk's or ref's slot write by the call (`OwnStepM.thunk`,
`OwnStepM.refx`) is accounted on its object: it consumes the references it stores and
produces those it takes out, its header kept. -/
theorem thunkWrite_accountedOn {H H' : LeanHeap} {L : List InFlight} {t : Nat} {o : Obj}
    {b : ObjBody} {c p : Nat → Nat} (hy : H t = some o) (hH : H' = H.set t (o.1, b))
    (hns : ∀ z, L.count (.stale t z) = 0) (hc : ∀ y, c y = b.refs.count y)
    (hp : ∀ y, p y = o.2.refs.count y) :
    ∃ W, AccountedOn H L H' L W c p := by
  have hy' : H' t = some (o.1, b) := by rw [hH]; simp [LeanHeap.set]
  have hne : ∀ x, x ≠ t → H' x = H x := fun x hx => by rw [hH]; simp [LeanHeap.set, hx]
  refine ⟨if b = o.2 then [] else [t], ⟨by split <;> simp, fun x => ?_⟩,
    fun _ _ _ => rfl, fun x ox ox' hx hx' => ?_⟩
  · by_cases e : x = t
    · subst e; rw [hy, hy']
      split
      · next e => simp [e]
      · next e => simp only [List.mem_singleton, Option.map_some, ne_eq, Option.some.injEq, true_iff]
                  exact fun h' => e h'.symm
    · rw [hne x e]; split <;> simp [e]
  · have hk : rcKind ox'.1.rc = rcKind ox.1.rc := by
      by_cases e : x = t
      · subst e; rw [hy] at hx; cases hx; rw [hy'] at hx'; cases hx'; rfl
      · rw [hne x e, hx] at hx'; cases hx'; rfl
    rw [hk]
    refine countStep_congr (countStep_refl _) ?_
    have h1 := hc x; have h2 := hp x
    split
    · next e => simp only [ownedEdgesFrom, List.map_nil, List.sum_nil]; rw [e] at h1; omega
    · simp only [ownedEdgesFrom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hy, hy',
        Option.map_some, Option.getD_some, hns, Nat.sub_zero, Nat.add_zero]
      omega

/-- **Every kind of the call's own step is accounted**, from a state of the
global invariant: a primitive, an allocator step, an in-place update or a
shared thunk's or ref's write on its exact write set (`StepAccounted`:
`Prim.accounting`, `AllocStep.accountedOn`, `UpdateStep.accountedOn`,
`thunkWrite_accountedOn`); a step of the call's own marking (`OwnStepM.walk`)
as `MarkAccounted`, its count writes `markMtRc`'s on what it marks
(`MarkSplit.Writes`), its ledger extended by `markResetLedger`, with no
logical change. -/
theorem OwnStepM.accounting {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) :
    ∃ d, OwnStepAccounted s.g.V.heap s.g.L s'.g.V.heap s'.g.L c p d := by
  cases h with
  | walk step _ _ _ _ _ _ c0 p0 =>
    obtain ⟨N, hW⟩ := step.writes
    obtain ⟨S, -, hL⟩ := hW.2.2.2
    subst c0 p0
    exact ⟨fun _ => 0, .inr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, N, S, _, by rw [hW.2.2.1.1], hL⟩⟩
  | prim hp => exact let ⟨d, hd⟩ := hp.1.accounting; ⟨d, .inl hd⟩
  | alloc ha =>
    obtain ⟨_, hW⟩ := ha.accountedOn hinv
    exact ⟨_, .inl hW.stepAccounted⟩
  | update hu =>
    obtain ⟨_, hW⟩ := hu.accountedOn
    exact ⟨_, .inl hW.stepAccounted⟩
  | thunk obj _ _ _ _ _ noStale _ view hc hp _ _ _ _ _ ledger =>
    obtain ⟨_, hW⟩ := thunkWrite_accountedOn (H' := s'.g.V.heap) obj (by rw [view]) noStale hc hp
    rw [ledger]
    exact ⟨_, .inl hW.stepAccounted⟩
  | refx hrefx =>
    obtain ⟨obj, _, _, _, _, noStale, _, view, hc, hp, _, _, _, _, ledger, _, _, _, _, _, _, _, _,
        _, _, _, _, _⟩ := hrefx
    obtain ⟨_, hW⟩ := thunkWrite_accountedOn (H' := s'.g.V.heap) obj (by rw [view]) noStale hc hp
    rw [ledger]
    exact ⟨_, .inl hW.stepAccounted⟩

/-- **A call's accounting over its run.** For a traced run of a call's
own steps (`OwnStep`), each from a state of the global invariant, among
any other threads' steps, each own step's
logical change is `OwnStepAccounted` from its states' heaps and ledgers
(`OwnStepM.accounting`: on its exact write set, or, a step of its own
marking, `MarkAccounted`), and they accumulate along
the trace with the run's consumed and produced references (`ARun`);
the other threads' steps add nothing. The change is fixed by the
initial state and the trace together (`ARun.unique`): the trace records
only the states after the steps, so the same trace from another initial
state can have another change. Its heaps' `CallRun` follows
(`ARun.callRun`). -/
theorem TRun.accounting {Q Qm : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {tr : List RunStep}
    {c p : Nat → Nat} {s s' : RunState}
    (h : TRun (fun c p s₁ s₂ => OwnStepM A Ψ Q Qm hf c p s₁ s₂ ∧ s₁.g.Inv) env tr c p s s') :
    ∃ d, ARun (OwnStepM A Ψ Q Qm hf) env tr c p d s s' :=
  let ⟨d, hd⟩ := h.accounted fun _ _ _ _ hs => hs.1.accounting hs.2
  ⟨d, hd.mono (fun _ _ _ _ h => h.1) fun _ _ _ _ h => h⟩

/-- `TRun.accounting` for a run, at one of its traces (`GRun.iff_trace`). -/
theorem GRun.accounting {Q Qm : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {c p : Nat → Nat}
    {s s' : RunState} (h : GRun (fun c p s₁ s₂ => OwnStepM A Ψ Q Qm hf c p s₁ s₂ ∧ s₁.g.Inv) env c p s s') :
    ∃ tr d, ARun (OwnStepM A Ψ Q Qm hf) env tr c p d s s' :=
  let ⟨tr, ht⟩ := GRun.iff_trace.mp h
  let ⟨d, hd⟩ := ht.accounting
  ⟨tr, d, hd⟩

/-- `TRun.accounting` for a run whose own steps are primitives
(`OwnPrimStep`), which needs no invariant: a primitive's accounting
asks nothing of its state (`Prim.accounting`). -/
theorem TRun.accounting_prim {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {tr : List RunStep}
    {c p : Nat → Nat} {s s' : RunState} (h : TRun (OwnPrimStep A Q hf) env tr c p s s') :
    ∃ d, ARun (OwnStep A Ψ Q hf) env tr c p d s s' :=
  let ⟨d, hd⟩ := h.accounted fun _ _ _ _ hs => let ⟨d, hd⟩ := hs.1.1.accounting; ⟨d, .inl hd⟩
  ⟨d, hd.mono (fun _ _ _ _ h => h.ownStep) fun _ _ _ _ h => h⟩

/-- **End to end**, for a traced run: for a list `W` without duplicates
(`hW`, as `ARun.balanced` asks), when every own step, from a state of
the global invariant, writes only within `W` and every other thread's step keeps the bodies and the
`stale` entries at `W`, the accounted run's change on its trace is
`CallOwnedBalanced` on `W` from the run's first state to its last. -/
theorem TRun.balanced {Q : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {W : List Nat} (hW : W.Nodup)
    {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (h : TRun (fun c p s₁ s₂ => OwnStep A Ψ Q hf c p s₁ s₂ ∧ s₁.g.Inv ∧
        ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ W)
      (fun c p s₁ s₂ => env c p s₁ s₂ ∧ ∀ b ∈ W,
        (s₁.g.V.heap b).map Prod.snd = (s₂.g.V.heap b).map Prod.snd ∧
          ∀ a, s₂.g.L.count (.stale b a) = s₁.g.L.count (.stale b a)) tr c p s s') :
    ∃ d, ARun (OwnStep A Ψ Q hf) env tr c p d s s' ∧
      CallOwnedBalanced s.g.V.heap s.g.L s'.g.V.heap s'.g.L W c p d := by
  obtain ⟨d, hd⟩ := h.accounted fun _ _ _ _ hs => hs.1.accounting hs.2.1
  exact ⟨d, hd.mono (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h.1),
    hd.balanced hW (fun _ _ _ _ h => h.2.2) (fun _ _ _ _ h => h.2)⟩

/-- `TRun.balanced` with the other threads' steps `Rely` steps on `W`
(as `CallRun.balanced` asks) that keep the `stale` entries from `W`,
for a list `W` without duplicates (`hW`). -/
theorem TRun.balanced_rely {Q : Nat → Prop} {hf held : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} {W : List Nat} (hW : W.Nodup)
    {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (h : TRun (fun c p s₁ s₂ => OwnStep A Ψ Q hf c p s₁ s₂ ∧ s₁.g.Inv ∧
        ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ W)
      (fun c p s₁ s₂ => env c p s₁ s₂ ∧ Rely (fun a => a ∈ W) held s₁.g.V.heap s₂.g.V.heap ∧
        ∀ b ∈ W, ∀ a, s₂.g.L.count (.stale b a) = s₁.g.L.count (.stale b a)) tr c p s s') :
    ∃ d, ARun (OwnStep A Ψ Q hf) env tr c p d s s' ∧
      CallOwnedBalanced s.g.V.heap s.g.L s'.g.V.heap s'.g.L W c p d :=
  TRun.balanced hW (h.mono (fun _ _ _ _ h => h) fun _ _ _ _ ⟨he, hr, hst⟩ =>
    ⟨he, fun b hb => ⟨hr.bodies b hb, hst b hb⟩⟩)

end LeanObjectModel
