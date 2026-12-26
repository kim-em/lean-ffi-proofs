/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Headroom
public import LeanObjectModel.PointsTo

/-!
# Other threads' RC primitives as interference (milestone 5)

`Interference.lean` states what a call may assume of other threads
(`Rely`), and `GlobalInv.lean` what the runtime's RC steps keep (the
global count with its ledger). This file joins them: each atomic step
another thread's RC primitives take on a multi-threaded count, from a
state of the global invariant within the headroom bound, is a `Rely`
step for a call whose references protect what it reads.

- `staleTo`, `acquiring`, `resetUp`, `resetDown`: the ledger's `stale`
  entries about an object, its pending and skipped acquisitions, and
  what `lean_mark_mt`'s resets left its count above or below its
  references; `ledgerAt_eq_counts` splits the ledger by entry kind, and
  `GlobalCount.count_ge` bounds a raw count below by what the threads
  hold beyond their acquisitions, the edges that are not `stale`, and
  the drops pending, less what resets left it short.
- `Protects`: a per-state bound on a protected count, the per-call
  count `GlobalCount.held_le`'s docstring asks for: the committed
  references (held, and edges that are not `stale`, less every pending
  or skipped acquisition, whether a thread's or an edge written before
  its increment, with what resets left the count above or below them)
  are at least the call's references, and at least one.
  Then a protected count with a drop pending is at least 2 and covers
  the call's references and that drop (`GlobalCount.protects_count`): no
  other thread's drop of a protected object is the final one, so
  `RCEnvStep` need not describe one. It is arithmetic, asked of every
  state, not an ownership argument.
- `RCEnvStep`, `EnvRC`: another thread's step: the atomic add of
  pending increments (`lean_inc_ref_n`'s `fetch_sub`, at its wrapped
  32-bit value) or of a pending drop (`lean_dec_ref_cold`'s add of 1,
  not the final one) on a multi-threaded count, a step that writes no
  count (a check, an acquisition, a release, a skip), or any step that
  leaves the protected objects alone (`Rely`'s *elsewhere*: frees,
  allocations, final drops of objects the call does not reach), the
  ledger's entries matched up to reordering; taken from a state of the
  global invariant within the headroom bound in which the call's
  references protect every protected object there is. It
  over-approximates the runtime (a commit of increments whose check has
  not run is admitted), which only strengthens what is proved; and it
  constrains each step's heap, choosing its RC state afresh.
- `EnvRC.relyStrict`, `EnvRC.rely`: each such step is a `RelyStrict` step, so a `Rely` one. `RCEnvStep.globalCount`:
  its two commits are the ledger's (`GlobalCount.commitInc_headroom`,
  `GlobalCount.commitDec_mt`), so the global invariant carries on
  through them; for a step that leaves `Q` alone (`away`), which may write
  counts or free objects elsewhere, it shows only that, and preservation
  is the other step lemmas' (`GlobalInv.lean`), a separate argument for
  each concrete step.
- `CallRun.balanced_rc`: the per-call accounting of `CallRun` holds
  among such steps. `Interleaved.valueAt_rc`: a call whose own steps are
  `RelyStrict` steps on what it reads (a call that only reads, say,
  `Interleaved.reads_valueAt`) reads the value it held at entry,
  whatever RC traffic other threads interleave; and an object that is
  multi-threaded at entry with a count covering the call's references
  stays multi-threaded, never exclusive, with at least those references.

The safe-publication premise. Sound counts and an unchanged abstract
heap do not give the call's reads under a weak memory model: a
`ByteArray` initialised by one thread and handed over through a relaxed
store races with the extern's payload reads (PLAN.md, milestone 5,
*Needs*). The heap here is one sequentially consistent view, so what a
call's thread reads has to be tied to it by a premise: `SafelyPublished
H p rd`, the reader the call's thread sees holds the footprint of `p`'s
graph in `H` (`H` cut down to that footprint, `LeanHeap.footOf`). It
has two parts: that cut-down heap encodes at all (a structural fact the
call supplies: a dangling slot anywhere in the physical footprint breaks
it, however well the bytes are published), and the reader agrees with
it along the stable footprint (visibility), which a happens-before edge
from each object's initialisation and from each handoff to the call
gives. It is a named hypothesis of `Interleaved.valueAt_rc`; the two
parts are split below (`safelyPublished_iff_readerAgrees`: the
structural part `Encodes A (H.footOf p) rd'` for bytes `rd'`, and the
visibility part `ReaderAgrees (H.footOf p) p rd rd'`, agreement with
`rd'` along the cut-down heap's stable footprint), and the structural part is derived for a run of the global
state in its own bytes (`RelyPublish.lean`); deriving the
visibility part from happens-before edges needs the C memory model, and
belongs with the concurrent per-invocation statement
(kim-em/lean-c-ffi-proofs, from `lean-verified-c-compiler`'s milestone
10), not here.

The same handoff carries the trusted coverage claim (`EnvRC`): an
object reaches other threads only after `lean_mark_mt` and a
synchronized handoff (`Mark.lean`'s quiescence premise), so their RC
checks see the multi-threaded count. A thread that received it without
one could read the old single-threaded count and take the non-atomic
path, a step that is no `RCEnvStep`; that is outside the claim.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## What the ledger says about a count -/

/-- The `stale` entries about `a`. -/
def staleTo (L : List InFlight) (a : Nat) : Nat :=
  (L.filter fun x => decide (x.target = a) && x.src.isSome).length

/-- The acquisitions of a reference to `a` its count does not include:
pending (`incPending`), pending for an edge already written and
attributed to it (`edgeInc`), or skipped at a frozen count
(`skippedInc`). -/
def acquiring (L : List InFlight) (a : Nat) : Nat :=
  L.count (.incPending a) + edgeIncTo L a + L.count (.skippedInc a)

/-- What `lean_mark_mt`'s resets of `a` add to its count beyond its
references (`reset` entries with a positive correction). -/
def resetUp (L : List InFlight) (a : Nat) : Nat :=
  (L.map fun x => match x with | .reset b d => if b = a then d.toNat else 0 | _ => 0).sum

/-- What they leave its count short of its references (`reset` entries
with a negative correction). -/
def resetDown (L : List InFlight) (a : Nat) : Nat :=
  (L.map fun x => match x with | .reset b d => if b = a then (-d).toNat else 0 | _ => 0).sum

/-- A positive reset of `a` is within `resetUp`. -/
theorem resetUp_ge_of_mem {L : List InFlight} {a : Nat} {d : Int} (h : InFlight.reset a d ∈ L) :
    d.toNat ≤ resetUp L a := by
  induction L with
  | nil => cases h
  | cons x L ih =>
    simp only [resetUp, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp only [ite_true]; omega
    · have := ih h; omega

/-- A negative reset of `a` is within `resetDown`. -/
theorem resetDown_ge_of_mem {L : List InFlight} {a : Nat} {d : Int} (h : InFlight.reset a d ∈ L) :
    (-d).toNat ≤ resetDown L a := by
  induction L with
  | nil => cases h
  | cons x L ih =>
    simp only [resetDown, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp only [ite_true]; omega
    · have := ih h; omega

/-- The ledger of `a`, by entry kind. -/
theorem ledgerAt_eq_counts (L : List InFlight) (a : Nat) :
    ledgerAt L a = ((L.count (.decPending a) + L.count (.skippedDrop a) + L.count (.ghost a) +
      resetUp L a : Nat) : Int) - acquiring L a - staleTo L a - resetDown L a := by
  induction L with
  | nil => simp [ledgerAt_nil, staleTo, acquiring, edgeIncTo, resetUp, resetDown]
  | cons x L ih =>
    rw [ledgerAt_cons, ih]
    unfold staleTo acquiring edgeIncTo resetUp resetDown
    cases x with
    | incPending b => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega
    | edgeInc c b => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega
    | decPending b => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega
    | stale c b => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega
    | skippedDrop b => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega
    | skippedInc b => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega
    | ghost b => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega
    | reset b d => by_cases h : b = a <;> simp [
        InFlight.target, InFlight.weight, InFlight.src, h] <;> omega

/-- A ledger of `stale` entries about `a` only corrects `a` by its length. -/
theorem ledgerAt_of_stale {T : List InFlight} {a : Nat}
    (hT : ∀ x ∈ T, x.target = a ∧ x.src.isSome) : ledgerAt T a = -(T.length : Int) := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    rw [ledgerAt_cons, ih fun y hy => hT y (List.mem_cons_of_mem _ hy)]
    obtain ⟨h1, h2⟩ := hT x List.mem_cons_self
    obtain ⟨c, rfl⟩ := InFlight.eq_stale h1 h2
    simp only [InFlight.target, InFlight.weight, ite_true, List.length_cons]
    omega

section Counts

variable {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}

/-- The `stale` entries about `a` discount edges to it. -/
theorem GlobalCount.staleTo_le (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S)
    (a : Nat) : staleTo L a ≤ edgesFrom H S a := by
  let T := L.filter fun x => decide (x.target = a) && x.src.isSome
  have hst := h.stale_le
  have hTp : ∀ x ∈ T, x.target = a ∧ x.src.isSome := fun x hx => by
    have := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hT : ∀ x ∈ T, x.target = a → ∃ c ∈ S, x = .stale c a := fun x hx _ => by
    obtain ⟨h1, h2⟩ := hTp x hx
    obtain ⟨c, rfl⟩ := InFlight.eq_stale h1 h2
    exact ⟨c, stale_mem_support hS (fun src => hst src a) (List.mem_filter.mp hx).1, rfl⟩
  have hl := ledgerAt_stale hS.1 hT
  rw [ledgerAt_of_stale hTp] at hl
  have hcT : ∀ c, T.count (.stale c a) = L.count (.stale c a) := fun c => by
    simp only [T]
    simp [InFlight.target, InFlight.src]
  have hsum : ((S.map fun c => T.count (.stale c a)).sum : Nat) ≤ edgesFrom H S a :=
    sum_map_le fun c _ => (hcT c).symm ▸ hst c a
  have : staleTo L a = T.length := rfl
  omega

/-- A raw count covers what the threads hold beyond their pending and
skipped acquisitions, every edge that is not `stale`, and every drop
pending, less what resets left it short of its references. -/
theorem GlobalCount.count_ge (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S)
    {a : Nat} {o : Obj} {n : Nat} (ho : H a = some o) (haD : a ∉ D) (hn : rawCount o.1.rc = some n) :
    ((edgesFrom H S a - staleTo L a : Nat) : Int) + (held a - acquiring L a : Int) +
      L.count (.decPending a) - resetDown L a ≤ n := by
  have := h.count_eq hS ho haD hn
  have := ledgerAt_eq_counts L a
  have := h.staleTo_le hS a
  omega

/-- An edge's attributed pending increment read as a `stale` entry of
its edge: the same target and weight. -/
def InFlight.edgeAsStale : InFlight → InFlight
  | .edgeInc c a => .stale c a
  | x => x

theorem count_map_edgeAsStale (L : List InFlight) (c a : Nat) :
    (L.map InFlight.edgeAsStale).count (.stale c a) = L.count (.stale c a) + L.count (.edgeInc c a) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.count_cons, ih]
    cases x <;> simp [InFlight.edgeAsStale] <;> (try split) <;> (try simp_all) <;> omega

theorem staleTo_cons (x : InFlight) (L : List InFlight) (a : Nat) :
    staleTo (x :: L) a = (if x.target = a ∧ x.src.isSome then 1 else 0) + staleTo L a := by
  unfold staleTo
  rw [List.filter_cons]
  by_cases h : x.target = a ∧ x.src.isSome
  · simp only [h, decide_true, Bool.and_self, ite_true, List.length_cons, true_and]; omega
  · have : (decide (x.target = a) && x.src.isSome) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : x.target = a
      · exact .inr (by simpa [h1] using h)
      · exact .inl h1
    simp only [this, h, ite_false, Nat.zero_add]; rfl

theorem staleTo_map_edgeAsStale (L : List InFlight) (a : Nat) :
    staleTo (L.map InFlight.edgeAsStale) a = staleTo L a + edgeIncTo L a := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, staleTo_cons, staleTo_cons, edgeIncTo_cons, ih]
    cases x <;> simp only [InFlight.edgeAsStale, InFlight.target, InFlight.src, Option.isSome_some,
      Option.isSome_none, and_true, and_false, Bool.false_eq_true, ite_false] <;> (try split) <;> omega

theorem ledgerAt_map_edgeAsStale (L : List InFlight) (a : Nat) :
    ledgerAt (L.map InFlight.edgeAsStale) a = ledgerAt L a := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, ledgerAt_cons, ledgerAt_cons, ih]
    cases x <;> rfl

/-- The ledger with each attributed pending increment read as a `stale`
entry of its edge keeps the global count, when each edge's attributed
increments and `stale` entries are within its slots. -/
theorem GlobalCount.edgeAsStale (h : GlobalCount H held L D)
    (hpend : ∀ r a, 0 < L.count (.edgeInc r a) → ∃ o, H r = some o ∧
      L.count (.stale r a) + L.count (.edgeInc r a) ≤ o.2.refs.count a) :
    GlobalCount H held (L.map InFlight.edgeAsStale) D := by
  refine h.ledger (fun c => by rw [ledgerAt_map_edgeAsStale]) (fun c hc hU => ?_)
    (fun src c => ?_)
  · have h0 : ∀ r, L.count (.edgeInc r c) = 0 := fun r =>
      Nat.eq_zero_of_not_pos fun hp => by
        obtain ⟨hD, o, ho⟩ := h.target_live (List.count_pos_iff.mp hp) rfl
        rcases hc with hc | hc
        · exact hD hc
        · simp only [InFlight.target] at ho; rw [hc] at ho; cases ho
    refine hU.of_ledger rfl (fun x hx hxc => ?_) (fun src => by rw [count_map_edgeAsStale, h0]; rfl)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases y with
    | edgeInc r b =>
      simp only [InFlight.edgeAsStale, InFlight.target] at hxc; subst hxc
      have := h0 r; rw [List.count_eq_zero] at this; exact absurd hy this
    | _ => exact .inl hy
  · rw [count_map_edgeAsStale]
    rcases Nat.eq_zero_or_pos (L.count (.edgeInc src c)) with h0 | h0
    · rw [h0]; exact h.stale_le src c
    · obtain ⟨o, ho, hle⟩ := hpend src c h0; rw [ho]; exact hle

/-- **The `stale` entries and the attributed pending increments of edges
to `a` discount edges to it**, when each source with such an increment
has as many slots to `a` as both together (the discipline's
`pendingEdge`). -/
theorem GlobalCount.staleTo_add_edgeIncTo_le {H : LeanHeap} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S)
    (hpend : ∀ r a, 0 < L.count (.edgeInc r a) → ∃ o, H r = some o ∧
      L.count (.stale r a) + L.count (.edgeInc r a) ≤ o.2.refs.count a) (a : Nat) :
    staleTo L a + edgeIncTo L a ≤ edgesFrom H S a := by
  have hL := h.edgeAsStale hpend
  have := hL.staleTo_le hS a
  rwa [staleTo_map_edgeAsStale] at this

/-- A sum over a list strictly below another, pointwise below with one
member strictly. -/
theorem sum_map_lt_of_mem {S : List Nat} {f g : Nat → Nat} (h : ∀ b ∈ S, f b ≤ g b) {y : Nat}
    (hy : y ∈ S) (hlt : f y < g y) : (S.map f).sum < (S.map g).sum := by
  induction S with
  | nil => cases hy
  | cons b S ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · have := sum_map_le (S := S) fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
      omega
    · have := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) hy
      have := h b List.mem_cons_self
      omega

/-- **The edges a drop's exhausted set does not account for.** In the
global count, with each attributed pending increment within its edge's
slots: for a set `R` of objects with no `stale` entry or attributed
pending increment to `a`, the edges to `a` from outside `R` cover every
`stale` entry and attributed pending increment about `a`, and exceed them
when one object outside `R` has more slots to `a` than its own (a
lender's edge). -/
theorem GlobalCount.margin (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S)
    (hpend : ∀ r a, 0 < L.count (.edgeInc r a) → ∃ o, H r = some o ∧
      L.count (.stale r a) + L.count (.edgeInc r a) ≤ o.2.refs.count a)
    {R : List Nat} (hR : R.Nodup) (hRS : ∀ x ∈ R, x ∈ S) {a : Nat}
    (hnoR : ∀ y ∈ R, L.count (.stale y a) = 0 ∧ L.count (.edgeInc y a) = 0)
    {k : Nat} (hk : k ≤ 1) (hlend : k = 1 → ∃ y oy, y ∉ R ∧ H y = some oy ∧
      L.count (.stale y a) + L.count (.edgeInc y a) < oy.2.refs.count a) :
    staleTo L a + edgeIncTo L a + edgesFrom H R a + k ≤ edgesFrom H S a := by
  have hL := h.edgeAsStale hpend
  let L' := L.map InFlight.edgeAsStale
  let S' := S.filter fun x => !decide (x ∈ R)
  have hS' : S'.Nodup := hS.1.filter _
  have hperm : (R ++ S').Perm S := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hR, hS',
      fun x hx y hy hxy => ?_⟩) hS.1).mpr fun x => ?_
    · subst hxy; simp only [S', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      exact hy.2 hx
    · simp only [S', List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (h | h)
        · exact hRS x h
        · exact h.1
      · intro h; by_cases hx : x ∈ R
        · exact .inl hx
        · exact .inr ⟨h, hx⟩
  have hsplit : edgesFrom H S a = edgesFrom H R a + edgesFrom H S' a := by
    rw [← edgesFrom_perm hperm, edgesFrom_append]
  let T := L'.filter fun x => decide (x.target = a) && x.src.isSome
  have hst := hL.stale_le
  have hTp : ∀ x ∈ T, x.target = a ∧ x.src.isSome := fun x hx => by
    have := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hcT : ∀ c, T.count (.stale c a) = L'.count (.stale c a) := fun c => by
    simp only [T]
    simp [InFlight.target, InFlight.src]
  have hT : ∀ x ∈ T, x.target = a → ∃ c ∈ S', x = .stale c a := fun x hx _ => by
    obtain ⟨h1, h2⟩ := hTp x hx
    obtain ⟨c, rfl⟩ := InFlight.eq_stale h1 h2
    have hmem := (List.mem_filter.mp hx).1
    refine ⟨c, ?_, rfl⟩
    simp only [S', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨stale_mem_support hS (fun src => hst src a) hmem, fun hc => ?_⟩
    have h0 := hnoR c hc
    have hpos := List.count_pos_iff.mpr hmem
    simp only [L', count_map_edgeAsStale] at hpos
    omega
  have hl := ledgerAt_stale hS' hT
  rw [ledgerAt_of_stale hTp] at hl
  have hsum : ((S'.map fun c => T.count (.stale c a)).sum : Nat) + k ≤ edgesFrom H S' a := by
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · have := sum_map_le (S := S') (f := fun c => T.count (.stale c a))
        (g := fun c => ((H c).map fun o => o.2.refs.count a).getD 0) fun c _ => (hcT c).symm ▸ hst c a
      unfold edgesFrom; omega
    obtain ⟨y, oy, hyR, hy, hlt⟩ := hlend (by omega)
    have hyS : y ∈ S' := by
      simp only [S', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨hS.2 y (by rw [hy]; rfl), hyR⟩
    have := sum_map_lt_of_mem (S := S') (f := fun c => T.count (.stale c a))
      (g := fun c => ((H c).map fun o => o.2.refs.count a).getD 0)
      (fun c _ => (hcT c).symm ▸ hst c a) hyS (by
        show T.count (.stale y a) < ((H y).map fun o => o.2.refs.count a).getD 0
        rw [hcT, show L'.count (.stale y a) = L.count (.stale y a) + L.count (.edgeInc y a) from
          count_map_edgeAsStale L y a, hy]
        exact hlt)
    unfold edgesFrom; omega
  have : staleTo L' a = T.length := rfl
  have e : staleTo L' a = staleTo L a + edgeIncTo L a := staleTo_map_edgeAsStale L a
  omega

/-- **What a drop cannot exhaust.** In the global count, with each
attributed pending increment within its edge's slots and none, nor any
`stale` entry, from an object the drop of `a` can exhaust to `c`: an
object `c` off the deletion list whose references, edges outside what
the drop exhausts and lasting additions exceed the drop's own reference
(when `c = a`) and its pending, skipped and undercounting acquisitions, by
one, or by none and an edge from an object the drop cannot exhaust that
its ledger does not discount (a lender's), is not exhausted. -/
theorem GlobalCount.not_exhausts (h : GlobalCount H held L D)
    (hpend : ∀ r a, 0 < L.count (.edgeInc r a) → ∃ o, H r = some o ∧
      L.count (.stale r a) + L.count (.edgeInc r a) ≤ o.2.refs.count a)
    {a c : Nat} (hcD : c ∉ D)
    (hno : ∀ y, DropExhausts H a y → L.count (.stale y c) = 0 ∧ L.count (.edgeInc y c) = 0)
    {k : Nat} (hk : k ≤ 1) (hlend : k = 1 → ∃ y oy, ¬ DropExhausts H a y ∧ H y = some oy ∧
      L.count (.stale y c) + L.count (.edgeInc y c) < oy.2.refs.count c)
    (hm : (if c = a then 1 else 0) + L.count (.incPending c) + L.count (.skippedInc c) +
      resetDown L c < held c + L.count (.decPending c) + L.count (.skippedDrop c) +
        L.count (.ghost c) + resetUp L c + k) :
    ¬ DropExhausts H a c := by
  intro hE
  have hG := h
  obtain ⟨S, hS, -⟩ := hG
  cases hE with
  | @mk _ o n R ho hn hR hRex hle =>
    have hRS : ∀ x ∈ R, x ∈ S := fun x hx => by
      cases hRex x hx with
      | mk _ hx' _ _ _ _ => exact hS.2 x (by rw [hx']; rfl)
    have hmar := h.margin hS hpend hR hRS (a := c) (fun y hy => hno y (hRex y hy)) hk
      (fun e => let ⟨y, oy, hy, hoy, hlt⟩ := hlend e
        ⟨y, oy, fun hm => hy (hRex y hm), hoy, hlt⟩)
    have hc := h.count_eq hS ho hcD (rawCount_of_logical hn)
    have hl := ledgerAt_eq_counts L c
    unfold acquiring at hl
    split at hm <;> split at hle <;> omega

/-- **A funded owning chain is not what a drop can exhaust**
(`GlobalCount.not_exhausts` along the chain): off the deletion list, its
first object held beyond the drop's own reference (when it is the dropped
object) and its pending acquisitions, each next one with an owning edge,
undiscounted by the ledger, from the one before, held at least as far.
Heap and ledger alone: the discipline's lenders
(`DisciplineP.lender_not_exhausts`), the call's own loan
(`DisciplineS.callChain_not_exhausts`), and any freed set contained in
`DropExhausts` at its start use it. -/
theorem GlobalCount.chain_not_exhausts (h : GlobalCount H held L D)
    (hpend : ∀ r a, 0 < L.count (.edgeInc r a) → ∃ o, H r = some o ∧
      L.count (.stale r a) + L.count (.edgeInc r a) ≤ o.2.refs.count a)
    {a : Nat}
    (hno : ∀ y, DropExhausts H a y → ∀ c, L.count (.stale y c) = 0 ∧ L.count (.edgeInc y c) = 0)
    (hund : ∀ y, DropExhausts H a y → L.count (.skippedInc y) = 0 ∧ resetDown L y = 0)
    {nodes : List Nat} (hD : ∀ y ∈ nodes, y ∉ D)
    (hedge : ∀ k (hk : k + 1 < nodes.length), ∃ o, H nodes[k] = some o ∧
      L.count (.stale nodes[k] nodes[k + 1]) + L.count (.edgeInc nodes[k] nodes[k + 1]) <
        o.2.refs.count nodes[k + 1])
    (hroot : ∀ h0 : 0 < nodes.length,
      (if nodes[0] = a then 1 else 0) + L.count (.incPending nodes[0]) < held nodes[0])
    (hrest : ∀ y ∈ nodes.tail, (if y = a then 1 else 0) + L.count (.incPending y) ≤ held y) :
    ∀ y ∈ nodes, ¬ DropExhausts H a y := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  clear hy
  induction i with
  | zero =>
    intro hE
    obtain ⟨h1, h2⟩ := hund _ hE
    have hr := hroot hi
    refine h.not_exhausts hpend (hD _ (List.getElem_mem hi)) (fun y hy => hno y hy _)
      (Nat.zero_le 1) (fun e => absurd e (by omega)) ?_ hE
    rw [h1, h2]; omega
  | succ k ih =>
    intro hE
    obtain ⟨h1, h2⟩ := hund _ hE
    have hnot := ih (by omega)
    obtain ⟨o, ho, hlt⟩ := hedge k hi
    have hr := hrest _ (List.mem_iff_getElem.mpr
      ⟨k, by rw [List.length_tail]; omega, by rw [List.getElem_tail]⟩)
    refine h.not_exhausts hpend (hD _ (List.getElem_mem hi)) (fun y hy => hno y hy _)
      (Nat.le_refl 1) (fun _ => ⟨nodes[k], o, hnot, ho, hlt⟩) ?_ hE
    rw [h1, h2]; omega

end Counts

/-! ## The call's protection -/

/-- A per-state bound on `a`'s count that keeps other threads' drops
from reaching the call's `hc a` references: the committed references
to `a` (what the threads hold, the edges that are not `stale`, and the
lasting corrections that add, skipped drops, ghosts and resets that
left the count above its references, less every pending or skipped
acquisition, a thread's or an edge's, and every reset that left the
count below its references) are at least the call's, and at least one.
A skipped acquisition whose reference was since dropped at a frozen
count is offset by that drop's `skippedDrop` entry. It is arithmetic, re-established at every step (`EnvRC` asks it
of each state): it does not say which committed references are the
call's, which is the ownership discipline's, nor that what keeps `a`
stays (an edge from an object another thread is deleting can turn
`stale` at the next step). -/
def Protects (H : LeanHeap) (held hc : Nat → Nat) (L : List InFlight) (a : Nat) : Prop :=
  ∃ S, Support H S ∧ max (hc a) 1 + acquiring L a + staleTo L a + resetDown L a ≤
    held a + edgesFrom H S a + L.count (.skippedDrop a) + L.count (.ghost a) + resetUp L a

/-- A protected count with a drop pending covers the call's references
and that drop, and is at least 2: the drop is not the final one. -/
theorem GlobalCount.protects_count {H : LeanHeap} {held hc : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {a : Nat} (hp : Protects H held hc L a)
    {o : Obj} {n : Nat} (ho : H a = some o) (haD : a ∉ D) (hn : rawCount o.1.rc = some n)
    (hd : .decPending a ∈ L) : (hc a : Int) + 1 ≤ n ∧ 2 ≤ n := by
  have hpos := List.count_pos_iff.mpr hd
  obtain ⟨S, hS, hk⟩ := hp
  have := h.count_eq hS ho haD hn
  have := ledgerAt_eq_counts L a
  have : hc a ≤ max (hc a) 1 := Nat.le_max_left _ _
  have : 1 ≤ max (hc a) 1 := Nat.le_max_right _ _
  omega

/-! ## Other threads' RC steps -/

/-- One step of another thread, relative to the protected objects `Q`,
from a ledger `L` (a multiset: `GlobalCount.perm`, so the entries a step
consumes are matched up to reordering): the atomic add of `k` pending
increments to a multi-threaded count (`fetch_sub`, its 32-bit wrapped
value), one chunk of at most `LEAN_RC_INC_MAX`; the atomic add of 1 of a
pending drop to a multi-threaded count that does not reach 0 (on a
protected object, by `GlobalCount.protects_count`, none does); a step
that writes no count (an increment's or a drop's check, a skip, an
acquisition, a release: they change only the ledger and what the threads
hold); or any step that leaves the objects of `Q` alone.

It over-approximates: the ledger does not record which pending
increments passed their check, so a commit of any of them is admitted,
including one whose check, not yet run, would find the count frozen and
skip. More environment steps only strengthen what is proved of a call
among them. -/
inductive RCEnvStep (Q : Nat → Prop) (L : List InFlight) : LeanHeap → LeanHeap → Prop
  | commitInc {H : LeanHeap} {a k : Nat} {o : Obj} {L₀ : List InFlight} :
      L.Perm (L₀ ++ List.replicate k (.incPending a)) → H a = some o → o.1.rc < 0 →
      Layout.rcStuckSt < o.1.rc → k ≤ Layout.rcIncMax →
      RCEnvStep Q L H (H.setRc a (wrap32 (o.1.rc - k)))
  | commitDec {H : LeanHeap} {a : Nat} {o : Obj} {L₀ : List InFlight} :
      L.Perm (.decPending a :: L₀) → H a = some o → o.1.rc < -1 → Layout.rcStuckSt < o.1.rc →
      RCEnvStep Q L H (H.setRc a (o.1.rc + 1))
  | noWrite {H : LeanHeap} : RCEnvStep Q L H H
  | away {H H' : LeanHeap} : (∀ a, Q a → H' a = H a) → RCEnvStep Q L H H'

/-- Another thread's step, from a state of the global invariant within
the headroom bound, in which the call's `hc` references protect every
object of `Q` there is, unless it is persistent (count 0: no RC step
writes it, and no drop reclaims it, so a call may borrow one with no
counted owner left; a compacted region's storage can still be released
by `lean_compacted_region_free`, which `View.lean` already excludes); an address of `Q` without an object, one the call
allocates later, say, is only kept as it is. The ledger, holdings and
deletion list are the global state's at that step: the claim (trusted,
docs/TRUST.md) is that every step another thread's RC primitives take is
an `RCEnvStep` from it. Each step's state is chosen afresh: `EnvRC` is a
condition on the heap's steps, and does not carry the RC state from one
step to the next (`GlobalInv.lean`'s step lemmas do). -/
def EnvRC (Q : Nat → Prop) (hc : Nat → Nat) (H H' : LeanHeap) : Prop :=
  ∃ held L D, GlobalCount H held L D ∧ Headroom H L D (fun _ => 0) ∧
    (∀ a o, Q a → H a = some o → a ∉ D ∧ (o.1.rc = 0 ∨ Protects H held hc L a)) ∧
    RCEnvStep Q L H H'

/-- The attributed pending increments read the ledger as a multiset. -/
theorem edgeIncTo_perm {L L' : List InFlight} (hp : L.Perm L') (a : Nat) :
    edgeIncTo L a = edgeIncTo L' a := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [edgeIncTo_cons, edgeIncTo_cons, ih]
  | swap x y L => rw [edgeIncTo_cons, edgeIncTo_cons, edgeIncTo_cons, edgeIncTo_cons]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- The headroom bound reads the ledger as a multiset. -/
theorem Headroom.perm {H : LeanHeap} {L L' : List InFlight} {D : List Nat} {S : Nat → Nat}
    (h : Headroom H L D S) (hp : L.Perm L') : Headroom H L' D S := by
  intro a o ho haD hrc hst
  obtain ⟨h1, h2⟩ := h a o ho haD hrc hst
  rw [← hp.count_eq, ← hp.count_eq]
  exact ⟨h1, fun hs => h2 (hs.imp id fun hu => hu.mono fun _ => hp.mem_iff.mpr)⟩

/-- Under the headroom bound, the atomic add of pending increments to a
multi-threaded count does not wrap. -/
theorem Headroom.wrap32_commitInc {H : LeanHeap} {held : Nat → Nat} {D : List Nat}
    {L₀ : List InFlight} {a k : Nat} {o : Obj} {S : Nat → Nat}
    (hG : GlobalCount H held (L₀ ++ List.replicate k (.incPending a)) D)
    (hH : Headroom H (L₀ ++ List.replicate k (.incPending a)) D S) (ho : H a = some o)
    (hrc : o.1.rc < 0) (hst : Layout.rcStuckSt < o.1.rc) :
    wrap32 (o.1.rc - k) = o.1.rc - k ∧ Layout.rcStuckSt < o.1.rc - k ∧ o.1.rc - k < 0 := by
  have hk : Layout.rcStuckSt < o.1.rc - k ∧ o.1.rc - k < 0 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; exact ⟨by simpa using hst, by simpa using hrc⟩
    · have hm : InFlight.incPending a ∈ L₀ ++ List.replicate k (.incPending a) :=
        List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      exact hH.commitInc_stays_shared ho (hG.target_live hm rfl).1 hrc hst (by
        rw [List.count_append, List.count_replicate_self]; omega)
  refine ⟨?_, hk⟩
  have := hk.1
  simp only [wrap32, Layout.rcStuckSt, Layout.intMin] at this ⊢
  omega

/-- Each such step is a `RelyStrict` step for the call: increments only
lower a multi-threaded count, and a drop's commit leaves a protected one
multi-threaded with the call's references: `Protects` covers them by the
committed references, and the raw count records the pending drop besides
those (`GlobalCount.protects_count`). -/
theorem EnvRC.relyStrict {Q : Nat → Prop} {hc : Nat → Nat} {H H' : LeanHeap}
    (h : EnvRC Q hc H H') : RelyStrict Q hc H H' := by
  obtain ⟨held, L, D, hG, hH, hQ, hs⟩ := h
  cases hs with
  | commitInc hL ho hrc hst _ =>
    obtain ⟨hw, hst', hneg⟩ := (hH.perm hL).wrap32_commitInc (hG.perm hL) ho hrc hst
    refine RelyStrict.setRc fun _ o' ho' => ?_
    rw [ho] at ho'; cases ho'
    unfold RelyCountStrict; rw [hw]; split
    · exact ⟨hst', hneg, fun hle => by omega⟩
    · omega
  | @commitDec a o L₀ hL ho hrc hst =>
    refine RelyStrict.setRc fun ha o' ho' => ?_
    rw [ho] at ho'; cases ho'
    obtain ⟨haD, hp⟩ := hQ a o ha ho
    have hp := hp.resolve_left (by omega)
    have hn := rawCount_neg (by omega) hst
    have := hG.protects_count hp ho haD hn (hL.mem_iff.mpr List.mem_cons_self)
    unfold RelyCountStrict; split
    · exact ⟨by omega, by omega, fun _ => by omega⟩
    · omega
  | noWrite => exact RelyStrict.refl Q H
  | away he =>
    intro a ha
    have e := he a ha
    refine ⟨by unfold SameShape; rw [e], fun o o' ho ho' => ?_⟩
    rw [e, ho] at ho'; cases ho'; exact ⟨rfl, RelyCountStrict.refl _ _⟩

/-- Each such step is a `Rely` step for the call, as `EnvRC.relyStrict`. -/
theorem EnvRC.rely {Q : Nat → Prop} {hc : Nat → Nat} {H H' : LeanHeap} (h : EnvRC Q hc H H') :
    Rely Q hc H H' := by
  obtain ⟨held, L, D, hG, hH, hQ, hs⟩ := h
  cases hs with
  | commitInc hL ho hrc hst _ =>
    obtain ⟨hw, hst', hneg⟩ := (hH.perm hL).wrap32_commitInc (hG.perm hL) ho hrc hst
    refine Rely.setRc fun _ o' ho' => ?_
    rw [ho] at ho'; cases ho'
    unfold RelyCount; rw [hw]; split
    · exact ⟨hst', hneg, fun hle => hle.elim (fun _ => .inl (by omega)) fun _ => .inr (by omega)⟩
    · omega
  | @commitDec a o L₀ hL ho hrc hst =>
    refine Rely.setRc fun ha o' ho' => ?_
    rw [ho] at ho'; cases ho'
    obtain ⟨haD, hp⟩ := hQ a o ha ho
    have hp := hp.resolve_left (by omega)
    have hn := rawCount_neg (by omega) hst
    have := hG.protects_count hp ho haD hn (hL.mem_iff.mpr List.mem_cons_self)
    unfold RelyCount; split
    · exact ⟨by omega, by omega, fun _ => .inl (by omega)⟩
    · omega
  | noWrite => exact Rely.refl Q H
  | away he =>
    intro a ha
    have e := he a ha
    refine ⟨by unfold SameShape; rw [e], fun o o' ho ho' => ?_⟩
    rw [e, ho] at ho'; cases ho'; exact ⟨rfl, RelyCount.refl _ _⟩

/-- The two commits are the global invariant's steps: the commit of
pending increments (`GlobalCount.commitInc_headroom`) or of a pending
drop (`GlobalCount.commitDec_mt`); a step that writes no count leaves
the heap as it is; any other step leaves `Q` alone, and that is all this
shows of it (it may write counts or free objects elsewhere: whether the
invariant survives is the other step lemmas', for each concrete step). -/
theorem RCEnvStep.globalCount {Q : Nat → Prop} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} {H H' : LeanHeap} {S : Nat → Nat} (hG : GlobalCount H held L D) (hH : Headroom H L D S)
    (hs : RCEnvStep Q L H H') :
    (∃ L', GlobalCount H' held L' D) ∨ H' = H ∨ ∀ a, Q a → H' a = H a := by
  cases hs with
  | @commitInc a k o L₀ hL ho hrc hst hk =>
    obtain ⟨hw, -, -⟩ := (hH.perm hL).wrap32_commitInc (hG.perm hL) ho hrc hst
    left; rw [hw]; exact ⟨L₀, (hG.perm hL).commitInc_headroom (hH.perm hL) ho hrc hst hk⟩
  | commitDec hL ho hrc hst =>
    left; exact ⟨_, (hG.perm hL).commitDec_mt ho hrc hst⟩
  | noWrite => right; left; rfl
  | away he => right; right; exact he

/-! ## Calls among other threads' RC steps -/

/-- `CallRun`'s per-call accounting holds among other threads' RC steps
that keep the call's objects protected. -/
theorem CallRun.balanced_rc
    {step : LeanHeap → LeanHeap → (Nat → Nat) → (Nat → Nat) → (Nat → Int) → Prop}
    {hc : Nat → Nat} {W : List Nat}
    (hstep : ∀ H H' c p d, step H H' c p d → CallBalanced H H' W c p d)
    {H H' : LeanHeap} {c p : Nat → Nat} {d : Nat → Int}
    (h : CallRun step (EnvRC (fun a => a ∈ W) hc) H H' c p d) : CallBalanced H H' W c p d :=
  h.balanced (held := hc) hstep fun _ _ he => he.rely

open Classical in
/-- `H` cut down to the footprint of `p`: the objects the call reads
from `p`, and nothing else. -/
noncomputable def LeanHeap.footOf (H : LeanHeap) (p : Nat) : LeanHeap := fun a =>
  if Footprint H p a then H a else none

/-- The safe-publication premise (PLAN.md, milestone 5, *Needs*), at
the heap level: the reader `rd` the call's thread sees holds the
footprint of the graph of `p` in `H` (`EncodesView` of `H` cut down to
that footprint, so that what other objects of `H` hold, a `stale` slot
outliving its target in an unrelated deletion, say, does not matter).
`EncodesView` checks the reader along stable edges (`ObjBody.stableFields`)
only, so this covers what `ValueAt` reads, not reads through a
closure's captures or an opaque object's slots. It bundles two premises
of different kinds: that the cut-down heap encodes at all (structural:
closed, disjoint, each object laid out; a dangling slot anywhere in the
physical footprint, even behind an opaque edge, breaks it), a fact about
`H` the call has to supply; and that the reader agrees with that
encoding along the stable footprint (visibility), which is what
happens-before edges give. Under a weak memory model this needs a happens-before edge from each
object's initialisation, and from each ownership handoff, to the call: it
is a premise here, to be discharged with the C memory model (the module
docstring). -/
def SafelyPublished (A : AddrProfile) (H : LeanHeap) (p : Nat) (rd : ByteReader) : Prop :=
  EncodesView A (H.footOf p) (· = p) rd

theorem LeanHeap.footOf_sameShape {H : LeanHeap} {p a : Nat} (h : Footprint H p a) :
    SameShape H (H.footOf p) a := by
  unfold SameShape LeanHeap.footOf; simp [h]

/-- An object of the cut-down heap is one of `H`'s, in the footprint. -/
theorem LeanHeap.footOf_some {H : LeanHeap} {p a : Nat} {o : Obj} (h : H.footOf p a = some o) :
    Footprint H p a ∧ H a = some o := by
  unfold LeanHeap.footOf at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- What the cut-down heap reaches through stable edges, `H` does. -/
theorem LeanHeap.Reaches.of_footOf {H : LeanHeap} {p a : Nat} {roots : Nat → Prop}
    (h : (H.footOf p).Reaches roots a) : H.Reaches roots a := by
  induction h with
  | root h => exact .root h
  | step _ ho hb ih => exact .step ih (LeanHeap.footOf_some ho).2 hb

/-! ## The safe-publication premise, split

`SafelyPublished A H p rd` asks for some reader `rd₀` that encodes the
cut-down heap `H.footOf p` and agrees with `rd` along its stable
footprint. It splits into a structural part, `Encodes A (H.footOf p)
rd'` for the run's own bytes `rd'` (derived from a run of the global
state, `RelyPublish.lean`), and a visibility part, `ReaderAgrees`: the
reading thread's reader `rd` agrees with `rd'` on exactly the bytes
`EncodesView` reads (`StableFootBytes`). Given the structural part, the
premise is that agreement, no more and no less
(`safelyPublished_iff_readerAgrees`). -/

/-- The bytes `EncodesView` reads of `p`'s graph in `H`, from the root
`p`: each `Obj.footprint` span (a constructor's tag byte, object fields
and scalars; an array's size and elements; a scalar array's or a
string's size, length and data; nothing of a closure or an opaque
object, and no `m_rc`) of each object reachable from `p` through
stable edges (`LeanHeap.Reaches`, `ObjBody.stableFields`). -/
def StableFootBytes (H : LeanHeap) (p : Nat) (x : Nat) : Prop :=
  ∃ a o, H.Reaches (· = p) a ∧ H a = some o ∧ ∃ sp ∈ o.footprint, a + sp.1 ≤ x ∧ x < a + sp.1 + sp.2.length

/-- **The visibility premise** (trusted, docs/TRUST.md): the reading
thread's reader `rd` agrees with the run's bytes `rd'` on the bytes
`EncodesView` reads of `p`'s graph in `H` (`StableFootBytes H p`).
Under a weak memory model this is exactly what a happens-before edge
from each object's initialisation, and from each ownership handoff, to
the reading call must give: that the reading thread sees, at each of
those bytes, the value the run's sequentially consistent bytes hold.
It is not derived here: discharging it with the C memory model belongs
to kim-em/lean-c-ffi-proofs (`lean-verified-c-compiler`'s milestone
10). It says nothing of `m_rc` (no footprint span holds it), which the
`m_rc` premise covers. -/
def ReaderAgrees (H : LeanHeap) (p : Nat) (rd rd' : ByteReader) : Prop :=
  ∀ x, StableFootBytes H p x → rd x = rd' x

/-- Agreement along `H`'s stable footprint gives agreement along the
cut-down heap's, which is the smaller. -/
theorem ReaderAgrees.footOf {H : LeanHeap} {p : Nat} {rd rd' : ByteReader}
    (h : ReaderAgrees H p rd rd') : ReaderAgrees (H.footOf p) p rd rd' :=
  fun x ⟨a, o, hr, ho, sp, hs, h1, h2⟩ =>
    h x ⟨a, o, hr.of_footOf, (LeanHeap.footOf_some ho).2, sp, hs, h1, h2⟩

/-- In a heap with no object at a tagged scalar's (odd) address, an
object reached from `p` through stable edges is in `p`'s footprint, and
reached in the cut-down heap: each stable edge to an object is a
reference. -/
theorem LeanHeap.Reaches.to_footOf {H : LeanHeap} {p a : Nat}
    (hns : ∀ a o, H a = some o → ¬ IsScalar a) (h : H.Reaches (· = p) a) (ha : (H a).isSome) :
    Footprint H p a ∧ (H.footOf p).Reaches (· = p) a := by
  obtain ⟨oa, hoa⟩ := Option.isSome_iff_exists.mp ha
  have hna := hns a oa hoa
  induction h generalizing oa with
  | root h => exact ⟨Reachable.root (roots := fun a => a = p ∧ ¬ IsScalar a) ⟨h, hna⟩, .root h⟩
  | @step b c o _ hb hc ih =>
    obtain ⟨hfb, hrb⟩ := ih (by simp [hb]) o hb (hns b o hb)
    refine ⟨Reachable.edge hfb hb ?_, .step hrb (by simp [LeanHeap.footOf, hfb, hb]) hc⟩
    obtain ⟨hd, body⟩ := o
    cases body <;> simp_all [ObjBody.stableFields, ObjBody.refs, ObjBody.fields]

/-- In a heap with no object at a tagged scalar's address, `H` and its
cut-down heap have the same stable footprint bytes, so agreement along
either is the same premise. -/
theorem readerAgrees_footOf_iff {H : LeanHeap} {p : Nat} {rd rd' : ByteReader}
    (hns : ∀ a o, H a = some o → ¬ IsScalar a) :
    ReaderAgrees (H.footOf p) p rd rd' ↔ ReaderAgrees H p rd rd' := by
  refine ⟨fun h x ⟨a, o, hr, ho, sp, hs, h1, h2⟩ => h x ⟨a, o, ?_, ?_, sp, hs, h1, h2⟩,
    ReaderAgrees.footOf⟩
  · exact (hr.to_footOf hns (by simp [ho])).2
  · simp [LeanHeap.footOf, (hr.to_footOf hns (by simp [ho])).1, ho]

/-- The run's bytes agree with themselves. -/
theorem ReaderAgrees.refl (H : LeanHeap) (p : Nat) (rd : ByteReader) : ReaderAgrees H p rd rd :=
  fun _ _ => rfl

/-- **The split, given the structural part**: when the bytes `rd'` encode
the cut-down heap, a reader is safely published exactly when it agrees
with `rd'` along the cut-down heap's stable footprint. -/
theorem safelyPublished_iff_readerAgrees {H : LeanHeap} {p : Nat} {rd rd' : ByteReader}
    (hE : Encodes A (H.footOf p) rd') :
    SafelyPublished A H p rd ↔ ReaderAgrees (H.footOf p) p rd rd' := by
  constructor
  · rintro ⟨rd₀, hE₀, hag⟩ x ⟨a, o, hr, ho, sp, hs, h1, h2⟩
    have e₀ := hag a o hr ho sp hs x h1 h2
    have e' := ((hE₀.objAt ho).footAt sp hs).agree ((hE.objAt ho).footAt sp hs) x h1 h2
    rw [e₀, e']
  · intro hag
    exact ⟨rd', hE, fun a o hr ho sp hs x h1 h2 => hag x ⟨a, o, hr, ho, sp, hs, h1, h2⟩⟩

/-- **Structural and visibility parts give the safe-publication
premise**: bytes `rd'` encoding the cut-down heap, and a reader agreeing
with them along the cut-down heap's stable footprint (`ReaderAgrees`). -/
theorem SafelyPublished.of_readerAgrees {H : LeanHeap} {p : Nat} {rd rd' : ByteReader}
    (hE : Encodes A (H.footOf p) rd') (hag : ReaderAgrees (H.footOf p) p rd rd') :
    SafelyPublished A H p rd :=
  (safelyPublished_iff_readerAgrees hE).mpr hag

/-- The bytes that encode the cut-down heap are safely published. -/
theorem SafelyPublished.of_encodes {H : LeanHeap} {p : Nat} {rd : ByteReader}
    (hE : Encodes A (H.footOf p) rd) : SafelyPublished A H p rd :=
  .of_readerAgrees hE (.refl _ p rd)

/-- A call holding references to `p` reads, at the end of a run among
other threads' RC steps, the value `p` held at entry, when its own steps
are `RelyStrict` steps on what `p` reaches (they keep those objects' shapes
and `m_cs_sz`, and move their counts only as `RelyCountStrict` allows, the
floor outright, as the atomic model's other threads do, `EnvRC.relyStrict`:
a call whose own steps move a count otherwise needs its own frame
argument) and
its thread's reader is safely published; and `p`, multi-threaded at entry with the call's references
counted, stays multi-threaded, never exclusive (`lean_is_exclusive` is
false), with at least the call's references, whatever the other threads'
increments and drops in between. -/
theorem Interleaved.valueAt_rc {own : LeanHeap → LeanHeap → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {hc : Nat → Nat} {H H' : LeanHeap} {x : α} {p : Nat} {rd' : ByteReader}
    (hown : ∀ H₁ H₂, own H₁ H₂ → RelyStrict (Footprint H p) hc H₁ H₂)
    (hrun : Interleaved own (EnvRC (Footprint H p) hc) H H')
    (hx : LeanRepr.boxed H x p) (hpub : SafelyPublished A H' p rd') :
    ValueAt A rd' p x ∧ LeanRepr.boxed H' x p ∧
      (¬ IsScalar p → ∀ o o', H p = some o → H' p = some o' → o.1.rc < 0 →
        (hc p : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧ (hc p : Int) ≤ -o'.1.rc) := by
  have hr := hrun.relyStrict hown fun _ _ he => he.relyStrict
  have hb : LeanRepr.boxed H' x p := LeanRepr.Local.frame (fun a ha => (hr a ha).1) hx
  refine ⟨⟨H'.footOf p, hpub, LeanRepr.Local.frame (fun _ ha => LeanHeap.footOf_sameShape ha) hb⟩,
    hb, fun hp o o' ho ho' hmt hle => ?_⟩
  have hq : Footprint H p p := Reachable.root ⟨rfl, hp⟩
  have hc' := ((hr p hq).2 o o' ho ho').2
  have hc' := hc'.of_neg hmt
  exact ⟨hc'.1, by omega, hc'.2 hle⟩

/-- `Interleaved.valueAt_rc` with its premise split: bytes `rd'` encoding
the cut-down heap at the end (structural; the atomic model's states are
heaps, with no bytes, so it is a premise here, unlike in a run of the
global state, `GRun.footEncodes`), and the reading thread's reader `rd`
agreeing with them along the cut-down heap's stable footprint
(`ReaderAgrees`, the visibility premise for `lean-verified-c-compiler`'s
milestone 10). The cut-down heap's, not `H'`'s: an object of `H'` at a
tagged scalar's address (which no layout allows, but the atomic model's
heaps do not exclude) would put bytes the call never reads in `H'`'s. -/
theorem Interleaved.valueAt_rc_agrees {own : LeanHeap → LeanHeap → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {hc : Nat → Nat} {H H' : LeanHeap} {x : α} {p : Nat} {rd rd' : ByteReader}
    (hown : ∀ H₁ H₂, own H₁ H₂ → RelyStrict (Footprint H p) hc H₁ H₂)
    (hrun : Interleaved own (EnvRC (Footprint H p) hc) H H')
    (hx : LeanRepr.boxed H x p) (hE : Encodes A (H'.footOf p) rd')
    (hag : ReaderAgrees (H'.footOf p) p rd rd') :
    ValueAt A rd p x ∧ LeanRepr.boxed H' x p ∧
      (¬ IsScalar p → ∀ o o', H p = some o → H' p = some o' → o.1.rc < 0 →
        (hc p : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧ (hc p : Int) ≤ -o'.1.rc) :=
  hrun.valueAt_rc hown hx (.of_readerAgrees hE hag)

/-- The case of a call that only reads: its own steps change nothing. -/
theorem Interleaved.reads_valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] {hc : Nat → Nat}
    {H H' : LeanHeap} {x : α} {p : Nat} {rd' : ByteReader}
    (hrun : Interleaved (fun H₁ H₂ => H₂ = H₁) (EnvRC (Footprint H p) hc) H H')
    (hx : LeanRepr.boxed H x p) (hpub : SafelyPublished A H' p rd') :
    ValueAt A rd' p x ∧ LeanRepr.boxed H' x p ∧
      (¬ IsScalar p → ∀ o o', H p = some o → H' p = some o' → o.1.rc < 0 →
        (hc p : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧ (hc p : Int) ≤ -o'.1.rc) :=
  hrun.valueAt_rc (fun H₁ H₂ (e : H₂ = H₁) => by subst e; exact RelyStrict.refl _ _) hx hpub

end LeanObjectModel
