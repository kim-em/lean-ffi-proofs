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

- `staleTo`, `acquiring`: the ledger's `stale` entries about an object,
  and its pending and skipped acquisitions; `ledgerAt_eq_counts` splits
  the ledger by entry kind, and `GlobalCount.count_ge` bounds a raw
  count below by what the threads hold beyond their acquisitions, the
  edges that are not `stale`, and the drops pending.
- `Protects`: the per-call count `GlobalCount.held_le`'s docstring asks
  for. The call's `hc a` references to `a` are committed ones (among
  what the threads hold beyond every pending or skipped acquisition), and
  the call holds one, or an owning (not `stale`) edge keeps `a`, as an
  edge from an object the call protects does. Then a protected count
  with a drop pending is at least 2 and covers the call's references and
  that drop (`GlobalCount.protects_count`): no other thread's drop of a
  protected object is the final one, so `RCEnvStep` need not describe
  one.
- `RCEnvStep`, `EnvRC`: another thread's step: the atomic add of
  pending increments (`lean_inc_ref_n`'s `fetch_sub`, at its wrapped
  32-bit value) or of a pending drop (`lean_dec_ref_cold`'s add of 1,
  not the final one) on a multi-threaded count, a step that writes no
  count (a check, an acquisition, a release, a skip), or any step that
  leaves the protected objects alone (`Rely`'s *elsewhere*: frees,
  allocations, final drops of objects the call does not reach); taken
  from a state of the global invariant within the headroom bound in
  which the call's references protect every protected object.
- `EnvRC.rely`: each such step is a `Rely` step. `RCEnvStep.globalCount`:
  its count-writing steps are the ledger's (`GlobalCount.commitInc_headroom`,
  `GlobalCount.commitDec_mt`), so the global invariant carries on.
- `CallRun.balanced_rc`: the per-call accounting of `CallRun` holds
  among such steps. `Interleaved.valueAt_rc`: a call whose own steps
  keep the shapes of what it reads (a call that only reads, say,
  `Interleaved.reads_valueAt`) reads the value it held at entry,
  whatever RC traffic other threads interleave, and the object stays
  multi-threaded, never exclusive, with at least the call's references.

The safe-publication premise. Sound counts and an unchanged abstract
heap do not give the call's reads under a weak memory model: a
`ByteArray` initialised by one thread and handed over through a relaxed
store races with the extern's payload reads (PLAN.md, milestone 5,
*Needs*). The heap here is one sequentially consistent view, so what a
call's thread reads has to be tied to it by a premise: `SafelyPublished
H p rd`, the reader the call's thread sees holds the footprint of `p`'s
graph in `H`, which a happens-before edge from each object's
initialisation and from each handoff to the call gives. It is a named
hypothesis of `Interleaved.valueAt_rc`; deriving it from happens-before
edges needs the C memory model, and belongs with the concurrent
per-invocation statement (kim-em/lean-c-ffi-proofs, from
`lean-verified-c-compiler`'s milestone 10), not here.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## What the ledger says about a count -/

/-- The `stale` entries about `a`. -/
def staleTo (L : List InFlight) (a : Nat) : Nat :=
  (L.filter fun x => decide (x.target = a) && x.src.isSome).length

/-- The acquisitions of a reference to `a` its count does not include:
pending (`incPending`) or skipped at a frozen count (`skippedInc`). -/
def acquiring (L : List InFlight) (a : Nat) : Nat :=
  L.count (.incPending a) + L.count (.skippedInc a)

/-- The ledger of `a`, by entry kind. -/
theorem ledgerAt_eq_counts (L : List InFlight) (a : Nat) :
    ledgerAt L a = ((L.count (.decPending a) + L.count (.skippedDrop a) + L.count (.ghost a) : Nat) : Int)
      - acquiring L a - staleTo L a := by
  induction L with
  | nil => simp [ledgerAt_nil, staleTo, acquiring]
  | cons x L ih =>
    rw [ledgerAt_cons, ih]
    unfold staleTo acquiring
    cases x with
    | incPending b => by_cases h : b = a <;> simp [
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
pending. -/
theorem GlobalCount.count_ge (h : GlobalCount H held L D) {S : List Nat} (hS : Support H S)
    {a : Nat} {o : Obj} {n : Nat} (ho : H a = some o) (haD : a ∉ D) (hn : rawCount o.1.rc = some n) :
    ((edgesFrom H S a - staleTo L a : Nat) : Int) + (held a - acquiring L a : Int) +
      L.count (.decPending a) ≤ n := by
  have := h.count_eq hS ho haD hn
  have := ledgerAt_eq_counts L a
  have := h.staleTo_le hS a
  omega

end Counts

/-! ## The call's protection -/

/-- The call's `hc a` references to `a` protect it against other
threads' drops: they are among the threads' committed references (none
of them a pending or skipped acquisition, of the call's or another
thread's), and the call holds one, or an edge to `a` that is not
`stale` keeps one (an owning edge from an object the call protects). -/
def Protects (H : LeanHeap) (held hc : Nat → Nat) (L : List InFlight) (a : Nat) : Prop :=
  hc a + acquiring L a ≤ held a ∧ (1 ≤ hc a ∨ ∃ S, Support H S ∧ staleTo L a < edgesFrom H S a)

/-- A protected count with a drop pending covers the call's references
and that drop, and is at least 2: the drop is not the final one. -/
theorem GlobalCount.protects_count {H : LeanHeap} {held hc : Nat → Nat} {L : List InFlight}
    {D : List Nat} (h : GlobalCount H held L D) {a : Nat} (hp : Protects H held hc L a)
    {o : Obj} {n : Nat} (ho : H a = some o) (haD : a ∉ D) (hn : rawCount o.1.rc = some n)
    (hd : .decPending a ∈ L) : (hc a : Int) + 1 ≤ n ∧ 2 ≤ n := by
  have hpos := List.count_pos_iff.mpr hd
  obtain ⟨hcnt, hk⟩ := hp
  rcases hk with hk | ⟨S, hS, hlt⟩
  · obtain ⟨S, hS, -⟩ := id h
    have := h.count_ge hS ho haD hn
    omega
  · have := h.count_ge hS ho haD hn
    omega

/-! ## Other threads' RC steps -/

/-- One step of another thread, relative to the protected objects `Q`,
from a ledger `L`: the atomic add of `k` pending increments to a
multi-threaded count (`fetch_sub`, its 32-bit wrapped value), one chunk
of at most `LEAN_RC_INC_MAX`; the atomic add of 1 of a pending drop to a
multi-threaded count that does not reach 0 (on a protected object, by
`GlobalCount.protects_count`, none does); a step that writes no count
(an increment's or a drop's check, a skip, an acquisition, a release:
they change only the ledger and what the threads hold); or any step
that leaves the objects of `Q` alone. -/
inductive RCEnvStep (Q : Nat → Prop) (L : List InFlight) : LeanHeap → LeanHeap → Prop
  | commitInc {H : LeanHeap} {a k : Nat} {o : Obj} {L₀ : List InFlight} :
      L = L₀ ++ List.replicate k (.incPending a) → H a = some o → o.1.rc < 0 →
      Layout.rcStuckSt < o.1.rc → k ≤ Layout.rcIncMax →
      RCEnvStep Q L H (H.setRc a (wrap32 (o.1.rc - k)))
  | commitDec {H : LeanHeap} {a : Nat} {o : Obj} {L₀ : List InFlight} :
      L = .decPending a :: L₀ → H a = some o → o.1.rc < -1 → Layout.rcStuckSt < o.1.rc →
      RCEnvStep Q L H (H.setRc a (o.1.rc + 1))
  | noWrite {H : LeanHeap} : RCEnvStep Q L H H
  | away {H H' : LeanHeap} : (∀ a, Q a → H' a = H a) → RCEnvStep Q L H H'

/-- Another thread's step, from a state of the global invariant within
the headroom bound, in which the call's `hc` references protect every
object of `Q`. The ledger, holdings and deletion list are the global
state's at that step: the claim (trusted, docs/TRUST.md) is that every
step another thread's RC primitives take is an `RCEnvStep` from it. -/
def EnvRC (Q : Nat → Prop) (hc : Nat → Nat) (H H' : LeanHeap) : Prop :=
  ∃ held L D, GlobalCount H held L D ∧ Headroom H L D ∧
    (∀ a, Q a → a ∉ D ∧ Protects H held hc L a) ∧ RCEnvStep Q L H H'

/-- Under the headroom bound, the atomic add of pending increments to a
multi-threaded count does not wrap. -/
theorem Headroom.wrap32_commitInc {H : LeanHeap} {held : Nat → Nat} {D : List Nat}
    {L₀ : List InFlight} {a k : Nat} {o : Obj}
    (hG : GlobalCount H held (L₀ ++ List.replicate k (.incPending a)) D)
    (hH : Headroom H (L₀ ++ List.replicate k (.incPending a)) D) (ho : H a = some o)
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

/-- Each such step is a `Rely` step for the call: increments only lower
a multi-threaded count, and a drop's commit leaves a protected one
multi-threaded with the call's references. -/
theorem EnvRC.rely {Q : Nat → Prop} {hc : Nat → Nat} {H H' : LeanHeap} (h : EnvRC Q hc H H') :
    Rely Q hc H H' := by
  obtain ⟨held, L, D, hG, hH, hQ, hs⟩ := h
  cases hs with
  | commitInc hL ho hrc hst _ =>
    subst hL
    obtain ⟨hw, -, hneg⟩ := hH.wrap32_commitInc hG ho hrc hst
    refine Rely.setRc fun _ o' ho' => ?_
    rw [ho] at ho'; cases ho'
    unfold RelyCount; simp only [hrc, ite_true, hw]
    exact ⟨hneg, fun hle => by omega⟩
  | @commitDec a o L₀ hL ho hrc hst =>
    subst hL
    refine Rely.setRc fun ha o' ho' => ?_
    rw [ho] at ho'; cases ho'
    obtain ⟨haD, hp⟩ := hQ a ha
    have hn := rawCount_neg (by omega) hst
    have := hG.protects_count hp ho haD hn List.mem_cons_self
    unfold RelyCount; simp only [show o.1.rc < 0 by omega, ite_true]
    exact ⟨by omega, fun _ => by omega⟩
  | noWrite => exact Rely.refl Q H
  | away he =>
    intro a ha
    have e := he a ha
    refine ⟨by unfold SameShape; rw [e], fun o o' ho ho' => ?_⟩
    rw [e, ho] at ho'; cases ho'; exact ⟨rfl, RelyCount.refl _ _⟩

/-- The count-writing steps are the global invariant's: the commit of
pending increments (`GlobalCount.commitInc_headroom`) or of a pending
drop (`GlobalCount.commitDec_mt`); a step that writes no count leaves
the heap as it is; any other step leaves `Q` alone (its preservation is
the other step lemmas'). -/
theorem RCEnvStep.globalCount {Q : Nat → Prop} {held : Nat → Nat} {L : List InFlight}
    {D : List Nat} {H H' : LeanHeap} (hG : GlobalCount H held L D) (hH : Headroom H L D)
    (hs : RCEnvStep Q L H H') :
    (∃ L', GlobalCount H' held L' D) ∨ H' = H ∨ ∀ a, Q a → H' a = H a := by
  cases hs with
  | @commitInc a k o L₀ hL ho hrc hst hk =>
    subst hL
    obtain ⟨hw, -, -⟩ := hH.wrap32_commitInc hG ho hrc hst
    left; rw [hw]; exact ⟨L₀, hG.commitInc_headroom hH ho hrc hst hk⟩
  | commitDec hL ho hrc hst =>
    subst hL
    left; exact ⟨_, hG.commitDec_mt ho hrc hst⟩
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

/-- The safe-publication premise (PLAN.md, milestone 5, *Needs*), at
the heap level: the reader `rd` the call's thread sees holds the
footprint of the graph of `p` in `H` (`EncodesView`). Under a weak
memory model this needs a happens-before edge from each object's
initialisation, and from each ownership handoff, to the call: it is a
premise here, to be discharged with the C memory model (the module
docstring). -/
def SafelyPublished (H : LeanHeap) (p : Nat) (rd : ByteReader) : Prop :=
  EncodesView H (· = p) rd

/-- A call holding references to `p` reads, at the end of a run among
other threads' RC steps, the value `p` held at entry, when its own steps
keep the shapes of what `p` reaches and its thread's reader is safely
published; and `p`, multi-threaded at entry with the call's references
counted, stays multi-threaded, never exclusive (`lean_is_exclusive` is
false), with at least the call's references, whatever the other threads'
increments and drops in between. -/
theorem Interleaved.valueAt_rc {own : LeanHeap → LeanHeap → Prop} {α : Type} [LeanRepr α]
    [LeanRepr.Local α] {hc : Nat → Nat} {H H' : LeanHeap} {x : α} {p : Nat} {rd' : ByteReader}
    (hown : ∀ H₁ H₂, own H₁ H₂ → Rely (Footprint H p) hc H₁ H₂)
    (hrun : Interleaved own (EnvRC (Footprint H p) hc) H H')
    (hx : LeanRepr.boxed H x p) (hpub : SafelyPublished H' p rd') :
    ValueAt rd' p x ∧ LeanRepr.boxed H' x p ∧
      (¬ IsScalar p → ∀ o o', H p = some o → H' p = some o' → o.1.rc < 0 →
        (hc p : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧ (hc p : Int) ≤ -o'.1.rc) := by
  have hr := hrun.rely hown fun _ _ he => he.rely
  have hb := LeanRepr.boxed_rely hr hx
  refine ⟨⟨H', hpub, hb⟩, hb, fun hp o o' ho ho' hmt hle => ?_⟩
  have hq : Footprint H p p := Reachable.root ⟨rfl, hp⟩
  have hc' := ((hr p hq).2 o o' ho ho').2
  unfold RelyCount at hc'; simp only [hmt, ite_true] at hc'
  exact ⟨hc'.1, by omega, hc'.2 hle⟩

/-- The case of a call that only reads: its own steps change nothing. -/
theorem Interleaved.reads_valueAt {α : Type} [LeanRepr α] [LeanRepr.Local α] {hc : Nat → Nat}
    {H H' : LeanHeap} {x : α} {p : Nat} {rd' : ByteReader}
    (hrun : Interleaved (fun H₁ H₂ => H₂ = H₁) (EnvRC (Footprint H p) hc) H H')
    (hx : LeanRepr.boxed H x p) (hpub : SafelyPublished H' p rd') :
    ValueAt rd' p x ∧ LeanRepr.boxed H' x p ∧
      (¬ IsScalar p → ∀ o o', H p = some o → H' p = some o' → o.1.rc < 0 →
        (hc p : Int) ≤ -o.1.rc → o'.1.rc < 0 ∧ o'.1.rc ≠ 1 ∧ (hc p : Int) ≤ -o'.1.rc) :=
  hrun.valueAt_rc (fun H₁ H₂ (e : H₂ = H₁) => by subst e; exact Rely.refl _ _) hx hpub

end LeanObjectModel
