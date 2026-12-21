/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallRules
public import LeanObjectModel.RelyAccounting

/-!
# What a call reaches, and what other threads leave of its write set (milestone 5)

`RelySteps.lean` derives the access clause of a call's own primitive
(`Prim.callAccessible`, from `Prim.reach`): only `lean_inc_ref_n`'s
operand needs a premise (`OwnPrimStep`, `GRun.callPrim`). This file
relates that access to the sequential call rules' reads, and derives,
for the objects of the write set the discipline protects, the premise
`TRun.balanced` asks of the other threads' steps.

**Physical reads and owning reach.** `CallState.Reads` (`CallRules.lean`)
follows every physical edge from the call's references and the declared
globals; `CallAccessible` only owning edges (`OwnedReach`: an edge with
fewer `stale` entries than slots). An edge that is all `stale` blocks
owning reach along its path (its ownership is elsewhere), so an object
read only through one is read but not owned
(`tests/LeanObjectModelTests/RelyAccess.lean` has one, in a state of the
global invariant outside the discipline); its target may still be
reached another way, for instance as a root the call holds, so the
condition below is sufficient for the bridge, not a characterization of
where reads and owning reach differ. Physical reach is owning reach
when every physical edge from what it reaches is owning
(`Reachable.ownedReach`); `CallState.Reads.callAccessible` is the
bridge, for a call state over the run state's heap. It has two
premises. The roots' (`hroots`): every reference the call state holds,
and every declared global (`G`), is the call's or its caller's
(`0 < mine + hf`) or persistent; a global another thread holds at a
tracked count is read but not reached (the tests' `GlobalRoot`). The
edges': every physical edge from what the call reads is owning. The
global invariant does not give it (`GlobalInv` allows a `stale` edge
from any object, `stale_le` only bounding the entries by the slots),
nor does the call's legality: a call state has no ledger, and a legal
run (`LegalRun`, one `retain`) reads through an all-`stale` edge of a
state of the invariant (the tests' `legal_stale_read`). It follows from
where the runtime's `stale` edges live: when no `stale` entry's source
is `CallAccessible` (`CallState.Reads.callAccessible_of_staleSources`),
which holds of a source being deleted and not persistent, or held
exclusively by another thread (`CallAccessible.not_of_staleSource`,
`RelySteps.lean`), or single-threaded and held by other threads alone
with every edge to it `stale`, at any count
(`CallAccessible.not_of_heldSource`). The discipline's `staleSource`,
kept by every modelled step, puts every source on the deletion list
(whatever its header) or in the last case (mid `lean_ctor_release`,
`lean_array_uset`, `lean_st_ref_put`, or a reset cell, the caller's
reference to one counted outside `hf`), so under the discipline the bridge needs only
`hroots`, with a persistent root off the deletion list
(`CallState.Reads.callAccessible_of_discipline`: what the call reads is
off the list, so no source on it is read); `legal_stale_read`'s state,
whose source is the call's own object, is outside it.

**Other threads and the write set.** `TRun.balanced` asks each other
thread's step to keep the bodies and the `stale` entries at the write
set `W`. Along a run from a state of the discipline, with the other
threads' steps `OtherStep`s, that holds at every address of `W` that,
at the step, is protected (`Q`: `OtherStep.discipline` makes the step a
`Rely` step on `Q`, and a `Rely` step keeps the bodies of `Q`, all of
them still allocated after it) or allocated and beyond the other
threads' reach (not `Accessible`: `OtherStep` changes nothing else, so
such an object is unchanged), which includes every object the call holds
exclusively (`GlobalExclusive.not_accessible`), its fresh results
among them. In either case the step's ledger keeps the object's `stale`
entries (`LedgerStep.stale`: only a freed object's go).
`TRun.balanced_protected` asks the premise only at the other addresses:
outside `Q`, absent or `Accessible` at the step (an address the call
will allocate, before it does; one it has freed, after; any object
other threads reach). `TRun.balanced_protected_of_sub`: with `W` within
`Q` it asks nothing.

How far the unreached case goes: an object the call's own step
allocates is beyond the other threads' reach after it
(`OwnStep.fresh_unreached`), and stays so, and allocated, across every
other thread's step (`OtherStep.unreached`) and, unreached, across the
call's own steps (`OwnStep.unreached`): its own primitives store no
reference into an existing object, and other threads store only what
they reach. So the premise is needed for such an object only before the
call allocates it and after the call frees it, when other threads may
allocate at its address. (These are per-step facts; a client tracks
them along its run.) An object outside `Q` that other threads reach
needs the premise throughout.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Physical reads and owning reach -/

/-- Every owning edge is a physical one: owning reach is physical
reach. -/
theorem OwnedReach.reachable {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} {x : Nat}
    (h : OwnedReach H L P roots x) : Reachable H roots x := by
  induction h with
  | root h => exact .root h
  | edge _ ho hlt _ ih =>
    exact .edge ih ho (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))

/-- **Physical reach is owning reach** when every physical edge from
what it reaches is owning (fewer `stale` entries than slots). -/
theorem Reachable.ownedReach {H : LeanHeap} {L : List InFlight} {roots : Nat → Prop}
    (hedge : ∀ y o x, Reachable H roots y → H y = some o → x ∈ o.2.refs →
      L.count (.stale y x) < o.2.refs.count x)
    {x : Nat} (h : Reachable H roots x) : OwnedReach H L (fun _ => True) roots x := by
  induction h with
  | root h => exact .root h
  | edge hy ho hm ih => exact .edge ih ho (hedge _ _ _ hy ho hm) trivial

/-- **The call rules' reads are the call's owning reach**, for a call
state `cs` over the run state's heap whose roots (a reference it holds,
or a declared global, `G`) the call or its caller holds, or are
persistent, when every physical edge from what the call reads is owning
(`hedge`; `CallState.Reads.callAccessible_of_noStale` for no `stale`
entry from what it reads, `CallState.Reads.callAccessible_of_staleSources`
for no `stale` source the call reaches,
`CallState.Reads.callAccessible_of_discipline` under the discipline).
Both premises are needed: without `hroots` a global another thread
holds is read and not reached; the edge condition is not implied by
`GlobalInv` or a legal run, both admitting a `stale` edge from an
object the call reads (`tests/LeanObjectModelTests/RelyAccess.lean`). -/
theorem CallState.Reads.callAccessible {G : Nat → Prop} {cs : CallState} {hf : Nat → Nat}
    {s : RunState} (hH : cs.view.heap = s.g.V.heap)
    (hroots : ∀ q, 0 < cs.held q ∨ G q →
      0 < s.mine q + hf q ∨ ∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0)
    (hedge : ∀ y o x, cs.Reads G y → s.g.V.heap y = some o → x ∈ o.2.refs →
      s.g.L.count (.stale y x) < o.2.refs.count x)
    {x : Nat} (h : cs.Reads G x) : CallAccessible hf s x := by
  unfold CallState.Reads at h hedge
  rw [hH] at h hedge
  exact (Reachable.ownedReach hedge h).trans_roots fun r hr => .root (hroots r hr)

/-- The bridge with no `stale` entry from any object the call reads. -/
theorem CallState.Reads.callAccessible_of_noStale {G : Nat → Prop} {cs : CallState}
    {hf : Nat → Nat} {s : RunState} (hH : cs.view.heap = s.g.V.heap)
    (hroots : ∀ q, 0 < cs.held q ∨ G q →
      0 < s.mine q + hf q ∨ ∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0)
    (hns : ∀ y, cs.Reads G y → ∀ x, s.g.L.count (.stale y x) = 0)
    {x : Nat} (h : cs.Reads G x) : CallAccessible hf s x :=
  h.callAccessible hH hroots fun y _ x hy _ hm => by
    rw [hns y hy x]; exact List.count_pos_iff.mpr hm

/-- **The bridge from the sources of `stale` edges.** When no object the
call reaches is the source of a `stale` entry (as when every source is
one `CallAccessible.not_of_staleSource` excludes: being deleted and
not persistent, or another thread's exclusive object), every physical edge the call reads
is owning, and the call rules' reads are `CallAccessible`, given the
roots' premise `hroots` (each reference the call state holds, and each
declared global, is the call's or its caller's, or persistent). The
call rules alone do not give this: a call state has no ledger, and a
legal run reads through an all-`stale` edge of a state that has one
(`tests/LeanObjectModelTests/RelyAccess.lean`); the discipline does
(`CallState.Reads.callAccessible_of_discipline`). -/
theorem CallState.Reads.callAccessible_of_staleSources {G : Nat → Prop} {cs : CallState}
    {hf : Nat → Nat} {s : RunState} (hH : cs.view.heap = s.g.V.heap)
    (hroots : ∀ q, 0 < cs.held q ∨ G q →
      0 < s.mine q + hf q ∨ ∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0)
    (hsrc : ∀ y x, 0 < s.g.L.count (.stale y x) → ¬ CallAccessible hf s y)
    {x : Nat} (h : cs.Reads G x) : CallAccessible hf s x := by
  unfold CallState.Reads at h
  rw [hH] at h
  induction h with
  | root hr => exact .root (hroots _ hr)
  | @edge y z o _ hy hm ih =>
    refine .edge ih hy ?_ trivial
    rcases Nat.eq_zero_or_pos (s.g.L.count (.stale y z)) with h0 | h0
    · rw [h0]; exact List.count_pos_iff.mpr hm
    · exact absurd ih (hsrc y z h0)

/-- **The call rules' reads are the call's owning reach, under the
discipline**: for a call state over the run state's heap whose roots
the call or its caller holds, or are persistent and not being deleted
(`hroots`: a declared global is never on the deletion list), every
object it reads is `CallAccessible` and off the deletion list. By
induction on the reads: a read object is not being deleted (a root the
call or its caller holds has a reference, which nothing being deleted
has; a child read through an edge from an object off the list would,
if being deleted, make that edge `stale`, its source then off the list
and, by the discipline's `staleSource`, a single-threaded object held
by other threads alone with every edge to it `stale`, which the call
does not reach, `CallAccessible.not_of_heldSource`), so no `stale` source is read and
every edge read is owning. The deletion list's headers are not read
(a worklist node's count may be zeroed), so a persistent root needs
`∉ D`. `tests/LeanObjectModelTests/RelyAccess.lean`'s `legal_stale_read`
is a state of the global invariant outside the discipline, the call
reading through an all-`stale` edge of its own object. -/
theorem CallState.Reads.callAccessible_of_discipline {Q G : Nat → Prop} {cs : CallState}
    {hf : Nat → Nat} {s : RunState} (hd : Discipline Q hf s) (hH : cs.view.heap = s.g.V.heap)
    (hroots : ∀ q, 0 < cs.held q ∨ G q →
      0 < s.mine q + hf q ∨ (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D)
    {x : Nat} (h : cs.Reads G x) : CallAccessible hf s x ∧ x ∉ s.g.D := by
  unfold CallState.Reads at h
  rw [hH] at h
  induction h with
  | @root r hr =>
    rcases hroots r hr with hr | ⟨hp, hrD⟩
    · refine ⟨.root (.inl hr), fun hrD => ?_⟩
      have := (hd.inv.1.unref (.inl hrD)).1; have := hd.held_ge r; omega
    · exact ⟨.root (.inr hp), hrD⟩
  | @edge y z o _ hy hm ih =>
    obtain ⟨hca, hyD⟩ := ih
    have h0 : s.g.L.count (.stale y z) = 0 := by
      rcases Nat.eq_zero_or_pos (s.g.L.count (.stale y z)) with h0 | h0
      · exact h0
      rcases hd.staleSource y z h0 with hyD' | hex
      · exact absurd hyD' hyD
      · exact absurd hca (CallAccessible.not_of_heldSource hex)
    have hpos := List.count_pos_iff.mpr hm
    refine ⟨.edge hca hy (by rw [h0]; exact hpos) trivial, fun hzD => ?_⟩
    have := (hd.inv.1.unref (.inl hzD)).2.2 y o hy
    omega

/-- Conversely, what the call reaches it reads, for a call state over
the run state's heap whose roots include the call's and its caller's
references and the persistent objects. -/
theorem CallAccessible.reads {G : Nat → Prop} {cs : CallState} {hf : Nat → Nat} {s : RunState}
    (hH : cs.view.heap = s.g.V.heap)
    (hroots : ∀ q, (0 < s.mine q + hf q ∨ ∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) →
      0 < cs.held q ∨ G q)
    {x : Nat} (h : CallAccessible hf s x) : cs.Reads G x := by
  unfold CallState.Reads; rw [hH]
  exact (h.trans_roots (roots' := fun q => 0 < cs.held q ∨ G q) fun r hr =>
    .root (hroots r hr)).reachable

/-! ## Other threads and the write set -/

/-- An object the call holds exclusively (`GlobalExclusive` for its
references) is beyond the other threads' reach. -/
theorem GlobalExclusive.not_accessible {hf : Nat → Nat} {s : RunState} {b : Nat}
    (h : GlobalExclusive s.g.V.heap s.g.held s.mine s.g.L b) : ¬ Accessible hf s b := by
  obtain ⟨⟨ob, hob, hrc⟩, hm, hh, -, -, hU⟩ := h
  intro hb
  cases hb with
  | root hr =>
    rcases hr with hr | ⟨o, ho, h0⟩
    · omega
    · rw [hob] at ho; cases ho; omega
  | edge _ hy hlt _ => rw [hU _ _ hy] at hlt; exact Nat.lt_irrefl _ hlt

/-- A `Rely` step keeps the body of each protected object. -/
theorem Rely.body {Q : Nat → Prop} {held : Nat → Nat} {H H' : LeanHeap} {b : Nat}
    (h : Rely Q held H H') (hb : Q b) : (H b).map Prod.snd = (H' b).map Prod.snd := by
  have hs := (h b hb).1
  unfold SameShape at hs
  cases e : H b <;> cases e' : H' b <;> rw [e, e'] at hs <;> simp_all

section OtherSteps

variable {Q : Nat → Prop} {hf : Nat → Nat}

/-- Another thread's step keeps the `stale` entries of an object still
allocated after it. -/
theorem OtherStep.stale {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Q hf c p s s')
    {b : Nat} (hb : (s'.g.V.heap b).isSome) (a : Nat) :
    s'.g.L.count (.stale b a) = s.g.L.count (.stale b a) :=
  let ⟨_, _, hL, _⟩ := h.1.ledger
  hL.stale hb a

/-- **Another thread's step keeps a protected object**, from a state of
the discipline: its body, and its `stale` entries. -/
theorem OtherStep.keeps_protected {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Q hf c p s s') (hd : Discipline Q hf s) {b : Nat} (hb : Q b) :
    (s.g.V.heap b).map Prod.snd = (s'.g.V.heap b).map Prod.snd ∧
      ∀ a, s'.g.L.count (.stale b a) = s.g.L.count (.stale b a) := by
  obtain ⟨hr, hd', -⟩ := h.discipline hd
  exact ⟨hr.body hb, h.stale (hd'.present b hb)⟩

/-- **Another thread's step keeps an object beyond its reach**: an
allocated object that is not `Accessible` (one the call holds
exclusively, `GlobalExclusive.not_accessible`) is unchanged, and keeps
its `stale` entries. -/
theorem OtherStep.keeps_unreached {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Q hf c p s s') {b : Nat} (hb : (s.g.V.heap b).isSome)
    (hna : ¬ Accessible hf s b) :
    s'.g.V.heap b = s.g.V.heap b ∧ ∀ a, s'.g.L.count (.stale b a) = s.g.L.count (.stale b a) := by
  have he : s'.g.V.heap b = s.g.V.heap b := Classical.byContradiction fun hne => by
    rcases h.2.2.2.2.1 b (.inl hne) with h0 | ha
    · rw [h0] at hb; cases hb
    · exact hna ha
  exact ⟨he, h.stale (by rw [he]; exact hb)⟩

/-- What the other threads reach after another thread's step was absent
before it, or reached before it: the step acquires and stores only what
they reach, and keeps the `stale` entries of what stays allocated. -/
theorem OtherStep.accessible_back {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Q hf c p s s') {z : Nat} (hz : Accessible hf s' z) :
    s.g.V.heap z = none ∨ Accessible hf s z := by
  obtain ⟨he, -, -, hm, hch, hstore, -⟩ := h
  obtain ⟨R, -, hL, -⟩ := he.ledger
  have hheld := he.held
  induction hz with
  | @root r hr =>
    rcases hr with hr | ⟨o', ho', h0⟩
    · rw [hm, hheld] at hr
      by_cases h' : s.mine r + hf r < s.g.held r
      · exact .inr (.root (.inl h'))
      · exact hch r (.inr (by omega))
    · by_cases e : s'.g.V.heap r = s.g.V.heap r
      · rw [e] at ho'; exact .inr (.root (.inr ⟨o', ho', h0⟩))
      · exact hch r (.inl e)
  | @edge y z o' _ ho' hlt _ ih =>
    by_cases hg : ((s.g.V.heap y).map fun o => o.2.refs.count z).getD 0 < o'.2.refs.count z
    · exact hstore y o' z ho' hg
    cases ho : s.g.V.heap y with
    | none =>
      rw [ho] at hg; simp only [Option.map_none, Option.getD_none, Nat.not_lt] at hg; omega
    | some o =>
      rw [ho] at hg ih
      simp only [Option.map_some, Option.getD_some, Nat.not_lt] at hg
      rcases ih with h0 | ih
      · cases h0
      refine .inr (.edge ih ho ?_ trivial)
      rw [← hL.stale (by rw [ho']; rfl)]; exact Nat.lt_of_lt_of_le hlt hg

/-- An allocated object beyond the other threads' reach stays so across
another thread's step. -/
theorem OtherStep.unreached {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Q hf c p s s')
    {b : Nat} (hb : (s.g.V.heap b).isSome) (hna : ¬ Accessible hf s b) :
    (s'.g.V.heap b).isSome ∧ ¬ Accessible hf s' b := by
  refine ⟨by rw [(h.keeps_unreached hb hna).1]; exact hb, fun ha => ?_⟩
  rcases h.accessible_back ha with h0 | ha
  · rw [h0] at hb; cases hb
  · exact hna ha

/-- What the other threads reach after one of the call's own steps they
reached before it, allocated: the call's primitive moves references
between the call and the heap only, makes nothing persistent, keeps the
bodies of what survives and the `stale` entries of what stays
allocated, and nothing has an owning edge to an address that had no
object (`GlobalCount`'s `Unreferenced`). -/
theorem OwnStep.accessible_back {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Q hf c p s s') (hinv : s.g.Inv) {z : Nat} (hz : Accessible hf s' z) :
    (s.g.V.heap z).isSome ∧ Accessible hf s z := by
  obtain ⟨hp, -, hcm, hm, -⟩ := h
  obtain ⟨fresh, hmv⟩ := hp.1.rcMove
  have hL := hp.1.ledger (R := fun _ => False)
  have hnp := hp.1.noNewPersistent
  have hheld := hp.2.1
  have hG := hinv.1
  induction hz with
  | @root r hr =>
    rcases hr with hr | ⟨o', ho', h0⟩
    · rw [hm, hheld] at hr
      simp only at hr
      have hlt : s.mine r + hf r < s.g.held r := by have := hcm r; omega
      refine ⟨?_, .root (.inl hlt)⟩
      cases e : s.g.V.heap r with
      | none => have := (hG.unref (.inr e)).1; omega
      | some _ => rfl
    · obtain ⟨o, ho, h0'⟩ := hnp r o' ho' h0
      exact ⟨by rw [ho]; rfl, .root (.inr ⟨o, ho, h0'⟩)⟩
  | @edge y z o' _ ho' hlt _ ih =>
    obtain ⟨hy, ihy⟩ := ih
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hy
    have hb : o'.2 = o.2 := by rw [(hmv.2.2 y o o' ho ho').1]
    have hst := hL.stale (show (s'.g.V.heap y).isSome by rw [ho']; rfl) z
    have hlt' : s.g.L.count (.stale y z) < o.2.refs.count z := by
      rw [← hst, ← hb]; exact hlt
    refine ⟨?_, .edge ihy ho hlt' trivial⟩
    cases ez : s.g.V.heap z with
    | none => have := (hG.unref (.inr ez)).2.2 y o ho; omega
    | some _ => rfl

/-- What the other threads do not reach stays out of their reach across
the call's own step. -/
theorem OwnStep.unreached {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Q hf c p s s')
    (hinv : s.g.Inv) {b : Nat} (hna : ¬ Accessible hf s b) : ¬ Accessible hf s' b :=
  fun ha => hna (h.accessible_back hinv ha).2

/-- **A fresh result is beyond the other threads' reach**: an object the
call's own step allocates (absent before it) is not `Accessible` after
it. With `OtherStep.unreached` and `OwnStep.unreached` it stays so, and
allocated across the other threads' steps, until the call frees it. -/
theorem OwnStep.fresh_unreached {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Q hf c p s s')
    (hinv : s.g.Inv) {b : Nat} (hb : s.g.V.heap b = none) : ¬ Accessible hf s' b := fun ha => by
  have := (h.accessible_back hinv ha).1
  rw [hb] at this; cases this

end OtherSteps

section Runs

variable {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
  {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}

/-- A traced run whose own steps are `OwnPrimStep`s is one of `OwnStep`s,
on the same trace. -/
theorem TRun.ofPrim {Q : Nat → Prop} {hf : Nat → Nat} (h : TRun (OwnPrimStep A Q hf) env tr c p s s') :
    TRun (OwnStep A Q hf) env tr c p s s' :=
  h.mono (fun _ _ _ _ h => h.ownStep) fun _ _ _ _ h => h

/-- An invariant of every step of a traced run holds before each of
them, recorded on the steps. -/
theorem TRun.withInv {I : RunState → Prop} (hown : ∀ c p s₁ s₂, own c p s₁ s₂ → I s₁ → I s₂)
    (henv : ∀ c p s₁ s₂, env c p s₁ s₂ → I s₁ → I s₂) (h : TRun own env tr c p s s') (hI : I s) :
    TRun (fun c p s₁ s₂ => own c p s₁ s₂ ∧ I s₁) (fun c p s₁ s₂ => env c p s₁ s₂ ∧ I s₁)
      tr c p s s' := by
  induction h with
  | done s => exact .done s
  | own hs _ ih => exact .own ⟨hs, hI⟩ (ih (hown _ _ _ _ hs hI))
  | env hs _ ih => exact .env ⟨hs, hI⟩ (ih (henv _ _ _ _ hs hI))

end Runs

/-- **End to end, with the protected part of the write set derived.**
`TRun.balanced` for a run from a state of the discipline whose other
threads' steps are `OtherStep`s: the premise on them is asked only at
the addresses of `W` that, at the step, are outside `Q` and absent or
reached by the other threads (`Accessible`). At an address of `Q` the
step keeps the body and the `stale` entries (`OtherStep.keeps_protected`),
and at an allocated one beyond the other threads' reach (one the call
holds exclusively, a fresh result say) it changes nothing
(`OtherStep.keeps_unreached`). -/
theorem TRun.balanced_protected {Q : Nat → Prop} {hf : Nat → Nat} {W : List Nat} (hW : W.Nodup)
    {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState} (hd : Discipline Q hf s)
    (h : TRun (fun c p s₁ s₂ => OwnStep A Q hf c p s₁ s₂ ∧
        ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ W)
      (fun c p s₁ s₂ => OtherStep A Q hf c p s₁ s₂ ∧ ∀ b ∈ W, ¬ Q b →
        (s₁.g.V.heap b = none ∨ Accessible hf s₁ b) →
        (s₁.g.V.heap b).map Prod.snd = (s₂.g.V.heap b).map Prod.snd ∧
          ∀ a, s₂.g.L.count (.stale b a) = s₁.g.L.count (.stale b a)) tr c p s s') :
    ∃ d, ARun (OwnStep A Q hf) (OtherStep A Q hf) tr c p d s s' ∧
      CallOwnedBalanced s.g.V.heap s.g.L s'.g.V.heap s'.g.L W c p d := by
  have h' := h.withInv (I := Discipline Q hf) (fun _ _ _ _ hs hd => (hs.1.discipline hd).2.1)
    (fun _ _ _ _ hs hd => (hs.1.discipline hd).2.1) hd
  refine TRun.balanced hW (h'.mono (fun _ _ _ _ hs => hs.1) fun _ _ s₁ s₂ ⟨⟨he, hk⟩, hd₁⟩ =>
    ⟨he, fun b hb => ?_⟩)
  by_cases hq : Q b
  · exact he.keeps_protected hd₁ hq
  by_cases hr : s₁.g.V.heap b = none ∨ Accessible hf s₁ b
  · exact hk b hb hq hr
  · have hs : (s₁.g.V.heap b).isSome := by
      cases e : s₁.g.V.heap b
      · exact absurd (.inl e) hr
      · rfl
    obtain ⟨e, hst⟩ := he.keeps_unreached hs fun ha => hr (.inr ha)
    exact ⟨by rw [e], hst⟩

/-- **End to end on a protected write set**: for `W` within `Q`, from a
state of the discipline, with the other threads' steps `OtherStep`s and
nothing more asked of them, the accumulated change is `CallOwnedBalanced`
on `W`. -/
theorem TRun.balanced_protected_of_sub {Q : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    (hW : W.Nodup) (hWQ : ∀ b ∈ W, Q b) {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hd : Discipline Q hf s)
    (h : TRun (fun c p s₁ s₂ => OwnStep A Q hf c p s₁ s₂ ∧
        ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ W)
      (OtherStep A Q hf) tr c p s s') :
    ∃ d, ARun (OwnStep A Q hf) (OtherStep A Q hf) tr c p d s s' ∧
      CallOwnedBalanced s.g.V.heap s.g.L s'.g.V.heap s'.g.L W c p d :=
  TRun.balanced_protected hW hd
    (h.mono (fun _ _ _ _ hs => hs) fun _ _ _ _ hs => ⟨hs, fun b hb hq _ => absurd (hWQ b hb) hq⟩)

end LeanObjectModel
