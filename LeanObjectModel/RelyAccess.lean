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
(`0 < mine + hf`) or persistent and off the deletion list; a global another thread holds at a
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
`RelySteps.lean`), or not `Visible` (not reached through owning edges
from the call's or the caller's references, nor from a shared object
off the deletion list), at any count: what the call reaches is visible
(`CallAccessible.visible`). The discipline's `staleSource`, kept by
every modelled step, puts every source on the deletion list (whatever
its header) or in the last case (mid `lean_ctor_release`,
`lean_array_uset`, `lean_st_ref_put`, or a reset cell, the caller's
reference to one counted outside `hf`), so under the discipline the
bridge needs only `hroots`, a persistent root off the deletion list as
`CallAccessible`'s are (`CallState.Reads.callAccessible_of_discipline`:
what the call reads is visible, so off the list and no source);
`legal_stale_read`'s state, whose source is the call's own object, is
outside it.

**Other threads and the write set.** `TRun.balanced` asks each other
thread's step to keep the bodies and the `stale` entries at the write
set `W`. Along a run from a state of the discipline, with the other
threads' steps `OtherStep`s, that holds at every address of `W` that,
at the step, is protected (`Q`: `OtherStep.discipline` makes the step a
`Rely` step on `Q`, and a `Rely` step keeps the bodies of `Q`, all of
them still allocated after it) or allocated and beyond the other
threads' reach (neither `Accessible` nor `DelAccess`, reachable from an
object being deleted: `OtherStep` changes nothing else, so such an
object is unchanged), which includes every object the call holds
exclusively (`GlobalExclusive.not_accessible`), its fresh results
among them. In either case the step's ledger keeps the object's `stale`
entries (`LedgerStep.stale`: only a freed object's go).
`TRun.balanced_protected` asks the premise only at the other addresses:
outside `Q`, absent, `Accessible` or `DelAccess` at the step (an
address the call will allocate, before it does; one it has freed,
after; any object other threads reach or are deleting). `TRun.balanced_protected_of_sub`: with `W` within
`Q` it asks nothing.

How far the unreached case goes: an object the call's own step
allocates is beyond the other threads' reach after it
(`OwnStepM.fresh_unreached`), and stays so, and allocated, across every
other thread's step (`OtherStep.unreached`) and, unreached, across the
call's own steps while it is unshared (`OwnStepM.unreached`): its own
primitives store no reference into an existing object but a shared
thunk's value (`OwnStepM.thunk`, which publishes only shared objects),
and other threads store only what they reach. So the premise is needed for such an object only before the
call allocates it and after the call frees it, when other threads may
allocate at its address. (These are per-step facts; a client tracks
them along its run.) An object outside `Q` that other threads reach
needs the premise throughout.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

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
persistent and off the deletion list, when every physical edge from what the call reads is owning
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
      0 < s.mine q + hf q ∨ (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D)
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
      0 < s.mine q + hf q ∨ (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D)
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
      0 < s.mine q + hf q ∨ (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D)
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
induction on the reads: a read object is `CallAccessible`, so visible
(`CallAccessible.visible`) and off the deletion list (`Visible.live`),
so, by the discipline's `staleSource`, no `stale` source
(`Discipline.noStale`), and the edge read from it is owning. The
deletion list's headers are not read (a worklist node's count may be
zeroed), so a persistent root needs `∉ D`. `tests/LeanObjectModelTests/RelyAccess.lean`'s `legal_stale_read`
is a state of the global invariant outside the discipline, the call
reading through an all-`stale` edge of its own object. -/
theorem CallState.Reads.callAccessible_of_discipline {Q G : Nat → Prop} {cs : CallState}
    {hf : Nat → Nat} {s : RunState} (hd : Discipline Q hf s) (hH : cs.view.heap = s.g.V.heap)
    (hroots : ∀ q, 0 < cs.held q ∨ G q →
      0 < s.mine q + hf q ∨ (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D)
    {x : Nat} (h : cs.Reads G x) : CallAccessible hf s x ∧ x ∉ s.g.D := by
  unfold CallState.Reads at h
  rw [hH] at h
  have hca : CallAccessible hf s x := by
    induction h with
    | root hr => exact .root (hroots _ hr)
    | @edge y z o _ hy hm ih =>
      have hpos := List.count_pos_iff.mpr hm
      exact .edge ih hy (by rw [hd.noStale ih.visible z]; exact hpos) trivial
  exact ⟨hca, (Visible.live hd.inv.1 hd.held_ge hca.visible).2⟩

/-- Conversely, what the call reaches it reads, for a call state over
the run state's heap whose roots include the call's and its caller's
references and the persistent objects off the deletion list. -/
theorem CallAccessible.reads {G : Nat → Prop} {cs : CallState} {hf : Nat → Nat} {s : RunState}
    (hH : cs.view.heap = s.g.V.heap)
    (hroots : ∀ q, (0 < s.mine q + hf q ∨ (∃ o, s.g.V.heap q = some o ∧ o.1.rc = 0) ∧ q ∉ s.g.D) →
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
    rcases hr with hr | ⟨⟨o, ho, h0⟩, -⟩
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

/-- Another thread's step keeps the `stale` entries of an object off the
deletion list still allocated after it, unless the object is one the
other threads reach and the call does not see (`OtherStep`'s rule on
`stale` entries: a slot operation's source, `SlotAct`). -/
theorem OtherStep.stale {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    {b : Nat} (hb : (s'.g.V.heap b).isSome) (hbD : b ∉ s.g.D)
    (hk : ¬ (Accessible hf s b ∧ ¬ Visible hf s b)) (a : Nat) :
    s'.g.L.count (.stale b a) = s.g.L.count (.stale b a) :=
  Classical.byContradiction fun e =>
    hk ((h.staleRule b a hbD hb e).imp_left OtherAccessible.accessible)

/-- An object of `Q`, in a state of the discipline, is visible or
beyond the other threads' reach: a single-threaded one is not
`Accessible` (`owned`), and a shared one is a root of what the call
sees, off the deletion list and, being in `Q`, unmarked
(`Discipline.markedHidden`). -/
theorem Discipline.protected_seen {s : RunState} (hd : Discipline Q hf s) {b : Nat} (hb : Q b) :
    ¬ (Accessible hf s b ∧ ¬ Visible hf s b) := by
  rintro ⟨ha, hnv⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present b hb)
  cases hu : isUnshared o.1.rc
  · -- what the call's own marking reserves the call sees (a lent object it marks)
    by_cases hc : s.g.CallReserved b
    · obtain ⟨r, hr, hrb, hx⟩ := hc
      exact hnv (hd.callReserved_visible hr hrb hx)
    exact hnv (.root (.inr ⟨⟨o, ho, hu, .inr fun hm => (hd.markedHidden b hm).2.1 hc hb⟩,
      hd.notDeleting b hb⟩))
  · exact (hd.owned b o hb ho hu).1 ha

/-- **Another thread's step keeps a protected object**, from a state of
the discipline: its body, and its `stale` entries. -/
theorem OtherStep.keeps_protected {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {b : Nat} (hb : Q b) :
    (s.g.V.heap b).map Prod.snd = (s'.g.V.heap b).map Prod.snd ∧
      ∀ a, s'.g.L.count (.stale b a) = s.g.L.count (.stale b a) := by
  obtain ⟨hr, hd', -⟩ := h.discipline hd
  exact ⟨hr.body hb, h.stale (hd'.present b hb) (hd.notDeleting b hb) (hd.protected_seen hb)⟩

/-- **Another thread's step keeps an object beyond its reach**: an
allocated object that the other threads neither reach (`Accessible`)
nor are deleting from (`DelAccess`; one the call holds exclusively,
`GlobalExclusive.not_accessible`, `GlobalExclusive.not_delAccess`) is
unchanged, and keeps its `stale` entries, when no marking reserves it
(a marking's own step writes the count of what it reserves,
`OtherStep.keeps_reserved`). -/
theorem OtherStep.keeps_unreached {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (_hsh : s.g.DelShape)
    (hpa : PendStep A c p s.g s'.g → ∀ x, s.g.PendReach x → Accessible hf s x) {b : Nat}
    (hb : (s.g.V.heap b).isSome)
    (hna : ¬ Accessible hf s b) (hnd : ¬ DelAccess s b) (hnr : ¬ s.g.Reserved b) :
    s'.g.V.heap b = s.g.V.heap b ∧ ∀ a, s'.g.L.count (.stale b a) = s.g.L.count (.stale b a) := by
  have he : s'.g.V.heap b = s.g.V.heap b := Classical.byContradiction fun hne => by
    rcases h.access_heap b hne with h0 | ha | ⟨-, ha⟩ | ⟨-, hr⟩ | ⟨hc, hp⟩ | ⟨hps, op, hop, -, hx⟩
    · rw [h0] at hb; cases hb
    · exact hna ha.accessible
    · exact hnd ha
    · exact hnr hr
    · -- what a cleanup's parked references reach the threads reach
      exact hna (hp.trans_roots fun r hr => .root (.inl (by
        have := h.notCall r; have := hc.markHeld r; omega)))
    · -- what an operation reaches the threads reach (`hpa`)
      exact hna (hpa hps b (GState.OpReach.pendReach hop hx))
  exact ⟨he, h.stale (by rw [he]; exact hb) (fun hbD => hnd (.root hbD)) fun h => hna h.1⟩

/-- **Another thread's step keeps the body and the `stale` entries of
what a marking reserves**: only the marking's own steps change it
(`OtherStep.reserved`), and those write its count alone. -/
theorem OtherStep.keeps_reserved {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') {b : Nat} (hb : s.g.Reserved b) (hbl : (s.g.V.heap b).isSome) :
    (s.g.V.heap b).map Prod.snd = (s'.g.V.heap b).map Prod.snd ∧
      ∀ a, s'.g.L.count (.stale b a) = s.g.L.count (.stale b a) := by
  by_cases hne : s'.g.V.heap b ≠ s.g.V.heap b ∨
      (∃ z, s'.g.L.count (.stale b z) ≠ s.g.L.count (.stale b z)) ∨ (b ∈ s'.g.D ∧ b ∉ s.g.D)
  rotate_left
  · have he : s'.g.V.heap b = s.g.V.heap b := Classical.byContradiction fun e => hne (.inl e)
    exact ⟨by rw [he], fun a => Classical.byContradiction fun e => hne (.inr (.inl ⟨a, e⟩))⟩
  rcases h.reserved b hb (hne.imp_left .inl) with hw | hc
  rotate_left
  · exact hc.1.keeps hbl
  · obtain ⟨N, -, -, hMW, S, -, hL⟩ := hw.writes
    refine ⟨?_, fun a => ?_⟩
    · rw [hMW.1]
      simp only [LeanHeap.markRc]
      split
      · cases s.g.V.heap b <;> rfl
      · rfl
    · have h0 : (markResetLedger s.g.V.heap S s.g.held s.g.L N).count (.stale b a) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => by
          obtain ⟨_, _, _, _, e⟩ := markResetLedger_mem hm; cases e
      rw [hL, List.count_append, h0, Nat.add_zero]

/-- An allocated object beyond the other threads' reach and deletions,
and reserved by no marking, stays so across another thread's step. -/
theorem OtherStep.unreached {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hsh : s.g.DelShape) (hpa : PendStep A c p s.g s'.g → ∀ x, s.g.PendReach x → Accessible hf s x)
    {b : Nat} (hb : (s.g.V.heap b).isSome) (hna : ¬ Accessible hf s b)
    (hnd : ¬ DelAccess s b) (hnr : ¬ s.g.Reserved b) :
    (s'.g.V.heap b).isSome ∧ ¬ Accessible hf s' b ∧ ¬ DelAccess s' b := by
  have hnot : ∀ {P : Prop}, (s.g.V.heap b = none ∨ Accessible hf s b ∨ DelAccess s b) → P :=
    fun h' => by
      rcases h' with h0 | ha | ha
      · rw [h0] at hb; cases hb
      · exact absurd ha hna
      · exact absurd ha hnd
  exact ⟨by rw [(h.keeps_unreached hsh hpa hb hna hnd hnr).1]; exact hb,
    fun ha => hnot (h.accessible_back hsh hpa ha), fun ha => hnot (h.delAccess_back hsh hpa ha)⟩

/-- What the other threads neither reach nor are deleting from stays so
across the call's own step, unless the step publishes it
(`OwnStepPublishes`: a shared thunk's or ref's value may publish a shared object
they do not reach, whoever holds it). -/
theorem OwnStepM.unreached {Qm : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s')
    (hinv : s.g.Inv) {b : Nat} (hna : ¬ Accessible hf s b) (hnd : ¬ DelAccess s b)
    (hpub : ¬ OwnStepPublishes Q hf c s s' b) :
    ¬ Accessible hf s' b ∧ ¬ DelAccess s' b :=
  ⟨fun ha => (h.accessible_back hinv ha).2.elim hna hpub,
    fun ha => (h.delAccess_back hinv ha).2.elim hnd hpub⟩

/-- **A fresh result is beyond the other threads' reach**: an object the
call's own step allocates (absent before it) is neither `Accessible`
nor `DelAccess` after it. With `OtherStep.unreached` and
`OwnStepM.unreached` it stays so, and allocated across the other
threads' steps, until the call frees it. -/
theorem OwnStepM.fresh_unreached {Qm : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} (h : OwnStepM A Ψ Q Qm hf c p s s')
    (hinv : s.g.Inv) {b : Nat} (hb : s.g.V.heap b = none) :
    ¬ Accessible hf s' b ∧ ¬ DelAccess s' b := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have := (h.accessible_back hinv ha).1
    rw [hb] at this; cases this
  · have := (h.delAccess_back hinv ha).1
    rw [hb] at this; cases this

end OtherSteps

section Runs

variable {own env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop}
  {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}

/-- A traced run whose own steps are `OwnPrimStep`s is one of `OwnStep`s,
on the same trace. -/
theorem TRun.ofPrim {Q : Nat → Prop} {hf : Nat → Nat} (h : TRun (OwnPrimStep A Q hf) env tr c p s s') :
    TRun (OwnStep A Ψ Q hf) env tr c p s s' :=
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

/-- **The accounting of a run from a state of the discipline**: every
own step of a run of `OwnStep`s and `OtherStep`s from a state of the
discipline is from a state of the global invariant (`OwnStep.discipline`,
`OtherStep.discipline`), so `TRun.accounting` applies with no premise on
the steps. -/
theorem TRun.accounting_discipline {Q : Nat → Prop} {hf : Nat → Nat} {tr : List RunStep}
    {c p : Nat → Nat} {s s' : RunState} (hd : Discipline Q hf s)
    (h : TRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) tr c p s s') :
    ∃ d, ARun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) tr c p d s s' := by
  have h' := h.withInv (I := Discipline Q hf) (fun _ _ _ _ hs hd => (hs.discipline hd).2.1)
    (fun _ _ _ _ hs hd => (hs.discipline hd).2.1) hd
  obtain ⟨d, hd'⟩ := (h'.mono (fun _ _ _ _ hs => ⟨hs.1, hs.2.inv⟩) fun _ _ _ _ hs => hs).accounting
  exact ⟨d, hd'.mono (fun _ _ _ _ h => h) fun _ _ _ _ h => h.1⟩

/-- `TRun.accounting_discipline` for a run, at one of its traces. -/
theorem GRun.accounting_discipline {Q : Nat → Prop} {hf : Nat → Nat} {c p : Nat → Nat}
    {s s' : RunState} (hd : Discipline Q hf s)
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') :
    ∃ tr d, ARun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) tr c p d s s' :=
  let ⟨tr, ht⟩ := GRun.iff_trace.mp h
  let ⟨d, hd'⟩ := ht.accounting_discipline hd
  ⟨tr, d, hd'⟩

/-- **End to end, with the protected part of the write set derived.**
`TRun.balanced` for a run from a state of the discipline whose other
threads' steps are `OtherStep`s: the premise on them is asked only at
the addresses of `W` that, at the step, are outside `Q` and absent,
reached by the other threads (`Accessible`) or reached from an object
they are deleting (`DelAccess`). At an address of `Q` the step keeps
the body and the `stale` entries (`OtherStep.keeps_protected`), and at
an allocated one beyond the other threads' reach and deletions (one the
call holds exclusively, a fresh result say) and reserved by no marking
it changes nothing (`OtherStep.keeps_unreached`); at one a split
marking reserves it keeps the body and the `stale` entries, the
marking's own steps writing its count alone
(`OtherStep.keeps_reserved`). -/
theorem TRun.balanced_protected {Q : Nat → Prop} {hf : Nat → Nat} {W : List Nat} (hW : W.Nodup)
    {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState} (hd : Discipline Q hf s)
    (h : TRun (fun c p s₁ s₂ => OwnStep A Ψ Q hf c p s₁ s₂ ∧
        ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ W)
      (fun c p s₁ s₂ => OtherStep A Ψ Q hf c p s₁ s₂ ∧ ∀ b ∈ W, ¬ Q b →
        (s₁.g.V.heap b = none ∨ Accessible hf s₁ b ∨ DelAccess s₁ b) →
        (s₁.g.V.heap b).map Prod.snd = (s₂.g.V.heap b).map Prod.snd ∧
          ∀ a, s₂.g.L.count (.stale b a) = s₁.g.L.count (.stale b a)) tr c p s s') :
    ∃ d, ARun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) tr c p d s s' ∧
      CallOwnedBalanced s.g.V.heap s.g.L s'.g.V.heap s'.g.L W c p d := by
  have h' := h.withInv (I := Discipline Q hf) (fun _ _ _ _ hs hd => (hs.1.discipline hd).2.1)
    (fun _ _ _ _ hs hd => (hs.1.discipline hd).2.1) hd
  refine TRun.balanced hW (h'.mono (fun _ _ _ _ hs => ⟨hs.1.1, hs.2.inv, hs.1.2⟩)
    fun _ _ s₁ s₂ ⟨⟨he, hk⟩, hd₁⟩ =>
    ⟨he, fun b hb => ?_⟩)
  by_cases hq : Q b
  · exact he.keeps_protected hd₁ hq
  by_cases hr : s₁.g.V.heap b = none ∨ Accessible hf s₁ b ∨ DelAccess s₁ b
  · exact hk b hb hq hr
  by_cases hres : s₁.g.Reserved b
  · exact he.keeps_reserved hres (hd₁.reservedLive b hres)
  · have hs : (s₁.g.V.heap b).isSome := by
      cases e : s₁.g.V.heap b
      · exact absurd (.inl e) hr
      · rfl
    obtain ⟨e, hst⟩ := he.keeps_unreached hd₁.deletions (fun _ x hx => hd₁.pendAccessible hx) hs
      (fun ha => hr (.inr (.inl ha)))
      (fun ha => hr (.inr (.inr ha))) hres
    exact ⟨by rw [e], hst⟩

/-- **End to end on a protected write set**: for `W` within `Q`, from a
state of the discipline, with the other threads' steps `OtherStep`s and
nothing more asked of them, the accumulated change is `CallOwnedBalanced`
on `W`. -/
theorem TRun.balanced_protected_of_sub {Q : Nat → Prop} {hf : Nat → Nat} {W : List Nat}
    (hW : W.Nodup) (hWQ : ∀ b ∈ W, Q b) {tr : List RunStep} {c p : Nat → Nat} {s s' : RunState}
    (hd : Discipline Q hf s)
    (h : TRun (fun c p s₁ s₂ => OwnStep A Ψ Q hf c p s₁ s₂ ∧
        ∀ x, (s₁.g.V.heap x).map Prod.snd ≠ (s₂.g.V.heap x).map Prod.snd → x ∈ W)
      (OtherStep A Ψ Q hf) tr c p s s') :
    ∃ d, ARun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) tr c p d s s' ∧
      CallOwnedBalanced s.g.V.heap s.g.L s'.g.V.heap s'.g.L W c p d :=
  TRun.balanced_protected hW hd
    (h.mono (fun _ _ _ _ hs => hs) fun _ _ _ _ hs => ⟨hs, fun b hb hq _ => absurd (hWQ b hb) hq⟩)

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.keeps_protected` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.keeps_protected : type_of% @OtherStep.keeps_protected := @OtherStep.keeps_protected

/-- `OtherStep.keeps_reserved` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.keeps_reserved : type_of% @OtherStep.keeps_reserved := @OtherStep.keeps_reserved

/-- `OtherStep.keeps_unreached` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.keeps_unreached : type_of% @OtherStep.keeps_unreached := @OtherStep.keeps_unreached

/-- `OtherStep.stale` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.stale : type_of% @OtherStep.stale := @OtherStep.stale

/-- `OtherStep.unreached` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.unreached : type_of% @OtherStep.unreached := @OtherStep.unreached

/-- `Discipline.protected_seen` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.protected_seen : type_of% @Discipline.protected_seen := @Discipline.protected_seen

end LeanObjectModel
