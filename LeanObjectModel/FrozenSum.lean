/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTemp

/-!
# A frozen count with its releases in flight (FROZEN-SUM)

`GRun.frozen` keeps a frozen protected count in the never-freed band,
not frozen: a release checked before the count froze commits after it
(`RelMove`, one up), so a count at `LEAN_RC_STICKY` with a release in
flight leaves the frozen band (`BigTempRelease.runF`). This file keeps a
protected count frozen when its count with its releases in flight
(`GState.pendRel`) is at most `LEAN_RC_STICKY` at the run's entry
(`GState.FrozenSum`): every check opens a release only above
`LEAN_RC_STICKY_DROP` (`PendStep.relCheck`, `DelStep.scanCheck`,
`MarkCleanup.spendCheck`), every commit raises its count by one and
spends one of its releases (`relCommit`, `scanCommit`, `spendCommit`),
and every other count move at a frozen count lowers it (an increment of
a multi-threaded count, a skipped drop) or writes 0 (persistence, which
`Rely` excludes for a protected count). The sum is therefore never
raised (`GState.KeepsSum`), and `GRun.frozenSum` composes.

Nothing here is trusted: `FrozenSum`, `KeepsSum` and `KeepsBand` are
proof devices. As every frozen-count result, this describes the runtime
for runs whose release checks read the current count (RELAXRF-DROP,
decision 53, docs/TRUST.md row 62) and, under the increment-headroom
premise (`Headroom.lean`), whose increments' commits leave the count
above `LEAN_RC_STUCK_ST`: without it, increments checked above
`LEAN_RC_STICKY` and committed after it froze could take the count below
`LEAN_RC_STUCK_ST` with no release in flight, which `Rely` excludes for a
protected count.

What it recovers of `BigTempQuiet` is its first clause and `a ∉ D`,
for every state reached by a run from the entry
(`GRun.frozen_stays`); its other clauses (the temporaries' word, their
privacy and the ledger's skips) are QUIET-REST (STATUS.md).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## The per-step device -/

/-- A heap move that keeps every count in the frozen band (above
`LEAN_RC_STUCK_ST`, at or below `LEAN_RC_STICKY`) where it is or lower,
or writes 0 over it (not trusted: a proof device). -/
def KeepsBand (H H' : LeanHeap) : Prop :=
  ∀ a o o', H a = some o → H' a = some o' → Layout.rcStuckSt < o.1.rc → o.1.rc ≤ Layout.rcSticky →
    o'.1.rc ≤ o.1.rc ∨ o'.1.rc = 0

/-- A step that never raises an object's count with its releases in
flight, but by writing 0 over it, where that sum is already at most
`LEAN_RC_STICKY` (and the count above `LEAN_RC_STUCK_ST`): a frozen count
whose sum is above `LEAN_RC_STICKY` is not constrained (not trusted: a
proof device). -/
def GState.KeepsSum (g g' : GState) : Prop :=
  ∀ a o o', g.V.heap a = some o → g'.V.heap a = some o' → Layout.rcStuckSt < o.1.rc →
    o.1.rc + g.pendRel a ≤ Layout.rcSticky →
    o'.1.rc = 0 ∨ o'.1.rc + g'.pendRel a ≤ o.1.rc + g.pendRel a

theorem KeepsBand.refl (H : LeanHeap) : KeepsBand H H := fun _ o o' h h' _ _ => by
  rw [h] at h'; cases h'; exact .inl (Int.le_refl _)

theorem KeepsBand.of_eq {H H' : LeanHeap} (e : H' = H) : KeepsBand H H' := by
  subst e; exact .refl _

/-- A count update of the threads (`RCMove`: an `MtMove`) lowers a count
at or below `LEAN_RC_STICKY_DROP`. -/
theorem RCMove.keepsBand {H H' : LeanHeap} {f : Nat → Prop} (h : RCMove H H' f) :
    KeepsBand H H' := fun a o o' ho ho' hst hle => by
  have h1 : Layout.rcSticky < 0 := by decide
  have h2 : Layout.rcSticky < Layout.rcStickyDrop := by decide
  have hn : o.1.rc < 0 := by omega
  have hsd : o.1.rc ≤ Layout.rcStickyDrop := by omega
  exact .inl (((h.2.2 a o o' ho ho').2 hn).2.2 hsd)

/-- A body write that keeps the count. -/
theorem KeepsBand.set_rc {H : LeanHeap} {x : Nat} {o₁ : Obj} (ho : H x = some o₁) {o' : Obj}
    (hrc : o'.1.rc = o₁.1.rc) : KeepsBand H (H.set x o') := fun a o o₂ h h' _ _ => by
  by_cases e : a = x
  · subst e; rw [ho] at h; cases h
    simp only [LeanHeap.set, ite_true, Option.some.injEq] at h'; subst h'; rw [hrc]
    exact .inl (Int.le_refl _)
  · simp only [LeanHeap.set, e, ite_false] at h'; rw [h] at h'; cases h'; exact .inl (Int.le_refl _)

/-- An allocator step changes no surviving count. -/
theorem AllocStep.keepsBand {c p : Nat → Nat} {s s' : GState} (h : AllocStep A c p s s') :
    KeepsBand s.V.heap s'.V.heap := fun a o o' ho ho' _ _ => by
  rcases h.heap a with e | ⟨e, -⟩ | ⟨-, -, e, -⟩
  · rw [e, ho] at ho'; cases ho'; exact .inl (Int.le_refl _)
  · rw [e] at ho; cases ho
  · rw [e] at ho'; cases ho'

/-- A frozen count is not unshared. -/
theorem isUnshared_band {rc : Int} (hst : Layout.rcStuckSt < rc) (hle : rc ≤ Layout.rcSticky) :
    isUnshared rc = false := by
  have : Layout.rcSticky < 0 := by decide
  simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

/-- A marking's rewrite of the objects `M` whose counts pass `P`, the
frozen band failing `P` or the rewrite writing 0. -/
theorem LeanHeap.markRc_keepsBand {H : LeanHeap} {M : List Nat} {f : Int → Int} {P : Int → Bool}
    (hM : ∀ c ∈ M, ∃ o, H c = some o ∧ P o.1.rc = true)
    (hf : ∀ rc, P rc = true → Layout.rcStuckSt < rc → rc ≤ Layout.rcSticky → f rc = 0) :
    KeepsBand H (H.markRc M f) := fun a o o' ho ho' hst hle => by
  obtain ⟨o₀, h0, -, -, -, -, hrc⟩ := LeanHeap.markRc_some ho'
  rw [ho] at h0; cases h0
  rw [hrc]; split
  · next hm =>
    obtain ⟨ob, hob, hp⟩ := hM a hm
    rw [ho] at hob; cases hob
    exact .inr (hf _ hp hst hle)
  · exact .inl (Int.le_refl _)

/-- A marking keeps the frozen band: `lean_mark_mt` rewrites only
unshared counts (`MarkSet isUnshared`), persistence writes 0. -/
theorem EnvMark.keepsBand {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') : KeepsBand s.V.heap V'.heap := by
  cases h with
  | markMt _ _ _ _ hM hm =>
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    have e : ∀ c, c ∈ M' ↔ c ∈ M := fun c => (hM.mem_iff hM' c).symm
    exact LeanHeap.markRc_keepsBand (P := isUnshared) (fun c hc => hM.live ((e c).1 hc))
      fun rc hp hst hle => absurd hp (by rw [isUnshared_band hst hle]; decide)
  | markPersistent _ _ _ hM hm =>
    obtain ⟨M', hM', rfl, -⟩ := hm.ok
    have e : ∀ c, c ∈ M' ↔ c ∈ M := fun c => (hM.mem_iff hM' c).symm
    exact LeanHeap.markRc_keepsBand (P := hasRc) (fun c hc => hM.live ((e c).1 hc))
      fun _ _ _ _ => rfl

/-- A split marking's step keeps the frozen band: it rewrites only
unshared counts (`MarkSplit.Writes`). -/
theorem MarkSplit.keepsBand {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') :
    KeepsBand s.V.heap s'.V.heap := by
  obtain ⟨N, -, hN, hW, -⟩ := h.writes
  rw [hW.1]
  exact LeanHeap.markRc_keepsBand (P := isUnshared)
    (fun c hc => let ⟨o, ho, hu, _⟩ := (hN c hc).2.2.2.1; ⟨o, ho, hu⟩)
    fun rc hp hst hle => absurd hp (by rw [isUnshared_band hst hle]; decide)

/-- A step that keeps the frozen band and adds no release in flight of a
frozen object keeps every sum. -/
theorem GState.KeepsSum.of_band {g g' : GState} (hk : KeepsBand g.V.heap g'.V.heap)
    (hp : ∀ a o, g.V.heap a = some o → Layout.rcStuckSt < o.1.rc →
      o.1.rc + g.pendRel a ≤ Layout.rcSticky → g'.pendRel a ≤ g.pendRel a) :
    g.KeepsSum g' := fun a o o' ho ho' hst hb => by
  have hle := hp a o ho hst hb
  rcases hk a o o' ho ho' hst (by omega) with h | h
  · exact .inr (by omega)
  · exact .inl h

/-- A frozen count is no check's: its sum is at most `LEAN_RC_STICKY`, below
`LEAN_RC_STICKY_DROP`. -/
theorem sum_le_stickyDrop {rc : Int} {n : Nat} (hb : rc + n ≤ Layout.rcSticky) :
    ¬ Layout.rcStickyDrop < rc := by
  have : Layout.rcSticky < Layout.rcStickyDrop := by decide
  omega

/-! ## Each kind of step -/

/-- **A deletion's step keeps every sum (`KeepsSum`), the operations in
flight kept (`hp`)**: a decrement skips at a frozen
count (`decRef`), its check opens a release only above
`LEAN_RC_STICKY_DROP`, and its split add (`scanCommit`) spends the
release it commits. -/
theorem DelStep.keepsSum {c : Nat → Nat} {s s' : GState} (h : DelStep A c s s')
    (hp : s'.pend = s.pend) : s.KeepsSum s' := fun a o o' ho ho' hst hb => by
  have hle : s'.pendRel a ≤ s.pendRel a ∨ s'.pendRel a + 1 ≤ s.pendRel a := by
    rcases h.pendRel_le_or hp a with hl | ⟨ob, hob, hgt, -⟩
    · exact .inl hl
    · rw [ho] at hob; cases hob; exact absurd hgt (sum_le_stickyDrop hb)
  have hsd : o.1.rc ≤ Layout.rcStickyDrop := by
    have : Layout.rcSticky < Layout.rcStickyDrop := by decide
    omega
  rcases h.heap a with e | ⟨o₁, rc', h₁, h₂, hmv⟩ | e
  · rw [e, ho] at ho'; cases ho'; rcases hle with hl | hl <;> exact .inr (by omega)
  · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'
    rcases hmv with hd | ⟨-, -, he⟩
    · have := decRef_le_stickyDrop hd hsd
      rcases hle with hl | hl <;> exact .inr (by dsimp only; omega)
    · have := h.pendRel_relMove hp ho h₂ he hsd
      exact .inr (by dsimp only; omega)
  · rw [e] at ho'; cases ho'

/-- **A failed marking's cleanup keeps every sum**: a whole drop
(`spendLive`, an `MtMove`), a deletion's start (no count change), a
check (a release added only above `LEAN_RC_STICKY_DROP`), or a split
drop's add (`spendCommit`, the count up by one and its release spent). -/
theorem MarkCleanup.keepsSum {c : Nat → Nat} {s s' : GState} (h : MarkCleanup A c s s') :
    s.KeepsSum s' := by
  cases h with
  | spendLive hi _ _ hp _ hm =>
    obtain ⟨_, hmv⟩ := hp.1.rcMove
    have e1 : s'.pend = s.pend := hp.pend
    have e2 : s'.dels = s.dels := hp.dels
    exact .of_band hmv.keepsBand fun a _ _ _ _ => Nat.le_of_eq
      (GState.pendRel_congr e1 e2 (by rw [hm]; exact Marking.map_rel_set hi rfl) a)
  | spendDel _ _ _ hdl _ _ _ _ hpd => exact hdl.keepsSum hpd
  | @release _ _ i x r hi _ _ _ e =>
    subst e
    exact .of_band (.refl _) fun a _ _ _ _ => Nat.le_of_eq (GState.pendRel_congr (g := s)
      (g' := { s with marks := s.marks.set i { r with res := r.res.erase x } }) rfl rfl
      (Marking.map_rel_set hi rfl) a)
  | @erase _ _ i r hi _ _ _ _ e hn =>
    subst e
    exact .of_band (.refl _) fun a _ _ _ _ => Nat.le_of_eq (GState.pendRel_eraseMark (s := s)
      (s' := { s with marks := s.marks.eraseIdx i }) rfl rfl hi hn rfl a)
  | @spendCheck _ _ i a t r o hi _ _ hrel _ ho _ hlo _ _ _ _ e =>
    subst e
    refine .of_band (.refl _) fun b ob hob _ hb => ?_
    have := GState.pendRel_setMark (s := s)
      (s' := { s with marks := s.marks.set i { r with rel := some (t, a) } })
      (x := { r with rel := some (t, a) }) rfl rfl hi rfl b
    rw [Marking.releases_none hrel, Marking.releases_some rfl] at this
    by_cases e : b = a
    · subst e; rw [ho] at hob; cases hob; exact absurd hlo (sum_le_stickyDrop hb)
    · simp only [e, ite_false] at this; omega
  | @spendCommit _ _ i a t r o hi _ _ hrel _ _ ho hst hrc _ _ hup _ _ _ _ hdl _ _ hpd hm =>
    intro b ob ob' hob hob' _ _
    have hr := GState.pendRel_setMark hpd hdl hi hm b
    rw [Marking.releases_some hrel, Marking.releases_none rfl] at hr
    rw [hup.heap_apply ho] at hob'
    by_cases e : b = a
    · subst e; rw [ho] at hob; cases hob
      simp only [eq_self, ↓reduceIte, Option.some.injEq] at hob' hr; subst hob'
      exact .inr (by dsimp only; omega)
    · simp only [e, ↓reduceIte] at hob'; rw [hob] at hob'; cases hob'
      simp only [e, ite_false, Nat.add_zero] at hr
      exact .inr (by omega)
  | @spendAbort _ _ i a t r hi _ hrel _ e =>
    subst e
    refine .of_band (.refl _) fun b _ _ _ _ => ?_
    have := GState.pendRel_setMark (s := s)
      (s' := { s with marks := s.marks.set i { r with rel := none } })
      (x := { r with rel := none }) rfl rfl hi rfl b
    have h0 : ({ r with rel := none } : Marking).releases b = 0 := rfl
    omega

/-- **An operation in flight's step keeps every sum**: a count update
lowers a frozen count, a check opens a release only above
`LEAN_RC_STICKY_DROP`, and a release's commit raises its count by one and
spends it. -/
theorem PendStep.keepsSum {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s') :
    s.KeepsSum s' := by
  have hpl : ∀ a o, s.V.heap a = some o → Layout.rcStuckSt < o.1.rc →
      o.1.rc + s.pendRel a ≤ Layout.rcSticky → s'.pendRel a ≤ s.pendRel a :=
    fun a o ho _ hb => by
      rcases h.pendRel_le_or with hl | ⟨b, ob, hob, hgt, -, hl⟩
      · exact hl a
      · by_cases e : a = b
        · subst e; rw [ho] at hob; cases hob; exact absurd hgt (sum_le_stickyDrop hb)
        · exact hl a e
  rcases h.rcMove_or with hm | ⟨w, hd, cap, xs, -, hx, hrc, hne⟩ |
      ⟨x, hd, size, v, v', hx, hx', -, hne, -⟩ | ⟨t, a, o, hmem, ho, -, hrc, ho', hne, hpd⟩
  · exact .of_band hm.keepsBand hpl
  · refine .of_band (fun b o o' ho ho' hst hle => ?_) hpl
    by_cases e : b = w.dst
    · subst e; rw [hx] at ho; cases ho
      have : Layout.rcSticky < 0 := by decide
      simp only [hrc] at hle; omega
    · rw [hne b e, ho] at ho'; cases ho'; exact .inl (Int.le_refl _)
  · refine .of_band (fun b o o' ho ho' _ _ => ?_) hpl
    by_cases e : b = x
    · subst e; rw [hx] at ho; rw [hx'] at ho'; cases ho; cases ho'; exact .inl (Int.le_refl _)
    · rw [hne b e, ho] at ho'; cases ho'; exact .inl (Int.le_refl _)
  · intro b ob ob' hob hob' _ _
    have hr := GState.pendRel_erase hmem hpd h.dels h.marks b
    by_cases e : b = a
    · subst e; rw [ho] at hob; cases hob; rw [ho'] at hob'; cases hob'
      simp only [PendingOp.releases, ite_true] at hr
      exact .inr (by dsimp only; omega)
    · rw [hne b e, hob] at hob'; cases hob'
      simp only [PendingOp.releases, e, ite_false, Nat.add_zero] at hr
      exact .inr (by omega)

/-- **Every step of the threads keeps every sum** in `KeepsSum`'s guarded
sense: of an object live before and after, above `LEAN_RC_STUCK_ST` with
its sum at most `LEAN_RC_STICKY`, the sum does not rise, or the count is
written 0 (persistence, on an object outside the protected set). That a
protected count's sum stays at most `LEAN_RC_STICKY` along a run is
`GRun.frozenSum`, where `Rely` excludes the 0. -/
theorem EnvStepP.keepsSum {P : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepP A Ψ Q P hf c p s s') : s.KeepsSum s' := by
  have pl : s'.pend = s.pend → s'.dels = s.dels → s'.marks = s.marks → ∀ a o, s.V.heap a = some o →
      Layout.rcStuckSt < o.1.rc → o.1.rc + s.pendRel a ≤ Layout.rcSticky →
      s'.pendRel a ≤ s.pendRel a :=
    fun e d k _ _ _ _ _ => by unfold GState.pendRel; rw [e, d, k]; exact Nat.le_refl _
  cases h with
  | pending h => exact h.keepsSum
  | prim h =>
    exact .of_band (by obtain ⟨_, hm⟩ := h.1.rcMove; exact hm.keepsBand) (pl h.pend h.dels h.marks)
  | stale h =>
    exact .of_band (by obtain ⟨_, hm⟩ := h.rcMove; exact hm.keepsBand) fun a _ _ _ _ => by
      rw [GState.pendRel_of_drop h.pend h.dels h.marks]; exact Nat.le_refl _
  | mark hm => exact .of_band hm.keepsBand (pl (by assumption) (by assumption) (by assumption))
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ hrc =>
    refine .of_band (fun a o o' ho ho' _ _ => ?_) (pl (by assumption) (by assumption) (by assumption))
    rw [hrc a o o' ho ho']; exact .inl (Int.le_refl _)
  | write hx _ _ _ _ hV =>
    exact .of_band (by rw [hV]; exact KeepsBand.set_rc hx rfl)
      (pl (by assumption) (by assumption) (by assumption))
  | del h => exact h.keepsSum (by assumption)
  | alloc h => exact .of_band h.keepsBand (pl (by assumption) h.kept.2.2 (by assumption))
  | slot hy ha _ _ _ _ hV =>
    exact .of_band (by rw [hV]; exact KeepsBand.set_rc hy ha.rc)
      (pl (by assumption) (by assumption) (by assumption))
  | walk h => exact .of_band h.keepsBand fun a _ _ _ _ => h.pendRel_le a
  | update h =>
    exact .of_band (by rw [h.view]; exact KeepsBand.set_rc h.obj h.act.rc) (pl h.pend h.dels h.marks)
  | cleanup h => exact h.keepsSum

/-! ## Along a run -/

/-- **A protected count frozen with its releases in flight**: allocated,
above `LEAN_RC_STUCK_ST`, and at or below `LEAN_RC_STICKY` with its
releases in flight (`GState.pendRel`) committed (not trusted: a proof
device). -/
def GState.FrozenSum (g : GState) (a : Nat) : Prop :=
  ∃ o, g.V.heap a = some o ∧ Layout.rcStuckSt < o.1.rc ∧ o.1.rc + g.pendRel a ≤ Layout.rcSticky

/-- Its count is frozen. -/
theorem GState.FrozenSum.frozen {g : GState} {a : Nat} (h : g.FrozenSum a) :
    ∃ o, g.V.heap a = some o ∧ rcKind o.1.rc = .mtFrozen := by
  obtain ⟨o, ho, hst, hle⟩ := h
  exact ⟨o, ho, rcKind_frozen_iff.mpr ⟨hst, by omega⟩⟩

/-- It is bounded (`GState.FrozenBound`). -/
theorem GState.FrozenSum.bound {g : GState} {a : Nat} (h : g.FrozenSum a) : g.FrozenBound a := by
  obtain ⟨o, ho, hst, hle⟩ := h
  have : Layout.rcSticky < Layout.rcStickyDrop := by decide
  exact ⟨o, ho, hst, by omega⟩

/-- A frozen count with no release in flight. -/
theorem GState.FrozenSum.of_frozen {g : GState} {a : Nat} {o : Obj} (ho : g.V.heap a = some o)
    (hfz : rcKind o.1.rc = .mtFrozen) (h0 : g.pendRel a = 0) : g.FrozenSum a := by
  obtain ⟨hl, hh⟩ := rcKind_frozen_iff.mp hfz
  exact ⟨o, ho, hl, by omega⟩

section Discipline

variable {Q : Nat → Prop} {hf : Nat → Nat}

/-- A step that keeps every sum and moves a protected count as `Rely`
allows (multi-threaded and above `LEAN_RC_STUCK_ST`, never 0) keeps a
protected count's sum. -/
theorem GState.FrozenSum.step {g g' : GState} {held : Nat → Nat} {a : Nat}
    (hb : g.FrozenSum a) (hq : Q a) (hr : Rely Q held g.V.heap g'.V.heap)
    (hk : g.KeepsSum g') (hlive : (g'.V.heap a).isSome) : g'.FrozenSum a := by
  obtain ⟨o, ho, hst, hle⟩ := hb
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hlive
  have hneg : o.1.rc < 0 := by
    have : Layout.rcSticky < 0 := by decide
    omega
  have hc := ((hr a hq).2 o o' ho ho').2
  unfold RelyCount at hc
  split at hc
  · obtain ⟨hst', hneg', -⟩ := hc
    refine ⟨o', ho', hst', ?_⟩
    rcases hk a o o' ho ho' hst hle with h | h <;> omega
  · next hn => exact absurd ⟨hst, hneg⟩ hn

/-- **Another thread's step keeps a protected count's sum.** -/
theorem OtherStep.frozenSum {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) (hb : s.g.FrozenSum a) : s'.g.FrozenSum a := by
  obtain ⟨hr, hd', -⟩ := h.discipline hd
  exact hb.step hq hr h.1.keepsSum (hd'.present a hq)

/-- **The call's own step keeps a protected count's sum.** -/
theorem OwnStep.frozenSum {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) (hb : s.g.FrozenSum a) : s'.g.FrozenSum a := by
  obtain ⟨hr, hd', -⟩ := h.discipline hd
  exact hb.step hq hr h.envStep.keepsSum (hd'.present a hq)

/-- **Along a run of the call among other threads, from a state of the
ownership discipline, a protected count's sum stays at most
`LEAN_RC_STICKY`** (`GState.FrozenSum`), the object outside the deletion
worklist. -/
theorem GRun.frozenSum {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => OwnStep A Ψ Q hf c p s s') (fun c p s s' => OtherStep A Ψ Q hf c p s s')
      c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) (hb : s.g.FrozenSum a) :
    s'.g.FrozenSum a ∧ a ∉ s'.g.D := by
  induction h with
  | done => exact ⟨hb, hd.notDeleting a hq⟩
  | own hs _ ih => exact ih (hs.discipline hd).2.1 (hs.frozenSum hd hq hb)
  | env hs _ ih => exact ih (hs.discipline hd).2.1 (hs.frozenSum hd hq hb)

/-- **Along a run of the call among other threads, from a state of the
ownership discipline, a protected count frozen at entry with its
releases in flight committed at most `LEAN_RC_STICKY` stays frozen**
(`rcKind = .mtFrozen`, `BigTempQuiet`'s first clause), the object
outside the deletion worklist. A frozen count with no release in flight
at entry is one (`GState.FrozenSum.of_frozen`). -/
theorem GRun.frozen_stays {c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p s s' => OwnStep A Ψ Q hf c p s s') (fun c p s s' => OtherStep A Ψ Q hf c p s s')
      c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hq : Q a) (hb : s.g.FrozenSum a) :
    (∃ o', s'.g.V.heap a = some o' ∧ rcKind o'.1.rc = .mtFrozen) ∧ a ∉ s'.g.D :=
  let ⟨hs, hD⟩ := h.frozenSum hd hq hb
  ⟨hs.frozen, hD⟩

/-- **`BigTempQuiet`'s first clause over a window of run prefixes**: every
state of `win` reached from `s` by a run of the call among other threads,
from a state of the discipline with the argument's sum at most
`LEAN_RC_STICKY`, holds the argument at a frozen count, off the deletion
worklist. -/
theorem GRun.frozen_window {a : Nat} {s : RunState} {win : List (RunState × List Bool)}
    (hw : ∀ p ∈ win, ∃ c q, GRun (fun c p s s' => OwnStep A Ψ Q hf c p s s')
      (fun c p s s' => OtherStep A Ψ Q hf c p s s') c q s p.1)
    (hd : Discipline Q hf s) (hq : Q a) (hb : s.g.FrozenSum a) :
    ∀ p ∈ win, (∃ o, p.1.g.V.heap a = some o ∧ rcKind o.1.rc = .mtFrozen) ∧ a ∉ p.1.g.D :=
  fun p hp => let ⟨_, _, hr⟩ := hw p hp; hr.frozen_stays hd hq hb

end Discipline

end LeanObjectModel
