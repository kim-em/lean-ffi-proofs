/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DelInterleaved

/-!
# Other threads' steps keep the call's run public (DEL-INTERLEAVED-PHASE)

What the call's deletion run has still to drop (`RunReach`) is public
(`RunPublic`): allocated and shared, marked by no marking and reserved by
none. Another thread's step keeps it so (`OtherStepT.runPublic`), the
run's index moved by the step's edit to the deletion list.

- **What the run reaches after the step was public or no marking's
  before it**: the run's nodes are being deleted and keep their bodies
  (`EnvStepP.body_D`), so its direct children are as they were; a node
  the run reached before it, being visible, is no writer's destination and
  has no `edgeInc` entry (`PendingEdgesWF.edge_le`), so what it owns
  before the step is in the run's reach; and what owning edges reach after
  the step from the run's children was absent before it, reached by the
  other threads, in the run's reach, or exposed by an operation in flight
  (`OtherStepP.reach_back_gen`, `MarkCleanup.reach_back`), none of which
  is marked or reserved.
- **Public after it**: shared (`EnvStepP.shared_fwd` for the children,
  the discipline's `sharedClosed` after the step down the owning edges),
  unmarked (`EnvStepP.marked_back`) and unreserved (a shared unmarked
  object off the deletion list is visible, which a reservation not the
  call's is not, and the call's own markings are kept).
- The step is one or two `OtherStepP` steps, the second changing the
  operations in flight alone, or a writer's partial checked landing,
  which keeps every body, `stale` entry and marking and drops `edgeInc`
  entries alone (`OtherStepT.legacy_g`).

Nothing here is trusted: theorems only.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- What a run has still to drop is public: allocated and shared, marked by no marking and reserved by none. -/
def RunPublic (g : GState) (r : DelRun) : Prop :=
  ∀ x, RunReach g r x →
    (∃ o, g.V.heap x = some o ∧ isUnshared o.1.rc = false) ∧ ¬ g.Marked x ∧ ¬ g.Reserved x

/-! ## The run's reach in one state -/

/-- A run's node is being deleted. -/
theorem DelRun.mem_D {g : GState} (hsh : g.DelShape) {r : DelRun} (hr : r ∈ g.dels) {a : Nat}
    (ha : a ∈ r.nodes) : a ∈ g.D :=
  hsh.perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨r, hr, ha⟩)

/-- What a run has still to drop is owned by an object, its `stale` entries discounted. -/
theorem RunReach.owned {g : GState} (hsh : g.DelShape) {r : DelRun} (hr : r ∈ g.dels) {x : Nat}
    (h : RunReach g r x) :
    ∃ y o, g.V.heap y = some o ∧ g.L.count (.stale y x) < o.2.refs.count x := by
  cases h with
  | @slot a k j w o ha ho hk hw =>
    obtain ⟨o', ho', -, hst⟩ := hsh.active r hr a k ha
    rw [ho] at ho'; cases ho'
    refine ⟨a, o, ho, ?_⟩
    rw [hst, ← delRefs_count]
    exact Nat.lt_of_le_of_lt ((List.take_sublist_take_left hk).count_le x) (count_take_lt hw)
  | @queued t j w o ht ho hw =>
    refine ⟨t, o, ho, ?_⟩
    rw [hsh.queued r hr t ht, ← delRefs_count]
    exact List.count_pos_iff.mpr (List.mem_of_getElem? hw)
  | step _ _ he =>
    obtain ⟨o, ho, hlt⟩ := he
    exact ⟨_, o, ho, by omega⟩

/-- What a run has still to drop is allocated and off the deletion list. -/
theorem RunReach.live {g : GState} (hinv : g.Inv) (hsh : g.DelShape) {r : DelRun} (hr : r ∈ g.dels)
    {x : Nat} (h : RunReach g r x) : (g.V.heap x).isSome ∧ x ∉ g.D := by
  obtain ⟨y, o, ho, hlt⟩ := h.owned hsh hr
  exact hinv.1.owning_live ho hlt

/-- The children of a run's nodes: the active object's slots from the cursor on, the queued
objects' slots. -/
def RunBase (g : GState) (r : DelRun) (w : Nat) : Prop :=
  (∃ (a k j : Nat) (o : Obj), r.active = some (a, k) ∧ g.V.heap a = some o ∧ k ≤ j ∧
      (delRefs o.2)[j]? = some w) ∨
    ∃ (t j : Nat) (o : Obj), t ∈ r.todo ∧ g.V.heap t = some o ∧ (delRefs o.2)[j]? = some w

theorem RunBase.runReach {g : GState} {r : DelRun} {w : Nat} (h : RunBase g r w) : RunReach g r w := by
  rcases h with ⟨_, _, _, _, ha, ho, hk, hw⟩ | ⟨_, _, _, ht, ho, hw⟩
  · exact .slot ha ho hk hw
  · exact .queued ht ho hw

/-- What a run has still to drop is reached by owning edges from its nodes' children. -/
theorem RunReach.ownedReach {g : GState} {r : DelRun} {x : Nat} (h : RunReach g r x) :
    OwnedReach g.V.heap g.L (fun _ => True) (RunBase g r) x := by
  induction h with
  | slot ha ho hk hw => exact .root (Or.inl ⟨_, _, _, _, ha, ho, hk, hw⟩)
  | queued ht ho hw => exact .root (Or.inr ⟨_, _, _, ht, ho, hw⟩)
  | step _ _ he ih =>
    obtain ⟨o, ho, hlt⟩ := he
    exact .edge ih ho (by omega) trivial

/-- **A run's reach, back across a frame**: with every body after as before, the deletion
list and the `stale` entries kept, and no `edgeInc` entry of a node reached before lost
(removing one can make a non-owning edge owning, so extend the reach after), what the run
reaches after it reached before. -/
theorem RunReach.back {g g' : GState} {r : DelRun}
    (hbody : ∀ y o', g'.V.heap y = some o' → ∃ o, g.V.heap y = some o ∧ o'.2 = o.2)
    (hD : g'.D = g.D) (hst : ∀ y z, g'.L.count (.stale y z) = g.L.count (.stale y z))
    (hinc : ∀ y z, RunReach g r y → g.L.count (.edgeInc y z) ≤ g'.L.count (.edgeInc y z))
    {x : Nat} (h : RunReach g' r x) : RunReach g r x := by
  induction h with
  | slot ha ho hk hw =>
    obtain ⟨o, ho₀, hb⟩ := hbody _ _ ho
    exact .slot ha ho₀ hk (by rw [← hb]; exact hw)
  | queued ht ho hw =>
    obtain ⟨o, ho₀, hb⟩ := hbody _ _ ho
    exact .queued ht ho₀ (by rw [← hb]; exact hw)
  | @step x y _ hxD he ih =>
    obtain ⟨o', ho', hlt⟩ := he
    obtain ⟨o, ho, hb⟩ := hbody _ _ ho'
    refine .step ih (by rw [← hD]; exact hxD) ⟨o, ho, ?_⟩
    rw [← hb, ← hst]
    have := hinc x y ih
    omega

section Disc

variable {Q P : Nat → Prop} {hf : Nat → Nat} {W : List Nat} {s : RunState} {r : DelRun}

/-- A public run's reach is visible: shared, unmarked and off the deletion list. -/
theorem RunPublic.visible (hd : DisciplineS Q P hf W s) (hr : r ∈ s.g.dels)
    (hpub : RunPublic s.g r) {x : Nat} (hx : RunReach s.g r x) : Visible hf s x := by
  obtain ⟨⟨o, ho, hu⟩, hm, -⟩ := hpub x hx
  exact .root (.inr ⟨⟨o, ho, hu, .inr hm⟩, (hx.live hd.inv hd.deletions hr).2⟩)

/-- A public run's reach has no `edgeInc` entry: it is no writer's destination. -/
theorem RunPublic.noInc (hd : DisciplineS Q P hf W s) (hr : r ∈ s.g.dels)
    (hpub : RunPublic s.g r) {x : Nat} (hx : RunReach s.g r x) (z : Nat) :
    s.g.L.count (.edgeInc x z) = 0 :=
  Nat.eq_zero_of_not_pos fun hpos =>
    (hd.pendingEdge.edge_le x z hpos).2.2.1 (hpub.visible hd hr hx)

/-- A public run's reach is closed under the edges owned up to `stale` entries. -/
theorem RunPublic.closed (hd : DisciplineS Q P hf W s) (hr : r ∈ s.g.dels)
    (hpub : RunPublic s.g r) {y z : Nat} {o : Obj} (hy : RunReach s.g r y)
    (ho : s.g.V.heap y = some o) (hlt : s.g.L.count (.stale y z) < o.2.refs.count z) :
    RunReach s.g r z :=
  .step hy (hy.live hd.inv hd.deletions hr).2 ⟨o, ho, by rw [hpub.noInc hd hr hy]; omega⟩

/-- What owning edges reach from a public run's reach is in it. -/
theorem RunPublic.ownedReach (hd : DisciplineS Q P hf W s) (hr : r ∈ s.g.dels)
    (hpub : RunPublic s.g r) {roots : Nat → Prop} (hroots : ∀ x, roots x → RunReach s.g r x)
    {z : Nat} (hz : OwnedReach s.g.V.heap s.g.L (fun _ => True) roots z) : RunReach s.g r z := by
  induction hz with
  | root h => exact hroots _ h
  | edge _ ho hlt _ ih => exact hpub.closed hd hr ih ho hlt

end Disc

/-! ## One step -/

section Step

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat}

/-- **The children of a run's nodes after another thread's step** were its children before
it: the nodes are being deleted and keep their bodies (`EnvStepP.body_D`). -/
theorem EnvStepP.runBase {s s' : GState} (h : EnvStepP A Ψ Q P hf c p s s') (hinv : s.Inv)
    (hsh : s.DelShape) {r : DelRun} (hr : r ∈ s.dels) {w : Nat} (hw : RunBase s' r w) :
    RunReach s r w := by
  rcases hw with ⟨a, k, j, o', ha, ho', hk, hj⟩ | ⟨t, j, o', ht, ho', hj⟩
  · obtain ⟨o, ho, -⟩ := hsh.active r hr a k ha
    have hb := h.body_D hinv (DelRun.mem_D hsh hr (by simp [DelRun.nodes, ha])) ho ho'
    exact .slot ha ho hk (by rw [← hb]; exact hj)
  · have htD := DelRun.mem_D hsh hr (List.mem_append_right _ ht)
    obtain ⟨o, ho⟩ := hinv.1.deleting_live htD
    have hb := h.body_D hinv htD ho ho'
    exact .queued ht ho (by rw [← hb]; exact hj)

/-- **Another thread's `OtherStepP` step keeps a run public**, the run in the deletion list
before and after it. -/
theorem OtherStepP.runPublic {s s' : RunState} (h : OtherStepP A Ψ Q P hf c p s s')
    (hd : DisciplineS Q P hf [] s) {r : DelRun} (hr : r ∈ s.g.dels) (hr' : r ∈ s'.g.dels)
    (hpub : RunPublic s.g r) : RunPublic s'.g r := by
  have hd' : DisciplineS Q P hf [] s' := (hd.otherStepP h fun _ hw => by simp at hw).2.1
  have hR : ∀ {y z : Nat} {o : Obj}, RunReach s.g r y → s.g.V.heap y = some o →
      s.g.L.count (.stale y z) < o.2.refs.count z → RunReach s.g r z :=
    fun hy ho hlt => hpub.closed hd hr hy ho hlt
  have hbase : ∀ x, RunBase s'.g r x → RunReach s.g r x :=
    fun x hx => h.step.runBase hd.inv hd.deletions hr hx
  -- what the run reaches after the step is no marking's before it
  have hback : ∀ z, RunReach s'.g r z → ¬ s.g.Marked z ∧ ¬ s.g.Reserved z := by
    intro z hz
    have hz' := hz.ownedReach
    have hroots : ∀ x, RunBase s'.g r x → s.g.V.heap x = none ∨ OtherAccessible hf s x ∨
        RunReach s.g r x ∨ (PendStep A c p s.g s'.g ∧ s.g.PendReach x) :=
      fun x hx => .inr (.inr (.inl (hbase x hx)))
    have hG : s.g.V.heap z = none ∨ OtherAccessible hf s z ∨ RunReach s.g r z ∨
        (PendStep A c p s.g s'.g ∧ s.g.PendReach z) := by
      rcases h.step.marks_or with ⟨D, hmk⟩ | ⟨-, hc0⟩ | hc
      · exact h.reach_back_gen hd.deletions (h.unparked_of_unmark hmk) hR hroots hz'
      · exact h.reach_back_gen hd.deletions
          (fun q hq => by subst hc0; exact absurd hq (Nat.lt_irrefl 0)) hR hroots hz'
      · exact .inr (.inr (.inl (hpub.ownedReach hd hr hbase (hc.reach_back hz'))))
    rcases hG with h0 | ha | hz | ⟨-, hp⟩
    · refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨o, ho, -⟩ := hd.markedShared z hm
        rw [h0] at ho; cases ho
      · have := hd.reservedLive z hm
        rw [h0] at this; cases this
    · exact ⟨fun hm => (hd.markedHidden z hm).2.2.2 ha, fun hm => (hd.reservedPrivate z hm).1 ha⟩
    · exact ⟨(hpub z hz).2.1, (hpub z hz).2.2⟩
    · exact hd.pendPublic z hp
  have hunm : ∀ z, RunReach s'.g r z → ¬ s'.g.Marked z := fun z hz hm =>
    (h.step.marked_back hm).elim (hback z hz).1 (hback z hz).2
  -- shared after the step
  have hsh0 : ∀ z, RunBase s'.g r z → ∃ o, s'.g.V.heap z = some o ∧ isUnshared o.1.rc = false :=
    fun z hz => by
      obtain ⟨⟨o, ho, hu⟩, -⟩ := hpub z (hbase z hz)
      obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp
        (hz.runReach.live hd'.inv hd'.deletions hr').1
      exact ⟨o', ho', h.step.shared_fwd ho ho' hu⟩
  have hsh : ∀ z, RunReach s'.g r z → ∃ o, s'.g.V.heap z = some o ∧ isUnshared o.1.rc = false := by
    intro z hz
    induction hz with
    | slot ha ho hk hw => exact hsh0 _ (Or.inl ⟨_, _, _, _, ha, ho, hk, hw⟩)
    | queued ht ho hw => exact hsh0 _ (Or.inr ⟨_, _, _, ht, ho, hw⟩)
    | step hx hxD he ih =>
      obtain ⟨ox, hox, hux⟩ := ih
      obtain ⟨o, ho, hlt⟩ := he
      rw [hox] at ho; cases ho
      exact hd'.sharedClosed _ _ _ hox hux hxD (hunm _ hx) (by omega)
  intro z hz
  obtain ⟨o, ho, hu⟩ := hsh z hz
  refine ⟨⟨o, ho, hu⟩, hunm z hz, fun hres => ?_⟩
  have hvis : Visible hf s' z :=
    .root (.inr ⟨⟨o, ho, hu, .inr (hunm z hz)⟩, (hz.live hd'.inv hd'.deletions hr').2⟩)
  by_cases hcr : s'.g.CallReserved z
  · obtain ⟨m, hm, hbc, hx⟩ := hcr
    have hmf : m ∈ s'.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hm, by simpa using hbc⟩
    rw [h.callMarks] at hmf
    exact (hback z hz).2 ⟨m, (List.mem_filter.mp hmf).1, hx⟩
  · exact (hd'.reserved z hres).1 hcr hvis

end Step

/-! ## The split step -/

section Split

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {t : Nat} {cw : Nat → Prop} {hf c p : Nat → Nat}

/-- `OtherStepT.legacy`, the two-step case's intermediate state named: the state after the
first step, the operations in flight but one check as after the whole step. -/
theorem OtherStepT.legacy_g {s s' : RunState} (h : OtherStepT A Ψ Q P t cw hf c p s s')
    (hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst) :
    OtherStepP A Ψ Q P hf c p s s' ∨
      (∃ s₂ : RunState, OtherStepP A Ψ Q P hf c p s s₂ ∧
        ∃ t' a, s'.g = { s₂.g with pend := s₂.g.pend.erase (.staleCheck t' a) }) ∨
      (∃ t' w a k, k < w.out.length ∧ WriterLand A t' w a k s.g s'.g) := by
  rcases h.step.legacy with hP | ⟨g₂, t', a, hP, hc, hab, hm, e, hk⟩ | hpart
  · exact .inl (h.toP hP)
  · refine .inr (.inl (let H := h.toP₂ hP hc hab hm e ?_ ?_ ?_ ?_
      ⟨_, H.1, t', a, e⟩))
    · rw [e]
      rcases hk with ⟨hp2, -⟩ | ⟨w, hp2, -⟩
      · exact pend_ne_of_erase hm (by rw [hp2])
      · exact pend_ne_of_erase hm (by rw [hp2, List.length_map])
    · rcases hk with ⟨-, n, hcl⟩ | ⟨w, -, hwl⟩
      · intro q; rw [hcl.frame.2.2.1]
      · exact hwl.frame.2.2.1
    · have hDm : g₂.D = s.g.D ∧ g₂.marks = s.g.marks := by
        have hD' : g₂.D = s'.g.D := by rw [e]
        have hm' : g₂.marks = s'.g.marks := by rw [e]
        rcases hk with ⟨-, n, hcl⟩ | ⟨w, -, hwl⟩
        · exact ⟨hD'.trans hcl.frame.1, hm'.trans hcl.frame.2.1⟩
        · exact ⟨hD'.trans hwl.frame.1, hm'.trans hwl.frame.2.1⟩
      intro w₁ hw₁
      have hres : g₂.Reserved w₁.dst ↔ s.g.Reserved w₁.dst := by
        unfold GState.Reserved; rw [hDm.2]
      rw [hDm.1, hres]
      rcases hk with ⟨hp2, -⟩ | ⟨w, hp2, -⟩
      · exact hwf w₁ (by unfold GState.writers; rw [← hp2]; exact hw₁)
      · unfold GState.writers at hw₁; rw [hp2] at hw₁
        rcases writers_mapWriter hw₁ with h1 | ⟨rfl, h2⟩
        · exact hwf w₁ h1
        · exact hwf w (List.mem_filterMap.mpr ⟨_, h2, rfl⟩)
    · intro op hop y hy hsome
      have hD' : g₂.D = s'.g.D := by rw [e]
      have hV' : g₂.V = s'.g.V := by rw [e]
      rw [hD']
      have hdom : ∀ y, (s'.g.V.heap y = none ↔ s.g.V.heap y = none) := by
        rcases hk with ⟨-, n, hcl⟩ | ⟨w, -, hwl⟩
        · exact hcl.frame.2.2.2
        · exact hwl.frame.2.2.2
      have hs : ∃ o, s.g.V.heap y = some o := by
        cases hsv : s.g.V.heap y with
        | none => have := (hdom y).mpr hsv; rw [hV', this] at hsome; simp at hsome
        | some o => exact ⟨o, rfl⟩
      obtain ⟨o, ho⟩ := hs
      rcases hk with ⟨hp2, -⟩ | ⟨w, hp2, -⟩
      · rw [hp2] at hop; exact (h.pendFrame op hop y hy o ho).2.1
      · rw [hp2] at hop
        obtain ⟨op₀, hm₀, rfl⟩ := List.mem_map.mp hop
        rw [keptAt_mapWriter (w := w) (w' := { w with out := [] }) rfl] at hy
        exact (h.pendFrame op₀ hm₀ y hy o ho).2.1
  · exact .inr (.inr hpart)

end Split

/-! ## Other threads' steps keep the call's run public -/

section Main

/-- **Another thread's step keeps the call's run public**: the run `r` at `i`, moved to `i₁`
by the step's edit to the deletion list, which is not at the run (`DelsEdit.cursor`), keeps
its whole reach allocated, shared, unmarked and unreserved. An `OtherStepP` step's
(`OtherStepP.runPublic`); the same after a second step changing the operations in flight
alone; a writer's partial checked landing keeps every body, `stale` entry and marking, and
only drops `edgeInc` entries, which the run's reach has none of. -/
theorem OtherStepT.runPublic {Ψ : RetPolicy} {Q P : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat}
    {s s' : RunState} (h : OtherStepT A Ψ Q P tid (· ∈ ([] : List Nat)) hf c p s s')
    (hd : DisciplineS Q P hf [] s) {i i₁ : Nat} {r : DelRun} {e : DelsEdit}
    (hr : s.g.dels[i]? = some r) (he : e.Apply s.g.dels s'.g.dels) (hc : e.cursor i = some i₁)
    (hpub : RunPublic s.g r) : RunPublic s'.g r := by
  have hrm := List.mem_of_getElem? hr
  have hrm' := List.mem_of_getElem? (DelsEdit.cursor_run hr he hc)
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy_g hwf with hP | ⟨s₂, hP, t', a, e⟩ | ⟨t', w, a, k, -, hl⟩
  · exact hP.runPublic hd hrm hrm' hpub
  · have hr₂ : r ∈ s₂.g.dels := by rw [e] at hrm'; exact hrm'
    have h₂ := hP.runPublic hd hrm hr₂ hpub
    have hV : s'.g.V = s₂.g.V := by rw [e]
    have hL : s'.g.L = s₂.g.L := by rw [e]
    have hD : s'.g.D = s₂.g.D := by rw [e]
    have hmarks : s'.g.marks = s₂.g.marks := by rw [e]
    intro x hx
    obtain ⟨⟨o, ho, hu⟩, hm, hres⟩ := h₂ x (RunReach.back (fun y o' hy => ⟨o', by rw [← hV]; exact hy, rfl⟩)
      hD (fun _ _ => by rw [hL]) (fun _ _ _ => by rw [hL]; exact Nat.le_refl _) hx)
    refine ⟨⟨o, by rw [hV]; exact ho, hu⟩, ?_, ?_⟩
    · unfold GState.Marked; rw [hmarks]; exact hm
    · unfold GState.Reserved; rw [hmarks]; exact hres
  · obtain ⟨-, -, -, hD, hmarks, -⟩ := hl.facts
    intro x hx
    have hx₀ : RunReach s.g r x := RunReach.back (fun y o' hy => by
        obtain ⟨o, ho, hb, -⟩ := hl.heap_back hy
        exact ⟨o, ho, hb⟩) hD (fun y z => hl.stale y z)
      (fun y z hy => by rw [hpub.noInc hd hrm hy z]; exact Nat.zero_le _) hx
    obtain ⟨⟨o, ho, hu⟩, hm, hres⟩ := hpub x hx₀
    obtain ⟨o', ho', -, -, hu', -⟩ := hl.heap_fwd ho
    refine ⟨⟨o', ho', by rw [hu']; exact hu⟩, ?_, ?_⟩
    · unfold GState.Marked; rw [hmarks]; exact hm
    · unfold GState.Reserved; rw [hmarks]; exact hres

end Main

end LeanObjectModel
