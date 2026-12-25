/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnDel

/-!
# The call's open child release, along interleaved runs (DEL-RECORD-INV)

Not trusted (docs/TRUST.md, *Not trusted*): a conclusion shape and lemmas.
At the call's run of its deletion (`PhaseRD.del a i`), a child release the
run has open (`DelRun.rel = some (t, w)`, opened by `check`) is the call's
thread's, at an unfinished slot, on that slot's child, and the child is
allocated with its count in `(LEAN_RC_STUCK_ST, 0)` (`RecordOKAt`). It holds
at the end of a `SeqRD` run, with other threads' steps between the call's
(`SeqRD.recordJ`), given two premises: `RecordJ` at the run's first cut
(nothing at a release phase, `SeqRD.recordJ_base`: a run starting inside a
deletion must bring its invariant), and the global invariant and the
deletions' shape at every cut of the run from which an `OwnDelStart` can
leave (whether or not the run takes it). So at the call's run the merged
`scanAbort`'s premise (`RecordOKAt.noAbort`), and `free`
(`RecordOKAt.noFreeOpen`) and `pop` (`RecordOKAt.noPopOpen`) with the
record open, have no instance at the end of such a run.
- `RecordOKAt`, the invariant at the call's run; `RecordJ`, it at the
  phase's cursor, with `GState.Inv` and `GState.DelShape`.
- **The static half** (`RecordOKAt.keep`): the parent active at the slot
  is being deleted (`DelShape.active_mem`), so a step keeping the bodies of
  what is being deleted keeps the slot's child; the slot's edge is still
  owning (`DelShape.owning`), so the child is allocated
  (`GState.Inv.owning_live`).
- **The band**: opened by `check` from its premises (`OwnDelLoop.recordOKAt`;
  the count it read is the current one, `DelChildObs`, see `RecordOKAt`'s
  caveat), and kept by every other thread's step: shared stays shared
  (`EnvStepP.shared_fwd`) and negative stays negative
  (`EnvStepP.neg_rec`). The one step that can take a negative count to `0`
  is a persistent marking, and the open record blocks it: the record is a
  release in flight of the child (`DelRun.pendRel_pos`), and
  `lean_mark_persistent`'s quiescence premise (`EnvMark.markPersistent`,
  `GState.pendRel` zero on what it marks) excludes the child
  (`DelRun.blocksPersistent`, `EnvMark.not_mem_of_pendRel`).
- **Another thread's step** (`EnvStepX.recordOKAt`) through its legacy
  image (`EnvStepX.legacy`): an `EnvStepP` step, one followed by a pending
  step closing a stale check, or a writer's partial checked landing
  (`WriterLand.heap_fwd`). Its edit is not at the call's run
  (`EnvE_RDAt`), so the run moves to the cursor (`DelsEdit.cursor_run`).
- **The premise at the starts a run takes** (`SeqRD.recordJ_at`,
  DEL-INTERLEAVED): the global invariant and the deletions' shape asked
  only at the pre-state of each split start the run takes;
  `SeqRD.recordJ`'s premise gives it (`SeqRD.recordJ_at_premise`), and
  `SeqRD.recordJ` is proved through it.
- **The call's own edges** (`RecordJ.own`): the start pushes the run with
  no record (`OwnDelStart.recordOKAt`); a loop step sets the run, `check`
  opening the record in band and every other arm closing or leaving it
  closed (`OwnDelLoop.recordOKAt`); the exit leaves the deletion phase.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The invariant -/

/-- **The call's open child release at its run** (not trusted): at run
`i` of the deletion list, an open release `(t, w)` is the call's thread's
(`t = tid`), its run's object `b` active at a slot `k` whose child is `w`
(`delRefs`, so `k` before the end), and `w` allocated with its count in
`(LEAN_RC_STUCK_ST, 0)` (`GState.MtBand`).

**Caveat (RELAXRF-DROP).** The band comes from `check`'s premise
`LEAN_RC_STICKY_DROP < rc < 0`, read through `DelChildObs`, which in this
model is the child's current count. At the runtime that read is a relaxed
load (`lean_internal_get_rc` in `lean_is_never_freed`, lean.h:694-697,
under the `m_rc` premise), and `dec` (object.cpp:340-352) loads the count
at 343 and 345 before it: the band also asks that those earlier loads be
sign-safe, ordered after the child became multi-threaded. A stale in-band
read could open a record on a count that is in fact outside the band, so
whichever way RELAXRF-DROP is ruled, this invariant's band must be
revisited; it is not unconditional of the read policy. -/
def RecordOKAt (tid i : Nat) (g : GState) : Prop :=
  ∀ r, g.dels[i]? = some r → ∀ t w, r.rel = some (t, w) → t = tid ∧
    ∃ b k ob, r.active = some (b, k) ∧ g.V.heap b = some ob ∧ (delRefs ob.2)[k]? = some w ∧
      g.MtBand w

/-- **The invariant at a phase of the call's deletion** (not trusted): at
`del a i`, the global invariant, the deletions' shape, the call's run at
the cursor, and `RecordOKAt` there; at a release phase, nothing (the
index of a run `OwnDelFinish` erased may be another's). -/
def RecordJ (tid : Nat) (φ : PhaseRD) (g : GState) : Prop :=
  ∀ a i, φ = .del a i → g.Inv ∧ g.DelShape ∧ (∃ r, g.dels[i]? = some r) ∧ RecordOKAt tid i g

/-- A run with no record open satisfies the invariant. -/
theorem RecordOKAt.of_rel_none {tid i : Nat} {g : GState} {x : DelRun} (hx : g.dels[i]? = some x)
    (hrel : x.rel = none) : RecordOKAt tid i g := by
  intro r hr t w h
  rw [hx] at hr; cases hr
  rw [hrel] at h; cases h

/-- **An open record of a run is a release in flight of its child**
(`GState.pendRel`, the deletions' part). -/
theorem DelRun.pendRel_pos {g : GState} {i t w : Nat} {r : DelRun} (hr : g.dels[i]? = some r)
    (hrel : r.rel = some (t, w)) : 0 < g.pendRel w := by
  have h1 : r.releases w = 1 := by simp [DelRun.releases, hrel]
  have h2 : r.releases w ≤ (g.dels.map fun r => r.releases w).sum :=
    nat_le_sum_of_mem (List.mem_map.mpr ⟨r, List.mem_of_getElem? hr, rfl⟩)
  unfold GState.pendRel
  omega

/-- **An open record blocks `lean_mark_persistent` on its child**: the
marking's quiescence premise (`EnvMark.markPersistent`: no release in
flight of what it marks, `GState.pendRel` zero, the program rule of
PLAN.md's `lean_mark_persistent` row) fails at the child, whose open
record is one (`DelRun.pendRel_pos`). -/
theorem DelRun.blocksPersistent {g : GState} {i t w : Nat} {r : DelRun} {M : List Nat}
    (hr : g.dels[i]? = some r) (hrel : r.rel = some (t, w)) (hz : ∀ c ∈ M, g.pendRel c = 0) :
    w ∉ M := fun hm => by
  have := hz w hm
  have := DelRun.pendRel_pos hr hrel
  omega

/-- **A marking marks no shared object with a release in flight**:
`lean_mark_mt` marks unshared objects alone (`MarkSet isUnshared`), and
`lean_mark_persistent` none with a release in flight (its quiescence
premise, `DelRun.blocksPersistent`'s argument). -/
theorem EnvMark.not_mem_of_pendRel {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') {w : Nat} (hpos : 0 < s.pendRel w)
    (hu : ∀ o, s.V.heap w = some o → isUnshared o.1.rc = false) : w ∉ M := by
  intro hm
  cases h with
  | markMt _ _ _ _ hM _ =>
    obtain ⟨o, ho, hu'⟩ := (hM.sound w hm).live
    rw [hu o ho] at hu'; cases hu'
  | markPersistent _ _ _ _ _ hz =>
    have := hz w hm
    omega

/-- **A step keeping a shared count shared and negative keeps it in band**
(`GState.MtBand`), the object allocated after it. -/
theorem GState.MtBand.of_fwd {g g' : GState} {w : Nat} (hb : g.MtBand w)
    (hsome : (g'.V.heap w).isSome)
    (hstep : ∀ o o', g.V.heap w = some o → g'.V.heap w = some o' → isUnshared o.1.rc = false →
      o.1.rc < 0 → isUnshared o'.1.rc = false ∧ o'.1.rc < 0) : g'.MtBand w := by
  obtain ⟨o, ho, h1, h2⟩ := hb
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hu', hn'⟩ := hstep o o' ho ho' (isUnshared_eq_false_iff.mpr ⟨h1, by omega⟩) h2
  exact ⟨o', ho', (isUnshared_eq_false_iff.mp hu').1, hn'⟩

/-- **The static half**: a step keeping the call's run (at the cursor
`i'` after it), the bodies of what is being deleted, and the band of
what has a release in flight, keeps the invariant. The parent is being
deleted (`DelShape.active_mem`); after the step its slot's edge to the
child is still owning (`DelShape.owning`), so the child is allocated
(`GState.Inv.owning_live`). -/
theorem RecordOKAt.keep {tid i i' : Nat} {g g' : GState} {r : DelRun} (hok : RecordOKAt tid i g)
    (hsh : g.DelShape) (hinv' : g'.Inv) (hsh' : g'.DelShape) (hr : g.dels[i]? = some r)
    (hr' : g'.dels[i']? = some r)
    (hbody : ∀ b ∈ g.D, ∀ o o', g.V.heap b = some o → g'.V.heap b = some o' → o'.2 = o.2)
    (hband : ∀ w, 0 < g.pendRel w → g.MtBand w → (g'.V.heap w).isSome → g'.MtBand w) :
    RecordOKAt tid i' g' := by
  intro r₁ hr₁ t w hrel
  rw [hr'] at hr₁; cases hr₁
  obtain ⟨ht, b, k, ob, ha, hb, hw, hbw⟩ := hok r hr t w hrel
  obtain ⟨ob', hb', -, -⟩ := hsh'.active r (List.mem_of_getElem? hr') b k ha
  have e := hbody b (hsh.active_mem hr ha) ob ob' hb hb'
  have hw' : (delRefs ob'.2)[k]? = some w := by rw [e]; exact hw
  obtain ⟨ow', hwo'⟩ := hinv'.owning_live hb' (hsh'.owning hr' ha hb' hw')
  exact ⟨ht, b, k, ob', ha, hb', hw',
    hband w (DelRun.pendRel_pos hr hrel) hbw (by rw [hwo']; rfl)⟩

/-- `RecordOKAt` reads only the deletion list and the heap. -/
theorem RecordOKAt.congr {tid i : Nat} {g g' : GState} (hd : g'.dels = g.dels) (hV : g'.V = g.V)
    (h : RecordOKAt tid i g) : RecordOKAt tid i g' := by
  unfold RecordOKAt GState.MtBand at h ⊢
  rw [hd, hV]
  exact h

/-! ## Another thread's step -/

section Env

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}

/-- **Another thread's step keeps the bodies of what is being deleted**
(the bodies half of `EnvStepP.shape`'s proof): a deletion's step only
moves counts and frees; a primitive, a marking and a failed marking's
cleanup move counts alone; an assumed step changes only what another
thread holds; a write, a slot action and an update are off the deletion
list; a split marking and an operation in flight keep what is being
deleted. -/
theorem EnvStepP.body_D (h : EnvStepP A Ψ Q P hf c p s s') (hinv : s.Inv) {a : Nat} (ha : a ∈ s.D)
    {o o' : Obj} (ho : s.V.heap a = some o) (ho' : s'.V.heap a = some o') : o'.2 = o.2 := by
  cases h with
  | del h => exact h.body ho ho'
  | @update _ _ _ _ y o₁ o₁' h =>
    have hay : a ≠ y := fun e => h.notD (e ▸ ha)
    rw [h.heap_ne hay, ho] at ho'; cases ho'; rfl
  | alloc h =>
    rcases h.heap a with e | ⟨h0, -⟩ | ⟨-, -, e, -⟩
    · rw [e, ho] at ho'; cases ho'; rfl
    · rw [ho] at h0; cases h0
    · rw [e] at ho'; cases ho'
  | prim h =>
    obtain ⟨fresh, hmv⟩ := h.1.rcMove
    rw [(hmv.2.2 a o o' ho ho').1]
  | stale h =>
    obtain ⟨fresh, hmv⟩ := h.rcMove
    rw [(hmv.2.2 a o o' ho ho').1]
  | mark hm => exact hm.body ho ho'
  | assumed _ hx =>
    by_cases e : s'.V.heap a = s.V.heap a
    · rw [e, ho] at ho'; cases ho'; rfl
    · rcases hx a e with h0 | ⟨-, -, h1, -⟩
      · rw [ho] at h0; cases h0
      · have := hinv.1.held_deleting ha; omega
  | @write _ _ _ _ x ox b _ _ hxD _ _ hV =>
    have hax : a ≠ x := fun e => hxD (e ▸ ha)
    have : s'.V.heap a = s.V.heap a := by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hax
    rw [this, ho] at ho'; cases ho'; rfl
  | @slot _ _ _ _ y oy oy' _ _ hyD _ _ _ hV =>
    have hay : a ≠ y := fun e => hyD (e ▸ ha)
    have : s'.V.heap a = s.V.heap a := by
      rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h hay
    rw [this, ho] at ho'; cases ho'; rfl
  | walk h =>
    obtain ⟨N, hw⟩ := h.writes
    exact hw.body ho ho'
  | pending h => exact h.body_D ha ho ho'
  | cleanup h =>
    cases h with
    | spendLive _ _ _ h =>
      obtain ⟨fresh, hmv⟩ := h.1.rcMove
      rw [(hmv.2.2 a o o' ho ho').1]
    | spendDel _ _ _ h => exact h.body ho ho'
    | release _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; rfl
    | erase _ _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; rfl
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; rfl
    | spendCommit _ _ _ _ _ _ _ _ _ _ _ hup =>
      obtain ⟨o₀, h₀, e⟩ := hup.body_back ho'; rw [ho] at h₀; cases h₀; exact e
    | spendAbort _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; rfl

/-- **Another thread's step keeps a shared negative count negative, given
a release of it in flight** (`EnvStepP.shared_fwd`'s cases): an RC
primitive's, a stale adjustment's, a deletion's and a failed marking's
cleanup's moves keep a negative count negative (`MtMove`, `CountMove.neg`;
a cleanup's commit adds one below `-1`); a marking marks no shared object
with a release in flight (`EnvMark.not_mem_of_pendRel`), the one step that
could clear a negative count; an assumed step keeps every count; a write,
a slot action and a split marking keep a shared object's header; an
update writes an unshared entry alone; an allocator's step leaves an
entry or removes an unshared one; an operation in flight keeps a negative
count negative (`PendStep.neg_fwd`). -/
theorem EnvStepP.neg_rec (h : EnvStepP A Ψ Q P hf c p s s') {x : Nat} {o o' : Obj}
    (ho : s.V.heap x = some o) (ho' : s'.V.heap x = some o') (hn : o.1.rc < 0)
    (hu : isUnshared o.1.rc = false) (hpos : 0 < s.pendRel x) : o'.1.rc < 0 := by
  have hdel : ∀ {c : Nat → Nat}, DelStep A c s s' → o'.1.rc < 0 := fun hdl => by
    rcases hdl.heap x with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
    · rw [e, ho] at ho'; cases ho'; exact hn
    · rw [ho] at h₁; cases h₁; rw [h₂] at ho'; cases ho'
      exact (hdec.countMove.neg hn).1
    · rw [e] at ho'; cases ho'
  cases h with
  | prim hp => obtain ⟨fresh, hmv⟩ := hp.1.rcMove; exact ((hmv.2.2 x o o' ho ho').2 hn).1
  | stale hp => obtain ⟨fresh, hmv⟩ := hp.rcMove; exact ((hmv.2.2 x o o' ho ho').2 hn).1
  | mark hm =>
    rw [hm.heap_eq (hm.not_mem_of_pendRel hpos fun o₁ h₁ => by
      rw [ho] at h₁; cases h₁; exact hu), ho] at ho'
    cases ho'; exact hn
  | assumed _ _ _ _ _ _ _ _ _ _ _ _ hrc => rw [hrc x o o' ho ho']; exact hn
  | @write _ _ _ _ y oy b hy _ _ _ _ hV =>
    rw [hV] at ho'
    by_cases e : x = y
    · subst e; simp [LeanHeap.set] at ho'; rw [ho] at hy; cases hy; rw [← ho']; exact hn
    · simp [LeanHeap.set, e] at ho'; rw [ho] at ho'; cases ho'; exact hn
  | del hd _ _ _ _ => exact hdel hd
  | alloc ha =>
    rcases ha.heap x with e | ⟨hn', -⟩ | ⟨-, -, hn', -⟩
    · rw [e, ho] at ho'; cases ho'; exact hn
    · rw [ho] at hn'; cases hn'
    · rw [ho'] at hn'; cases hn'
  | @slot _ _ _ _ y oy oy' hy hact _ _ _ _ hV =>
    rw [hV] at ho'
    by_cases e : x = y
    · subst e; simp [LeanHeap.set] at ho'; rw [ho] at hy; cases hy; rw [← ho', hact.rc]; exact hn
    · simp [LeanHeap.set, e] at ho'; rw [ho] at ho'; cases ho'; exact hn
  | walk hw => rw [hw.shared_fwd ho hu] at ho'; cases ho'; exact hn
  | @update _ _ _ _ y oy oy' hup =>
    by_cases e : x = y
    · subst e; rw [hup.obj] at ho; cases ho; rw [hup.guard.unshared] at hu; cases hu
    · rw [hup.heap_ne e, ho] at ho'; cases ho'; exact hn
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp => obtain ⟨fresh, hmv⟩ := hp.1.rcMove; exact ((hmv.2.2 x o o' ho ho').2 hn).1
    | spendDel _ _ _ hdl => exact hdel hdl
    | release _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact hn
    | erase _ _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact hn
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact hn
    | @spendCommit _ _ _ a _ _ oa _ _ _ _ _ _ hoa hst hrc _ _ hup =>
      rw [hup.heap_apply hoa] at ho'
      by_cases e : x = a
      · subst e; rw [hoa] at ho; cases ho
        simp only [eq_self, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
        dsimp only; omega
      · simp only [e, ↓reduceIte] at ho'; rw [ho] at ho'; cases ho'; exact hn
    | spendAbort _ _ _ _ e => subst e; rw [ho] at ho'; cases ho'; exact hn
  | pending hp => exact hp.neg_fwd ho ho' hn

/-- **Another thread's `EnvStepP` step keeps the invariant**, at the
cursor after it (`RecordOKAt.keep`, `EnvStepP.body_D`, the band by
`EnvStepP.shared_fwd` and `EnvStepP.neg_rec`). -/
theorem EnvStepP.recordOKAt (h : EnvStepP A Ψ Q P hf c p s s') (hinv : s.Inv) (hsh : s.DelShape)
    (hinv' : s'.Inv) (hsh' : s'.DelShape) {tid i i' : Nat} {r : DelRun}
    (hr : s.dels[i]? = some r) (hr' : s'.dels[i']? = some r) (hok : RecordOKAt tid i s) :
    RecordOKAt tid i' s' :=
  hok.keep hsh hinv' hsh' hr hr' (fun _ hb _ _ ho ho' => h.body_D hinv hb ho ho')
    fun _ hpos hb hs => hb.of_fwd hs fun _ _ ho ho' hu hn =>
      ⟨h.shared_fwd ho ho' hu, h.neg_rec ho ho' hn hu hpos⟩

/-- **Another thread's step keeps the global invariant and the deletions'
shape** (through `EnvStepX.legacy`): an `EnvStepP` step's (`EnvStepP.inv`,
`EnvStepP.shape`), the same after a pending step changing the operations
in flight alone, which neither reads, or a writer's partial checked
landing's (`WriterLand.inv`; the deletion list, the objects being
deleted, their bodies and `stale` entries kept, `GState.DelShape.keep`). -/
theorem EnvStepX.invShape (h : EnvStepX A Ψ Q P hf c p s s') (hinv : s.Inv) (hsh : s.DelShape) :
    s'.Inv ∧ s'.DelShape := by
  rcases h.legacy with hP | ⟨s₂, t, a, hP, -, -, -, e, -⟩ | ⟨t, wr, a, k, -, hl⟩
  · exact ⟨hP.inv hinv hsh, hP.shape hinv hsh⟩
  · subst e
    have hi := hP.inv hinv hsh
    have hs := hP.shape hinv hsh
    exact ⟨hi, ⟨hs.perm, hs.active, hs.queued, hs.kind, hs.packed⟩⟩
  · obtain ⟨-, -, -, hD, -, hdels, -⟩ := hl.facts
    exact ⟨hl.inv, hsh.keep hinv hl.inv hD hdels
      (fun b _ o o' ho ho' => by
        obtain ⟨o₀, ho₀, e, -⟩ := hl.heap_back ho'
        rw [ho] at ho₀; cases ho₀; exact e)
      (fun b _ x => hl.stale b x)⟩

/-- **Another thread's step keeps the invariant**, at the cursor after it
(through `EnvStepX.legacy`): an `EnvStepP` step's (`EnvStepP.recordOKAt`),
the same after a pending step changing the operations in flight alone, or
a writer's partial checked landing's, which keeps bodies, keeps whether a
count is shared and only lowers counts (`WriterLand.heap_fwd`). -/
theorem EnvStepX.recordOKAt (h : EnvStepX A Ψ Q P hf c p s s') (hinv : s.Inv) (hsh : s.DelShape)
    (hinv' : s'.Inv) (hsh' : s'.DelShape) {tid i i' : Nat} {r : DelRun}
    (hr : s.dels[i]? = some r) (hr' : s'.dels[i']? = some r) (hok : RecordOKAt tid i s) :
    RecordOKAt tid i' s' := by
  rcases h.legacy with hP | ⟨s₂, t, a, hP, -, -, -, e, -⟩ | ⟨t, wr, a, k, -, hl⟩
  · exact hP.recordOKAt hinv hsh hinv' hsh' hr hr' hok
  · have hd : s'.dels = s₂.dels := by rw [e]
    have hV : s'.V = s₂.V := by rw [e]
    exact RecordOKAt.congr hd hV
      (hP.recordOKAt hinv hsh (hP.inv hinv hsh) (hP.shape hinv hsh) hr (by rw [← hd]; exact hr') hok)
  · refine hok.keep hsh hinv' hsh' hr hr' (fun b _ o o' ho ho' => ?_) fun w _ hb hs => ?_
    · obtain ⟨o₀, ho₀, e, -⟩ := hl.heap_back ho'
      rw [ho] at ho₀; cases ho₀; exact e
    · refine hb.of_fwd hs fun o o' ho ho' hu hn => ?_
      obtain ⟨o₁, h₁, -, -, hu₁, hle⟩ := hl.heap_fwd ho
      rw [ho'] at h₁; cases h₁
      exact ⟨by rw [hu₁]; exact hu, by omega⟩

end Env

/-! ## The call's own edges -/

/-- **The start pushes the call's run with no record open**, at `0`. -/
theorem OwnDelStart.recordOKAt {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) :
    (∃ r, s₁.g.dels[0]? = some r) ∧ RecordOKAt tid 0 s₁.g := by
  obtain ⟨_, _, _, _, hstep, _, _, _, _, _, _, _⟩ := h
  generalize single a = c₀ at hstep
  have hdl : s₁.g.dels = ⟨some (a, 0), [], none⟩ :: s.g.dels := by
    cases hstep with
    | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl _ => exact hdl
  have e : s₁.g.dels[0]? = some ⟨some (a, 0), [], none⟩ := by rw [hdl]; rfl
  exact ⟨⟨_, e⟩, RecordOKAt.of_rel_none e rfl⟩

/-- **A loop step of the call's run sets the invariant there**, from no
premise on the record before it: `check` opens the record on the active
slot's child, in band (its premises: the count it read is the current
one, `DelChildObs.eq`, in `(LEAN_RC_STICKY_DROP, 0)`; see `RecordOKAt`'s
caveat); every other arm leaves the run with no record open. -/
theorem OwnDelLoop.recordOKAt {tid i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) :
    (∃ r₁, s₁.g.dels[i]? = some r₁) ∧ RecordOKAt tid i s₁.g := by
  obtain ⟨hat, hby, hloop, hstep, -⟩ := h
  generalize (fun _ : Nat => (0 : Nat)) = c₀ at hstep
  have hset : ∀ {r : DelRun} (x : DelRun), s.g.dels[i]? = some r → s₁.g.dels = s.g.dels.set i x →
      s₁.g.dels[i]? = some x := by
    intro r x hr e; rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hr).1]
  have hnone : ∀ {r : DelRun} (x : DelRun), s.g.dels[i]? = some r → s₁.g.dels = s.g.dels.set i x →
      x.rel = none → (∃ r₁, s₁.g.dels[i]? = some r₁) ∧ RecordOKAt tid i s₁.g := fun x hr e hx =>
    ⟨⟨x, hset x hr e⟩, RecordOKAt.of_rel_none (hset x hr e) hx⟩
  cases hstep with
  | start => simp [DelAct.isLoop] at hloop
  | finish => simp [DelAct.isLoop] at hloop
  | @plainLive _ _ i' tid' b k w r' o ow hr ha _ ho hw _ hwo _ hgt hup _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    exact hnone _ hr hdl rfl
  | @finalST _ _ i' tid' b k w r' o ow hr ha _ ho hw _ hwo _ h1 _ _ _ _ _ _ hV _ _ _ hD _ hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    exact hnone _ hr hdl rfl
  | @skip _ _ i' tid' b k w r' o ow rc hr ha _ ho hw _ hwo _ _ hobs hrc hband hV _ _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    exact hnone _ hr hdl rfl
  | @check _ _ i' tid' b k w r' o ow rc hr ha _ ho hw _ hwo _ _ hobs hlo hhi _ _ hV _ _ _ hD hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    simp only [DelAct.tid] at hby; subst hby
    have er := hobs.eq hwo
    subst er
    refine ⟨⟨_, hset _ hr hdl⟩, ?_⟩
    intro r₁ hr₁ t w' hrel
    rw [hset _ hr hdl] at hr₁; cases hr₁
    simp only [Option.some.injEq, Prod.mk.injEq] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    have hs : Layout.rcStuckSt < Layout.rcStickyDrop := by decide
    exact ⟨rfl, b, k, o, ha, by rw [hV]; exact ho, hw, ⟨ow, by rw [hV]; exact hwo, by omega, hhi⟩⟩
  | @commit _ _ i' tid' b k w r' o ow hr ha hrel ho hw hwo hlo hhi _ _ hup _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    exact hnone _ hr hdl rfl
  | @finalMT _ _ i' tid' b k w r' o ow hr ha _ ho hw _ hwo _ h1 _ _ _ _ _ _ hV _ _ _ hD _ hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    exact hnone _ hr hdl rfl
  | @free _ _ i' tid' b k r' o hr ha _ ho hk _ _ _ hfree _ hD _ hdl _ =>
    simp only [DelAct.idx] at hat; subst hat
    exact hnone _ hr hdl rfl
  | @pop _ _ i' tid' t r' rest hr ha _ ht _ hV _ _ _ hD hdl _ _ =>
    simp only [DelAct.idx] at hat; subst hat
    exact hnone _ hr hdl rfl

/-- **A loop step keeps the global invariant and the deletions' shape**
(`DelStepAt.toDelStep`, `DelStep.inv`, `DelStep.shape`). -/
theorem OwnDelLoop.invShape {tid i : Nat} {act : DelAct} {s s₁ : RunState}
    (h : OwnDelLoop A tid i act s s₁) (hinv : s.g.Inv) (hsh : s.g.DelShape) :
    s₁.g.Inv ∧ s₁.g.DelShape := by
  obtain ⟨-, -, -, hstep, -⟩ := h
  exact ⟨hstep.toDelStep.inv hinv hsh, hstep.toDelStep.shape hinv hsh⟩

/-- **The start keeps the global invariant and the deletions' shape**. -/
theorem OwnDelStart.invShape {tid a : Nat} {c p : Nat → Nat} {s s₁ : RunState}
    (h : OwnDelStart A tid a c p s s₁) (hinv : s.g.Inv) (hsh : s.g.DelShape) :
    s₁.g.Inv ∧ s₁.g.DelShape := by
  obtain ⟨_, _, _, _, hstep, _, _, _, _, _, _, _⟩ := h
  exact ⟨hstep.toDelStep.inv hinv hsh, hstep.toDelStep.shape hinv hsh⟩

section Seq

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **The call's own edge keeps `RecordJ`**, given the global invariant
and the deletions' shape where the edge itself starts the deletion
(`RecordJ.own` asks them for any start from its pre-state). -/
theorem RecordJ.own_at {W : List Nat} {φ φ₁ : PhaseRD} {c p : Nat → Nat} {s s₁ : RunState}
    (step : OwnE_RD A Ψ Q₀ Q tid hf W φ c p s s₁ φ₁) (hJ : RecordJ tid φ s.g)
    (hstart : ∀ a, OwnDelStart A tid a c p s s₁ → s.g.Inv ∧ s.g.DelShape) :
    RecordJ tid φ₁ s₁.g := by
  intro a i e
  rcases step with ⟨ψ, ψ₁, -, rfl, -⟩ | ⟨b, rcT, t, -, rfl, hs⟩ |
      ⟨b, j, act, rfl, rfl, -, -, hl⟩ | ⟨b, j, -, rfl, -⟩
  · cases e
  · cases e
    obtain ⟨hinv, hsh⟩ := hstart _ hs
    obtain ⟨hinv₁, hsh₁⟩ := hs.invShape hinv hsh
    exact ⟨hinv₁, hsh₁, hs.recordOKAt⟩
  · cases e
    obtain ⟨hinv, hsh, -, -⟩ := hJ _ _ rfl
    obtain ⟨hinv₁, hsh₁⟩ := hl.invShape hinv hsh
    exact ⟨hinv₁, hsh₁, hl.recordOKAt⟩
  · cases e

/-- **The call's own edge keeps `RecordJ`**, given the global invariant
and the deletions' shape where it starts the deletion: a release phase's
edge stays off the deletion phase; the start establishes it
(`OwnDelStart.invShape`, `OwnDelStart.recordOKAt`); a loop step sets it
(`OwnDelLoop.invShape`, `OwnDelLoop.recordOKAt`); the exit leaves the
deletion phase. -/
theorem RecordJ.own {W : List Nat} {φ φ₁ : PhaseRD} {c p : Nat → Nat} {s s₁ : RunState}
    (step : OwnE_RD A Ψ Q₀ Q tid hf W φ c p s s₁ φ₁) (hJ : RecordJ tid φ s.g)
    (hstart : ∀ a c p u₁, OwnDelStart A tid a c p s u₁ → s.g.Inv ∧ s.g.DelShape) :
    RecordJ tid φ₁ s₁.g :=
  RecordJ.own_at step hJ fun a hs => hstart a c p s₁ hs

/-- **Another thread's edge keeps `RecordJ`**: at a release phase it stays
off the deletion phase; during the call's deletion its edit is not at the
call's run (`EnvE_RDAt`), the run moving to the cursor
(`DelsEdit.cursor_run`), and it keeps the global invariant, the
deletions' shape (`EnvStepX.invShape`) and the invariant
(`EnvStepX.recordOKAt`). -/
theorem RecordJ.env {W : List Nat} {φ φ₁ : PhaseRD} {c p : Nat → Nat} {s s₁ : RunState}
    (step : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s₁) (frame : EnvE_RD tid W φ c p s s₁ φ₁)
    (hJ : RecordJ tid φ s.g) : RecordJ tid φ₁ s₁.g := by
  intro a i e
  rcases frame with ⟨ψ, ψ₁, -, rfl, -⟩ | ⟨ed, b, j, j₁, rfl, rfl, -, hap, hc⟩
  · cases e
  · cases e
    obtain ⟨hinv, hsh, ⟨r, hr⟩, hok⟩ := hJ _ _ rfl
    have hr₁ := DelsEdit.cursor_run hr hap hc
    obtain ⟨hinv₁, hsh₁⟩ := step.step.invShape hinv hsh
    exact ⟨hinv₁, hsh₁, ⟨r, hr₁⟩, step.step.recordOKAt hinv hsh hinv₁ hsh₁ hr hr₁ hok⟩

/-- **The call's open child release along an interleaved run, at the
starts it takes** (DEL-INTERLEAVED; not trusted): along a `SeqRD` run,
`RecordJ` holds where the run ends, given it where the run starts and the
global invariant and the deletions' shape at the pre-state of each own
edge of the run that is a split start (`OwnDelStart`), the edge named by
its place in the trace. -/
theorem SeqRD.recordJ_at {W : List Nat} {φ φₑ : PhaseRD} {s : RunState} {tr : List RunStep}
    (h : SeqRD A Ψ Q₀ Q P tid hf W φ s tr φₑ) (hJ : RecordJ tid φ s.g)
    (hstart : ∀ (pre post : List RunStep) (a : Nat) (c p : Nat → Nat) (u₁ : RunState),
      tr = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnDelStart A tid a c p (RunStep.last s pre) u₁ →
      (RunStep.last s pre).g.Inv ∧ (RunStep.last s pre).g.DelShape) :
    RecordJ tid φₑ (RunStep.last s tr).g := by
  induction h with
  | done => exact hJ
  | @own W φ φ₁ φₑ c p s s₁ tr step _ _ _ _ ih =>
    exact ih (RecordJ.own_at step hJ fun a hs => hstart [] tr a c p s₁ rfl hs)
      fun pre post a c' p' u₁ e hs =>
        hstart (⟨true, c, p, s₁⟩ :: pre) post a c' p' u₁ (by rw [e, List.cons_append]) hs
  | @env W φ φ₁ φₑ c p s s₁ tr step frame _ ih =>
    exact ih (RecordJ.env step frame hJ)
      fun pre post a c' p' u₁ e hs =>
        hstart (⟨false, c, p, s₁⟩ :: pre) post a c' p' u₁ (by rw [e, List.cons_append]) hs

/-- A cut of a trace is one of its states. -/
theorem RunStep.last_mem_cuts (s : RunState) (pre rest : List RunStep) :
    RunStep.last s pre ∈ s :: (pre ++ rest).map RunStep.post := by
  induction pre generalizing s with
  | nil => exact List.mem_cons_self
  | cons st pre ih =>
    exact List.mem_cons_of_mem _ (ih st.post)

/-- **`SeqRD.recordJ`'s premise gives `SeqRD.recordJ_at`'s**: a premise at
every cut and every start from it covers the starts the run takes. -/
theorem SeqRD.recordJ_at_premise {s : RunState} {tr : List RunStep}
    (hstart : ∀ u ∈ s :: tr.map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape) :
    ∀ (pre post : List RunStep) (a : Nat) (c p : Nat → Nat) (u₁ : RunState),
      tr = pre ++ ⟨true, c, p, u₁⟩ :: post →
      OwnDelStart A tid a c p (RunStep.last s pre) u₁ →
      (RunStep.last s pre).g.Inv ∧ (RunStep.last s pre).g.DelShape := by
  intro pre post a c p u₁ e hs
  subst e
  exact hstart _ (RunStep.last_mem_cuts s pre _) a c p u₁ hs

/-- **The call's open child release along an interleaved run**
(DEL-RECORD-INV; not trusted): along a `SeqRD` run, `RecordJ` holds where
the run ends, given it where the run starts and the global invariant and
the deletions' shape at each cut of the run from which an `OwnDelStart`
can leave, whether or not the run takes it (`DisciplineS.inv`,
`DisciplineS.deletions` there; the cut invariant carries both at every
cut of a `SeqRD` run under `SeqRD.phase`'s premises, `PhaseCut`,
`SeqRD.phase_cut`, `LeanObjectModel/DelPhase.lean`). So at every cut of the call's deletion
`del a i` (a prefix of the run, `GRunS.SeqOn.append_iff`; from a release
phase, `SeqRD.recordJ_cut`), an open
release at its run is `RecordOKAt`'s, with its caveat: the band rests on
`check`'s read being the current count (RELAXRF-DROP). Proved through
the edge-local form (`SeqRD.recordJ_at`, `SeqRD.recordJ_at_premise`). -/
theorem SeqRD.recordJ {W : List Nat} {φ φₑ : PhaseRD} {s : RunState} {tr : List RunStep}
    (h : SeqRD A Ψ Q₀ Q P tid hf W φ s tr φₑ) (hJ : RecordJ tid φ s.g)
    (hstart : ∀ u ∈ s :: tr.map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape) :
    RecordJ tid φₑ (RunStep.last s tr).g :=
  h.recordJ_at hJ (SeqRD.recordJ_at_premise hstart)

/-- **`SeqRD.recordJ` from a release phase**: `RecordJ` holds there with
nothing asked. -/
theorem SeqRD.recordJ_base {W : List Nat} {ψ : PhaseR} {φₑ : PhaseRD} {s : RunState}
    {tr : List RunStep} (h : SeqRD A Ψ Q₀ Q P tid hf W (.base ψ) s tr φₑ)
    (hstart : ∀ u ∈ s :: tr.map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape) :
    RecordJ tid φₑ (RunStep.last s tr).g :=
  h.recordJ (fun _ _ e => by cases e) hstart

/-- **`SeqRD.recordJ_base` at every cut**: for a run from a release phase
split as `tr₁ ++ tr₂` (`GRunS.SeqOn.append_iff`), at some phase `φₘ` the
first part is a `SeqRD` run from the start and the second one from its
end, and under the start premise over the first part `RecordJ` holds at
the cut, at `φₘ`. -/
theorem SeqRD.recordJ_cut {W : List Nat} {ψ : PhaseR} {φₑ : PhaseRD} {s : RunState}
    {tr₁ tr₂ : List RunStep} (h : SeqRD A Ψ Q₀ Q P tid hf W (.base ψ) s (tr₁ ++ tr₂) φₑ)
    (hstart : ∀ u ∈ s :: tr₁.map RunStep.post, ∀ a c p u₁, OwnDelStart A tid a c p u u₁ →
      u.g.Inv ∧ u.g.DelShape) :
    ∃ φₘ, SeqRD A Ψ Q₀ Q P tid hf W (.base ψ) s tr₁ φₘ ∧
      SeqRD A Ψ Q₀ Q P tid hf (GRunS.endW W s tr₁) φₘ (RunStep.last s tr₁) tr₂ φₑ ∧
      RecordJ tid φₘ (RunStep.last s tr₁).g := by
  obtain ⟨φₘ, h₁, h₂⟩ := GRunS.SeqOn.append_iff.mp h
  exact ⟨φₘ, h₁, h₂, SeqRD.recordJ_base h₁ hstart⟩

end Seq

/-! ## What an open record excludes -/

/-- **No merged `scanAbort` at the call's run with its record open**: its
premise asks every count of the child to lie outside
`(LEAN_RC_STUCK_ST, 0)`, and the child is allocated in it. -/
theorem RecordOKAt.noAbort {tid i : Nat} {g : GState} (hok : RecordOKAt tid i g) {r : DelRun}
    (hr : g.dels[i]? = some r) {t w : Nat} (hrel : r.rel = some (t, w)) :
    ¬ ∀ ow, g.V.heap w = some ow → ¬ (Layout.rcStuckSt < ow.1.rc ∧ ow.1.rc < 0) := fun h => by
  obtain ⟨-, -, -, -, -, -, -, ow, hwo, h1, h2⟩ := hok r hr t w hrel
  exact h ow hwo ⟨h1, h2⟩

/-- **No merged `free` at the call's run with its record open**: `free`
asks the active slot to be the end, and the record's child is at it. -/
theorem RecordOKAt.noFreeOpen {tid i : Nat} {g : GState} (hok : RecordOKAt tid i g) {r : DelRun}
    (hr : g.dels[i]? = some r) {t w : Nat} (hrel : r.rel = some (t, w)) {b k : Nat} {o : Obj}
    (ha : r.active = some (b, k)) (ho : g.V.heap b = some o) : k ≠ (delRefs o.2).length := by
  obtain ⟨-, b', k', ob, ha', hb, hw, -⟩ := hok r hr t w hrel
  rw [ha] at ha'
  simp only [Option.some.injEq, Prod.mk.injEq] at ha'
  obtain ⟨rfl, rfl⟩ := ha'
  rw [ho] at hb; cases hb
  have := (List.getElem?_eq_some_iff.mp hw).1
  omega

/-- **No merged `pop` at the call's run with its record open**: `pop` asks
nothing active, and the record's parent is. -/
theorem RecordOKAt.noPopOpen {tid i : Nat} {g : GState} (hok : RecordOKAt tid i g) {r : DelRun}
    (hr : g.dels[i]? = some r) {t w : Nat} (hrel : r.rel = some (t, w)) : r.active ≠ none := by
  obtain ⟨-, b, k, -, ha, -⟩ := hok r hr t w hrel
  rw [ha]; nofun

/-- **No marking marks the child of an open record**: it is shared
(`RecordOKAt`'s band) with a release in flight (`DelRun.pendRel_pos`), so
`lean_mark_mt` does not mark it and `lean_mark_persistent`'s quiescence
premise excludes it (`EnvMark.not_mem_of_pendRel`). -/
theorem RecordOKAt.notMarked {tid i : Nat} {g : GState} (hok : RecordOKAt tid i g) {r : DelRun}
    (hr : g.dels[i]? = some r) {t w : Nat} (hrel : r.rel = some (t, w)) {M : List Nat}
    {V' : AllocView} {rd' : ByteReader} {L' : List InFlight} (hm : EnvMark A M g V' rd' L') :
    w ∉ M := by
  obtain ⟨-, -, -, -, -, -, -, ow, hwo, h1, h2⟩ := hok r hr t w hrel
  exact hm.not_mem_of_pendRel (DelRun.pendRel_pos hr hrel) fun o ho => by
    rw [hwo] at ho; cases ho; exact isUnshared_eq_false_iff.mpr ⟨h1, by omega⟩

/-- **The count the runtime's add finds with the record open** (for
DEL-INTERLEAVED): the `fetch_add` (object.cpp:349) finds the child's count
above `LEAN_RC_STUCK_ST` and below `-1`, the count `commit` asks, or at
`-1`, the count `finalMT` asks. A count condition only: that a labelled
landing exists there (their other premises, `DelKind` and the packed link
among them) is not claimed. -/
theorem RecordOKAt.addCount {tid i : Nat} {g : GState} (hok : RecordOKAt tid i g) {r : DelRun}
    (hr : g.dels[i]? = some r) {t w : Nat} (hrel : r.rel = some (t, w)) :
    ∃ ow, g.V.heap w = some ow ∧ Layout.rcStuckSt < ow.1.rc ∧ (ow.1.rc < -1 ∨ ow.1.rc = -1) := by
  obtain ⟨-, -, -, -, -, -, -, ow, hwo, h1, h2⟩ := hok r hr t w hrel
  exact ⟨ow, hwo, h1, by omega⟩

end LeanObjectModel
