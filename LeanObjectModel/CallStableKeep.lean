/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DisciplineS

/-!
# What the call reaches through fixed slots, kept by the other threads (OPSPLIT 3, part 2)

The call's direct check (`OwnStepS.check`) opens on an address the call
reaches through fixed slots (`CallStableReach`: owning edges of the
bodies' fixed slots, `ObjBody.fixed`, from the call's or its caller's
references or a persistent object off the deletion list). Its landing
(`OwnStepS.land`) asks that the call still reach the address
(`CallAccessible`). Between the two only other threads step
(`GRunS.Seq.own.seqCheck`, `OtherStepT.callChecks`). This file derives
that the premise holds at a direct landing: another thread's step from a
state of `DisciplineS` keeps what the call reaches through fixed slots
(`OtherStepT.callStableReach_keep`), so a run's environment-only prefix
keeps it (`GRunS.Seq.directCheck_keep`).

Why it holds. An edge out of a fixed slot of an object the call reaches
is lost only if another thread changes the object's body. A shared
object's body changes only by a slot write (`SlotWrite`: a ref's word,
which `fixed` drops, or a thunk's closure claimed, also dropped, or its
value published, which adds a slot) or a get window's exchange of a
ref's word (`EnvStepP.fixed_le_shared`), and it stays shared
(`EnvStepP.shared_fwd`). An unshared object's slots are all fixed, a ref's
word and a thunk's closure included: an unshared object the call
reaches is the call's thread's alone (`DisciplineS.threadLocal`): every
case of `OtherStepT.access` under which another thread may change it
contradicts the discipline (`OtherStepP.callAccessible_unshared`).

`OtherStepT`'s fields alone do not give this: another thread holding a
reference to a constructor the call also holds may copy a scalar over
the sole slot of a borrowed array that owns the call's target, taking
the displaced reference (`SlotAct.copy`), with `access`, `notHeld` and
`stores` all met. `DisciplineS.threadLocal` excludes that state
(tests/LeanObjectModelTests/CallStableKeep.lean).

The run lemma's seed, the fixed reach of each check of the call's in
flight at the run's entry, is its premise; it holds vacuously when none
is in flight (`GRunS.seed_of_none`), and just after a check is opened on
a fixed reach (`GRunS.seed_check`, `GRunS.seed_opened`).

The lemmas are proved; no definition is added.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ### Fixed slots -/

/-- A body's fixed slots are among its slots. -/
theorem ObjBody.fixed_count_le (b : ObjBody) (z : Nat) : b.fixed.refs.count z ≤ b.refs.count z := by
  unfold ObjBody.fixed
  split
  · rename_i size v w
    simp only [ObjBody.refs, List.filter_cons, List.filter_nil]
    by_cases hv : (!decide (IsScalar v) && v != 0) = true <;>
      by_cases hw : (!decide (IsScalar w) && w != 0) = true <;> simp [hv, hw, List.count_cons]
  · rename_i size w
    simp only [ObjBody.refs, List.filter_cons, List.filter_nil]
    by_cases hw : (!decide (IsScalar w) && w != 0) = true <;> simp [hw, List.count_cons]
  · exact Nat.le_refl _

theorem LeanHeap.fixed_eq_some {H : LeanHeap} {x : Nat} {o : Obj} (h : H x = some o) :
    H.fixed x = some (o.1, if isUnshared o.1.rc then o.2 else o.2.fixed) := by
  simp [LeanHeap.fixed, h]

theorem LeanHeap.fixed_some {H : LeanHeap} {x : Nat} {o' : Obj} (h : H.fixed x = some o') :
    ∃ o, H x = some o ∧ o' = (o.1, if isUnshared o.1.rc then o.2 else o.2.fixed) := by
  simp only [LeanHeap.fixed] at h
  cases e : H x with
  | none => rw [e] at h; cases h
  | some o => rw [e] at h; cases h; exact ⟨o, rfl, rfl⟩

/-- An object's fixed slots (`LeanHeap.fixed`) are among its slots. -/
theorem LeanHeap.fixed_count_le (o : Obj) (z : Nat) :
    (if isUnshared o.1.rc then o.2 else o.2.fixed).refs.count z ≤ o.2.refs.count z := by
  cases isUnshared o.1.rc
  · exact ObjBody.fixed_count_le o.2 z
  · exact Nat.le_refl _

/-- Owning reach through fixed slots is owning reach. -/
theorem OwnedReach.of_fixed {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} {x : Nat}
    (h : OwnedReach H.fixed L P roots x) : OwnedReach H L P roots x := by
  induction h with
  | root h => exact .root h
  | edge _ ho hlt hP ih =>
    obtain ⟨o, ho', rfl⟩ := LeanHeap.fixed_some ho
    exact .edge ih ho' (Nat.lt_of_lt_of_le hlt (LeanHeap.fixed_count_le _ _)) hP

/-- What the call reaches through fixed slots it reaches. -/
theorem CallStableReach.callAccessible {hf : Nat → Nat} {s : RunState} {a : Nat}
    (ha : CallStableReach hf s a) : CallAccessible hf s a :=
  OwnedReach.of_fixed ha

theorem OtherStableReach.otherAccessible {hf : Nat → Nat} {s : RunState} {a : Nat}
    (ha : OtherStableReach hf s a) : OtherAccessible hf s a :=
  OwnedReach.of_fixed ha

/-- A slot write loses no fixed slot: a ref's word and a thunk's closure
are not fixed, and a thunk's publication fills its value slot. -/
theorem SlotWrite.fixed_count_mono {b b' : ObjBody} (h : SlotWrite b b') (z : Nat) :
    b.fixed.refs.count z ≤ b'.fixed.refs.count z := by
  cases h with
  | ref => exact Nat.le_refl _
  | thunkClaim _ => exact Nat.le_refl _
  | thunkValue _ => simp [ObjBody.fixed, ObjBody.refs]

/-! ### Another thread's step on what the call reaches -/

section EnvSteps

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf c p : Nat → Nat}

/-- A marking keeps a persistent object: it rewrites unshared or
nonpersistent counts alone. -/
theorem EnvMark.persistent_fwd {M : List Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : EnvMark A M s V' rd' L') {r : Nat} {o : Obj}
    (ho : s.V.heap r = some o) (h0 : o.1.rc = 0) : V'.heap r = some o := by
  by_cases hr : r ∈ M
  · exfalso
    cases h with
    | markMt _ _ _ _ hM _ =>
      obtain ⟨o₁, ho₁, hu⟩ := (hM.sound r hr).live
      rw [ho] at ho₁; cases ho₁
      rw [h0] at hu; exact absurd hu (by decide)
    | markPersistent _ _ _ hM _ =>
      obtain ⟨o₁, ho₁, hu⟩ := (hM.sound r hr).live
      rw [ho] at ho₁; cases ho₁
      rw [h0] at hu; exact absurd hu (by decide)
  · rw [h.heap_eq hr]; exact ho

/-- **Another thread's step keeps a persistent object off the deletion
list**: allocated, persistent and off the list after it. No step writes
a persistent count (a count move leaves it, a marking marks no
persistent object, the guarded writes are of positive counts), frees an
object off the list (`DelStep.freed`), or puts a persistent object on it
(`DelStep.D_new`). -/
theorem EnvStepP.persistent_fwd {g g' : GState} (h : EnvStepP A Ψ Q P hf c p g g')
    (hsh : g.DelShape) {r : Nat} {o : Obj} (ho : g.V.heap r = some o) (h0 : o.1.rc = 0)
    (hrD : r ∉ g.D) : (∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0) ∧ r ∉ g'.D := by
  have hD : r ∉ g'.D := by
    rcases h.deleting with ⟨hD, -⟩ | hdl
    · rw [hD]; exact hrD
    · intro hr'
      obtain ⟨-, -, ⟨o₁, ho₁, hne⟩, -⟩ := hdl.D_new hsh hr' hrD
      rw [ho] at ho₁; cases ho₁; exact hne h0
  have hsame : g'.V.heap r = g.V.heap r → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
    fun e => ⟨o, by rw [e, ho], h0⟩
  have hdel : ∀ {c : Nat → Nat}, DelStep A c g g' → ∃ o', g'.V.heap r = some o' ∧ o'.1.rc = 0 :=
    fun hdl => by
      rcases hdl.heap r with e | ⟨o₁, rc', h₁, h₂, hdec⟩ | e
      · exact hsame e
      · rw [ho] at h₁; cases h₁
        rw [h0] at hdec
        exact ⟨_, h₂, hdec.zero⟩
      · exact absurd (hdl.freed hsh ho e) hrD
  have hun : ∀ {o₁ : Obj}, g.V.heap r = some o₁ → isUnshared o₁.1.rc = true → False :=
    fun h1 hu => by
      rw [ho] at h1; cases h1; rw [h0] at hu; exact absurd hu (by decide)
  refine ⟨?_, hD⟩
  cases h with
  | prim hp => obtain ⟨_, hmv⟩ := hp.1.rcMove; exact hsame (hmv.2.1 r o ho h0)
  | stale hp => obtain ⟨_, hmv⟩ := hp.rcMove; exact hsame (hmv.2.1 r o ho h0)
  | mark hm' => exact ⟨o, hm'.persistent_fwd ho h0, h0⟩
  | assumed _ _ _ _ _ _ _ _ _ hlive _ _ hrc =>
    obtain ⟨o', ho'⟩ := hlive r o ho
    exact ⟨o', ho', by rw [hrc r o o' ho ho']; exact h0⟩
  | @write _ _ _ _ x ox b hx _ _ _ _ hV =>
    rw [hV]
    by_cases e : r = x
    · subst e; rw [ho] at hx; cases hx
      exact ⟨(o.1, b), by simp [LeanHeap.set], h0⟩
    · exact ⟨o, by simp [LeanHeap.set, e, ho], h0⟩
  | del hdl => exact hdel hdl
  | alloc ha =>
    rcases ha.heap r with e | ⟨e, -⟩ | ⟨o₁, ho₁, -, hrc, -⟩
    · exact hsame e
    · rw [ho] at e; cases e
    · rw [ho] at ho₁; cases ho₁; omega
  | @slot _ _ _ _ y oy oy' hy _ _ _ _ hg hV =>
    by_cases e : r = y
    · subst e; exact (hun hy hg.unshared).elim
    · exact hsame (by rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h e)
  | walk hw => exact ⟨o, hw.persistent_fwd ho h0, h0⟩
  | @update _ _ _ _ y oy oy' hu _ =>
    by_cases e : r = y
    · subst e; exact (hun hu.obj hu.guard.unshared).elim
    · exact hsame (hu.heap_ne e)
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp => obtain ⟨_, hmv⟩ := hp.1.rcMove; exact hsame (hmv.2.1 r o ho h0)
    | spendDel _ _ _ hdl => exact hdel hdl
    | release _ _ _ _ e => exact hsame (by rw [e])
    | erase _ _ _ _ _ e => exact hsame (by rw [e])
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => exact hsame (by rw [e])
    | spendAbort _ _ _ _ e => exact hsame (by rw [e])
    | @spendCommit _ _ _ b _ _ ob _ _ _ _ _ _ hob _ hrc _ _ hup =>
      refine hsame ?_
      rw [hup.heap_apply hob]
      by_cases e : r = b
      · subst e; rw [hob] at ho; cases ho; omega
      · simp only [e, ↓reduceIte]
  | pending hp _ => exact hp.persistent_fwd ho h0

/-- **Another thread's step loses no fixed slot of a shared object**: only
a slot write (`SlotWrite.fixed_count_mono`) and a get window's exchange of
a ref's word change a shared body; the guarded writes (`EnvStepP.slot`,
`EnvStepP.update`, an assumed step's, a writer's store) are of unshared
objects. -/
theorem EnvStepP.fixed_le_shared {g g' : GState} (h : EnvStepP A Ψ Q P hf c p g g') {a : Nat}
    {o o' : Obj} (ho : g.V.heap a = some o) (ho' : g'.V.heap a = some o')
    (hu : isUnshared o.1.rc = false) (z : Nat) :
    o.2.fixed.refs.count z ≤ o'.2.fixed.refs.count z := by
  have hbody : o'.2 = o.2 → o.2.fixed.refs.count z ≤ o'.2.fixed.refs.count z :=
    fun e => Nat.le_of_eq (by rw [e])
  have hsame : g'.V.heap a = g.V.heap a → o.2.fixed.refs.count z ≤ o'.2.fixed.refs.count z :=
    fun e => by rw [e, ho] at ho'; cases ho'; exact Nat.le_refl _
  cases h with
  | prim hp =>
    obtain ⟨_, hmv⟩ := hp.1.rcMove
    exact hbody (by rw [(hmv.2.2 a o o' ho ho').1])
  | stale hp =>
    obtain ⟨_, hmv⟩ := hp.rcMove
    exact hbody (by rw [(hmv.2.2 a o o' ho ho').1])
  | mark hm' => exact hbody (hm'.body ho ho')
  | assumed _ hx =>
    by_cases e : g'.V.heap a = g.V.heap a
    · exact hsame e
    · rcases hx a e with h0 | ⟨⟨o₁, ho₁, h1⟩, -⟩
      · rw [ho] at h0; cases h0
      · rw [ho] at ho₁; cases ho₁; rw [h1] at hu; exact absurd hu (by decide)
  | @write _ _ _ _ x ox b hx hsw _ _ _ hV =>
    by_cases e : a = x
    · subst e; rw [hx] at ho; cases ho
      rw [hV] at ho'; simp only [LeanHeap.set, ite_true] at ho'; cases ho'
      exact hsw.fixed_count_mono z
    · exact hsame (by rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h e)
  | del hdl => exact hbody (hdl.body ho ho')
  | alloc ha =>
    rcases ha.heap a with e | ⟨e, -⟩ | ⟨-, -, e, -⟩
    · exact hsame e
    · rw [ho] at e; cases e
    · rw [e] at ho'; cases ho'
  | @slot _ _ _ _ y oy oy' hy _ _ _ _ hg hV =>
    by_cases e : a = y
    · subst e; rw [hy] at ho; cases ho; rw [hg.unshared] at hu; cases hu
    · exact hsame (by rw [hV]; exact ite_eq_right_iff.mpr fun h => absurd h e)
  | walk hw => exact hbody (hw.body_eq ho ho')
  | @update _ _ _ _ y oy oy' hu' _ =>
    by_cases e : a = y
    · subst e; rw [hu'.obj] at ho; cases ho; rw [hu'.guard.unshared] at hu; cases hu
    · exact hsame (hu'.heap_ne e)
  | cleanup hc => exact hbody (hc.body ho ho')
  | pending hp _ =>
    rcases hp.rcMove_or with hmv | ⟨w, hd', cap, xs, -, hx, hrc, hu'⟩ |
        ⟨x, hdx, size, v, v', hx, hx', -, hu', -⟩ | ⟨t₁, a₁, o₁, -, hx₁, -, -, hx₁', hu₁, -⟩
    · exact hbody (by rw [(hmv.2.2 a o o' ho ho').1])
    · by_cases e : a = w.dst
      · subst e; rw [hx] at ho; cases ho; simp [isUnshared, hrc] at hu
      · exact hsame (hu' a e)
    · by_cases e : a = x
      · subst e; rw [hx] at ho; cases ho; rw [hx'] at ho'; cases ho'; exact Nat.le_refl _
      · exact hsame (hu' a e)
    · by_cases e : a = a₁
      · subst e; rw [hx₁] at ho; cases ho; rw [hx₁'] at ho'; cases ho'; exact Nat.le_refl _
      · exact hsame (hu₁ a e)

end EnvSteps

section OtherSteps

variable {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}

/-- **Another thread's step leaves an unshared object the call reaches as
it is**, from a state of `DisciplineS` with the call's writers kept: the
discipline's `threadLocal` puts it beyond the other threads' reach
(`AccessibleS`, `DelAccess`), so of `OtherStepT.access`'s cases only a
marking's step on a reservation is left, and a reservation the call sees
is its own marking's (`DisciplineS.reserved`), which another thread's
step leaves alone (`OtherStepP.callFrameB`). -/
theorem OtherStepP.callAccessible_unshared {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    {W : List Nat} (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineS Q Pw hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    {x : Nat} {o : Obj} (hca : CallAccessible hf s x) (ho : s.g.V.heap x = some o)
    (hu : isUnshared o.1.rc = true) : s'.g.V.heap x = s.g.V.heap x := by
  have hX : ∀ q, s.g.callPark (· ∈ W) q ≤ s.g.pendHeld q := s.g.callPark_le_pendHeld W
  have htl := hd.threadLocal x o (.inl hca) ho hu
  refine Classical.byContradiction fun hne => ?_
  rcases h.access_heap x hne with h0 | hacc | ⟨-, hdacc⟩ | ⟨-, hr⟩ | ⟨-, hpr⟩ |
      ⟨hps, op, hop, hch, hx⟩
  · rw [ho] at h0; cases h0
  · exact htl.1 (hacc.accessibleX hX)
  · exact htl.2 hdacc
  · have hcr : s.g.CallReserved x := Classical.byContradiction fun hnc =>
      (hd.reserved x hr).1 hnc (CallAccessible.visible hca)
    exact hne (h.callFrameB hd.toB hcr).1
  · exact htl.1 (hpr.trans_roots fun r hr => .root (.inl (by
      have := hd.committed r; have := hX r; omega)))
  · exact htl.1 (h.hopX_callPark hd.toB hkeep hps op hop hch x hx)

/-- Another thread's step loses no fixed slot of an object the call
reaches: a shared one stays shared (`EnvStepP.shared_fwd`) and keeps its
fixed slots (`EnvStepP.fixed_le_shared`); an unshared one, all of whose
slots are fixed, it leaves as it is (`OtherStepP.callAccessible_unshared`). -/
theorem OtherStepP.fixed_le {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {W : List Nat}
    (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineS Q Pw hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    {x : Nat} {o o' : Obj} (hca : CallAccessible hf s x) (ho : s.g.V.heap x = some o)
    (ho' : s'.g.V.heap x = some o') (z : Nat) :
    (if isUnshared o.1.rc then o.2 else o.2.fixed).refs.count z ≤
      (if isUnshared o'.1.rc then o'.2 else o'.2.fixed).refs.count z := by
  cases hu : isUnshared o.1.rc
  · have hu' := h.step.shared_fwd ho ho' hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte]
    exact h.step.fixed_le_shared ho ho' hu z
  · rw [h.callAccessible_unshared hd hkeep hca ho hu, ho] at ho'; cases ho'
    simp only [hu, ↓reduceIte, Nat.le_refl]


/-- **Another thread's legacy step keeps what the call reaches through
fixed slots**, from a state of `DisciplineS` with the call's writers kept:
by induction on the reach, each object reached stays allocated and off
the deletion list, its fixed slots kept (`OtherStepP.fixed_le`) and its
`stale` entries kept (`OtherStep.staleRule`: the call sees it); the
call's references are kept (`OtherStep.mine_eq`) and a persistent root
stays one (`EnvStepP.persistent_fwd`). -/
theorem OtherStepP.callStableReach_keep {Pw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    {W : List Nat} (h : OtherStepP A Ψ Q Pw hf c p s s') (hd : DisciplineS Q Pw hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    {a : Nat} (ha : CallStableReach hf s a) : CallStableReach hf s' a := by
  have hd' := hd.otherStepB h hkeep
  have hG := hd.inv.1
  have hG' := hd'.inv.1
  have key : ∀ {x : Nat}, CallStableReach hf s x →
      x ∉ s.g.D ∧ (∃ o', s'.g.V.heap x = some o') ∧ CallStableReach hf s' x := by
    intro x hx
    induction hx with
    | @root r hr =>
      rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
      · have h1 : 1 ≤ s.g.held r := by have := hd.markHeld_le r; omega
        have h2 : 1 ≤ s'.g.held r := by
          have := hd'.markHeld_le r; rw [h.mine_eq] at this; omega
        exact ⟨(hG.held_live h1).1, (hG'.held_live h2).2, .root (.inl (by rw [h.mine_eq]; exact hr))⟩
      · obtain ⟨⟨o', ho', h0'⟩, hrD'⟩ := h.step.persistent_fwd hd.deletions ho h0 hrD
        exact ⟨hrD, ⟨o', ho'⟩, .root (.inr ⟨⟨o', ho', h0'⟩, hrD'⟩)⟩
    | @edge y x os hy hos hlt _ ih =>
      obtain ⟨o, ho, rfl⟩ := LeanHeap.fixed_some hos
      obtain ⟨hyD, ⟨o', ho'⟩, hy'⟩ := ih
      have hca := CallStableReach.callAccessible hy
      have hb := h.fixed_le hd hkeep hca ho ho' x
      have hs : s'.g.L.count (.stale y x) = s.g.L.count (.stale y x) :=
        Classical.byContradiction fun e =>
          (h.staleRule y x hyD (by rw [ho']; rfl) e).2 (CallAccessible.visible hca)
      have hle := LeanHeap.fixed_count_le o x
      have hle' := LeanHeap.fixed_count_le o' x
      simp only at hlt
      refine ⟨fun hxD => ?_, ?_, .edge hy' (LeanHeap.fixed_eq_some ho') (by simp only; omega) trivial⟩
      · have := (hG.unref (.inl hxD)).2.2 y o ho; omega
      · cases hx : s'.g.V.heap x with
        | none => have := (hG'.unref (.inr hx)).2.2 y o' ho'; omega
        | some ox => exact ⟨ox, rfl⟩
  exact (key ha).2.2

/-- Another thread's writer's partial checked landing keeps what the call
reaches through fixed slots: it keeps every body, `stale` entry,
persistent count and the deletion list. -/
theorem WriterLand.callStableReach_fwd {t : Nat} {w : EdgeWriter} {a k : Nat} {s s' : RunState}
    (h : WriterLand A t w a k s.g s'.g) (hm : s'.mine = s.mine) {x : Nat}
    (hx : CallStableReach hf s x) : CallStableReach hf s' x := by
  obtain ⟨-, -, -, hD, -⟩ := h.facts
  refine OwnedReach.frame (fun y o hy => ?_) (fun y z => h.stale y z) (fun r hr => ?_) hx
  · obtain ⟨o₀, ho₀, rfl⟩ := LeanHeap.fixed_some hy
    obtain ⟨o', ho', hb, -, hun, -⟩ := h.heap_fwd ho₀
    exact ⟨_, LeanHeap.fixed_eq_some ho', by simp [hb, hun]⟩
  · rcases hr with hr | ⟨⟨o, ho, h0⟩, hrD⟩
    · exact .inl (by rw [hm]; exact hr)
    · exact .inr ⟨h.persistent_fwd r o ho h0, by rw [hD]; exact hrD⟩

/-- **Another thread's step keeps what the call reaches through fixed
slots** (`CallStableReach`), from a state of `DisciplineS` at the call's
writers `W`: its legacy image's one or two `OtherStepP` steps
(`OtherStepT.legacy`, the call's writers kept: `OtherStepT.callWriters`;
the discipline after the first, `DisciplineS.otherStepP`), or another
thread's writer's partial checked landing. So the target of the call's
direct check stays the call's to land on (`OwnStepS.land`'s `access`). -/
theorem OtherStepT.callStableReach_keep {P : Nat → Prop} {tid : Nat} {W : List Nat} {c p : Nat → Nat}
    {s s' : RunState} (step : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s')
    (hd : DisciplineS Q P hf W s) {a : Nat} (ha : CallStableReach hf s a) :
    CallStableReach hf s' a := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => step.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases step.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', b, he⟩ | ⟨_t, _w, _b, _k, -, hl⟩
  · exact hP.callStableReach_keep hd hkeep ha
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) :=
      fun w => by rw [he, List.count_erase]; simp
    have hkeep₁ : ∀ w : EdgeWriter, w.dst ∈ W →
        s₂.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
      fun w hw => by rw [← hc w]; exact hkeep w hw
    -- the get records count the same at the erased check's two sides
    have hg : ∀ y (op : PendingOp), op.getWord? y ≠ none →
        s'.g.pend.count op = s₂.g.pend.count op := fun y op hop => by
      rw [he, List.count_erase]
      have : (PendingOp.staleCheck t' b == op) = false := by
        rw [beq_eq_false_iff_ne]; intro e; subst e; exact hop rfl
      simp [this]
    have hd₂ := (hd.otherStepP hP₁ hkeep₁ (hcw₂.trans step.callWin) fun y hy op hop => by
      rw [← hg y op hop]; exact step.callWinRec y hy op hop).2.1
    exact hP₂.callStableReach_keep hd₂ (fun w _ => hc w) (hP₁.callStableReach_keep hd hkeep₁ ha)
  · exact hl.callStableReach_fwd step.mine_eq ha

end OtherSteps

/-! ### From a check to its landing -/

section Runs

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **The environment-only prefix of a run keeps the call's checks and
their fixed reach** (`GRunS.Seq`): from a state of `DisciplineS` at the
run's index `W` whose checks of the call's in flight (`staleCheck tid`)
are each on an address the call reaches through fixed slots (the seed),
every state a prefix of the other threads' steps reaches has the same
checks of the call's (`OtherStepT.callChecks`), each still on such an
address (`OtherStepT.callStableReach_keep`; the discipline at each
state, `DisciplineS.otherStepT`). If the call's next own step is a direct
landing of one of them (`OwnStepS.land`), its `access` premise follows
(`CallStableReach.callAccessible`); that it is one, rather than a writer's
landing of the same record (`OwnStepS.writerLand`), is not proved here. -/
theorem GRunS.Seq.directCheck_keep {W : List Nat} {s : RunState} {tr pre tail : List RunStep}
    (run : GRunS.Seq A Ψ Q₀ Q P tid hf W s tr) (hd : DisciplineS Q P hf W s)
    (seed : ∀ a, .staleCheck tid a ∈ s.g.pend → CallStableReach hf s a)
    (htr : tr = pre ++ tail) (envOnly : ∀ st ∈ pre, st.own = false) :
    (∀ a, ((s :: pre.map RunStep.post).getLast (List.cons_ne_nil _ _)).g.pend.count
        (.staleCheck tid a) = s.g.pend.count (.staleCheck tid a)) ∧
      ∀ a, .staleCheck tid a ∈ ((s :: pre.map RunStep.post).getLast (List.cons_ne_nil _ _)).g.pend →
        CallStableReach hf ((s :: pre.map RunStep.post).getLast (List.cons_ne_nil _ _)) a := by
  induction pre generalizing W s tr with
  | nil => exact ⟨fun _ => rfl, seed⟩
  | cons st pre ih =>
    subst htr
    cases run with
    | own =>
      have := envOnly _ (List.mem_cons.mpr (.inl rfl))
      simp at this
    | @env _ _ _ _ s₁ _ step rest =>
      have hcnt := step.callChecks
      have seed₁ : ∀ a, .staleCheck tid a ∈ s₁.g.pend → CallStableReach hf s₁ a := fun a ha =>
        step.callStableReach_keep hd (seed a (List.count_pos_iff.mp (by
          rw [← hcnt a]; exact List.count_pos_iff.mpr ha)))
      obtain ⟨h1, h2⟩ := ih rest (hd.otherStepT step) seed₁ rfl
        (fun st' h' => envOnly st' (List.mem_cons_of_mem _ h'))
      simp only [List.map_cons, List.getLast_cons_cons]
      exact ⟨fun a => (h1 a).trans (hcnt a), h2⟩

/-- **The seed, with no check of the call's in flight**: vacuous (a fresh
call's entry). -/
theorem GRunS.seed_of_none {s : RunState} (h : ∀ a, .staleCheck tid a ∉ s.g.pend) :
    ∀ a, .staleCheck tid a ∈ s.g.pend → CallStableReach hf s a :=
  fun a ha => absurd ha (h a)

/-- Opening a check keeps what the call reaches through fixed slots: it
changes the operations in flight alone (`PendStepX.check_frame`). -/
theorem CallStableReach.check {c p : Nat → Nat} {s s' : RunState} {t a : Nat}
    (step : PendStepX A c p s.g s'.g) (rec : s'.g.pend = .staleCheck t a :: s.g.pend)
    (hm : s'.mine = s.mine) {x : Nat} (hx : CallStableReach hf s x) : CallStableReach hf s' x := by
  obtain ⟨hg, -⟩ := step.check_frame rec
  unfold CallStableReach
  rw [hg, hm]
  exact hx

/-- **The seed just after a check is opened** (`OwnStepS.check` on an
address the call reaches through fixed slots): the opened check's is its
`access`, and the checks in flight before it keep theirs
(`CallStableReach.check`). -/
theorem GRunS.seed_check {c p : Nat → Nat} {s s' : RunState} {a : Nat}
    (step : PendStepX A c p s.g s'.g) (rec : s'.g.pend = .staleCheck tid a :: s.g.pend)
    (hm : s'.mine = s.mine) (ha : CallStableReach hf s a)
    (seed : ∀ b, .staleCheck tid b ∈ s.g.pend → CallStableReach hf s b) :
    ∀ b, .staleCheck tid b ∈ s'.g.pend → CallStableReach hf s' b := fun b hb => by
  rw [rec] at hb
  rcases List.mem_cons.mp hb with e | hb
  · obtain ⟨-, rfl⟩ := PendingOp.staleCheck.inj e
    exact CallStableReach.check step rec hm ha
  · exact CallStableReach.check step rec hm (seed b hb)

/-- **The seed at a nonempty entry**: the state just after a fresh call
(no check of its in flight) opens a check on an address it reaches
through fixed slots (`GRunS.seed_of_none`, `GRunS.seed_check`). -/
theorem GRunS.seed_opened {c p : Nat → Nat} {s s' : RunState} {a : Nat}
    (step : PendStepX A c p s.g s'.g) (rec : s'.g.pend = .staleCheck tid a :: s.g.pend)
    (hm : s'.mine = s.mine) (ha : CallStableReach hf s a)
    (fresh : ∀ b, .staleCheck tid b ∉ s.g.pend) :
    ∀ b, .staleCheck tid b ∈ s'.g.pend → CallStableReach hf s' b :=
  GRunS.seed_check step rec hm ha (GRunS.seed_of_none fresh)

end Runs

end LeanObjectModel
