/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnApply
public import LeanObjectModel.OwnedFootprint
public import LeanObjectModel.Force
public import LeanObjectModel.BigTempHolders

/-!
# Forcing a thunk as one run of the call's own steps (milestone 5)

`lean_thunk_get_own(t)` (lean.h:1751-1755) is `lean_thunk_get(t)` then
`lean_inc` of the result. `lean_thunk_get` reads a forced thunk's
`m_value` (`ThunkGet`, no step) and otherwise calls
`lean_thunk_get_core(t)` (v4.38.0-rc1, object.cpp:550-584), whose
single-threaded path (`ThunkForce`) is, in the runtime's order:
1. `m_closure` exchanged with null (`SlotStore.thunkClaim`, an in-place
   update of the thunk, `OwnStepM.update`: the closure's reference, the
   thunk's, now the call's);
2. `lean_apply_1(c, lean_box(0))`, which consumes `c`: its release (the
   exclusive free, or the fixed arguments' increments and the drop) and
   then the code, with other threads' steps anywhere
   (`ApplyAux.nestRun`, the code's run derived from its contract among
   other threads, `ILiftsAt.codeRunsAt`, for a code no other thread
   interferes with its sequential one, `CodeLiftsAt.iLiftsAt`);
3. `m_value` set to the result (`SlotStore.thunkValue`, an in-place
   update, the result's reference moving into the thunk), which is
   returned borrowed.
`ThunkForce` already states these in this order; it is unchanged. The
closure is dropped or released inside `lean_apply_1`, before the code,
not after the store.

The thunk is lent by the caller, as `GRun.callMut` lends an object: it
is in the caller's protected objects `Q` (single-threaded, so private to
the call's thread: `Discipline.owned`), held by the caller's frame
(`lean_thunk_get` borrows it), and outside the protected objects of the
call's own steps (`fun a => Q a ∧ a ≠ t`), which update it. The
closure's application runs with the thunk protected (its code does not
touch it), so the thunk's count and body at the code's end are derived
(`Rely`; its count unshared, `GRun.unshared_kept`), not asked. The
thunk is unshared: at a positive count, or at one overflowed from a
single-threaded count (at or below `LEAN_RC_STUCK_ST`, which
`is_unshared` counts as one thread's, so no `mark_mt`). The shared path
(a thunk with a multi-threaded, sticky or persistent count: the atomic
exchange, the result's `mark_mt`, and waiting for another thread's
`m_value`) is outside this.

- `ThunkForce.ownRun`: the forcing of an unforced thunk as one run;
- `ThunkGetAny.ownRun`, `ThunkGetOwn.ownRun`: `lean_thunk_get` and
  `lean_thunk_get_own` on either kind, a forced thunk's read being no
  step, and the increment of a heap result one `lean_inc_ref`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- An object the call or its caller holds is visible, off the deletion
list, with no `stale` entry from it. -/
theorem Discipline.held_clean {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {t : Nat} (ht : 0 < s.mine t + hf t) :
    Visible hf s t ∧ (s.g.V.heap t).isSome ∧ t ∉ s.g.D ∧ ∀ z, s.g.L.count (.stale t z) = 0 := by
  have hv : Visible hf s t := .root (.inl ht)
  obtain ⟨hs, hD⟩ := Visible.live hd.inv.1 hd.held_ge hv
  refine ⟨hv, hs, hD, fun z => Nat.eq_zero_of_not_pos fun hp => ?_⟩
  rcases hd.staleSource t z hp with h | h
  · exact hD h
  · exact h hv

/-! ## The thunk's two writes -/

theorem thunk_refWord {size : Nat} {l : List Nat} {w : Nat} (hw : w ≠ 0) :
    (if (ObjBody.sealed .thunk size l).refWord w = true then single w else fun _ => 0) =
      argRefs [w] := by
  funext q
  rw [argRefs_singleton]
  have e : (ObjBody.sealed .thunk size l).refWord w = (!decide (IsScalar w) && w != 0) := rfl
  rw [e]
  by_cases hs : IsScalar w
  · simp [hs, resultRefs]
  · simp [hs, hw, resultRefs, single]

theorem thunk_refWord_zero {size : Nat} {l : List Nat} :
    (if (ObjBody.sealed .thunk size l).refWord 0 = true then single 0 else fun _ => 0) =
      fun _ => 0 := by
  simp [ObjBody.refWord]

/-- The state the exchange of `m_closure` with null leaves, from `σ`:
the thunk at `t` (header `hdr`, struct size `size`) with both slots
null, at the bytes `rd₁`, and the closure `c`'s reference, the thunk's
before, the call's. -/
def RunState.thunkClaim (σ : RunState) (t : Nat) (hdr : ObjHdr) (size c : Nat) (rd₁ : ByteReader) :
    RunState :=
  ⟨⟨σ.g.V.setThunk t hdr size 0 0, rd₁, fun q => σ.g.held q + argRefs [c] q, σ.g.L, σ.g.D,
      σ.g.dels, σ.g.raw, σ.g.resv, σ.g.marks, σ.g.pend⟩,
    fun q => σ.mine q + argRefs [c] q, σ.mineTok, σ.hfTok, σ.callWin⟩

/-- The state the store of `m_value` leaves, from `u`: the thunk at `t`
(header `hdr`, struct size `size`) forced to `r`, at the bytes `rd'`,
the result's reference, the call's before, the thunk's. -/
def RunState.thunkStore (u : RunState) (t : Nat) (hdr : ObjHdr) (size r : Nat) (rd' : ByteReader) :
    RunState :=
  ⟨⟨u.g.V.setThunk t hdr size r 0, rd', fun q => u.g.held q - argRefs [r] q, u.g.L, u.g.D,
      u.g.dels, u.g.raw, u.g.resv, u.g.marks, u.g.pend⟩,
    fun q => u.mine q - argRefs [r] q, u.mineTok, u.hfTok, u.callWin⟩

/-- **The exchange of `m_closure` with null** (`lean_thunk_get_core`'s
first write) as an own step: an in-place update of the thunk, lent by the
caller (protected, `Q t`, single-threaded, held by the caller's frame),
outside the protected objects of the call's own steps, the closure's
reference the call's. -/
theorem OwnStepM.thunkClaim {Q Qm : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat} {hdr : ObjHdr}
    {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (hQt : Q t)
    (hft : 1 ≤ hf t) (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz : WordAt rd₁ (t + 16) 0) (hidle : σ.g.CallIdle) :
    OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Qm hf (fun _ => 0) (argRefs [c]) σ (σ.thunkClaim t hdr size c rd₁) := by
  obtain ⟨-, -, hD, hst⟩ := hd.held_clean (t := t) (by omega)
  have hX : ¬ (t ∈ σ.g.D ∨ ¬ Visible hf σ t) := fun h => h.elim hD fun h => h (.root (.inl (by omega)))
  have hlaid := AllocView.LaidOff.clearThunkSlot hl hX ht hw hz
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  have hss := SlotStore.thunkClaim (size := size) hc
  have hact := UpdateAct.store (o := (hdr, .sealed .thunk size [0, c])) hss
  simp only at hact
  rw [thunk_refWord_zero, thunk_refWord hc] at hact
  have hpriv := hd.owned t _ hQt ht hpos
  have hu : UpdateStep A (fun a => Q a ∧ a ≠ t) (fun _ => 0) (argRefs [c]) σ.g
      (σ.thunkClaim t hdr size c rd₁).g t (hdr, .sealed .thunk size [0, c]) (hdr, .sealed .thunk size [0, 0]) :=
    { obj := ht, act := hact, guard := hpos, notQ := fun h => h.2 rfl, notD := hD, noStale := hst,
      consumed_le := fun _ => Nat.zero_le _,
      recv := .inl (by have := hd.held_ge t; show 0 < σ.g.held t; omega), view := rfl,
      held := (by funext q; simp [RunState.thunkClaim]), ledger := rfl, D := rfl, dels := rfl,
      raw := rfl, resv := rfl, marks := rfl, pend := rfl,
      writes := fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega),
      objAt := fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX,
      padded := fun _ objs sc h => (by cases h) }
  -- the claim empties no stable slot (`ObjBody.stable` nulls a thunk's closure slot), so it
  -- keeps what every level retains
  refine .update hu
    (.inr (.inl ⟨size, [0, c], .inr rfl, by omega⟩)) hpriv (fun _ => Nat.zero_le _)
    (by funext q; simp [RunState.thunkClaim]) rfl rfl hidle
    (hu.updateKeeps_of_keepQ (hd.pendWF.getWin_none ht hpos)
      fun _ hu => by simp [ObjBody.stable, ObjBody.refs] at hu)

/-- **The store of `m_value`** (`lean_thunk_get_core`'s second write) as
an own step: an in-place update of the lent thunk, both slots null, its
value set to the closure's result `r`, a non-null word whose reference
(if one) is the call's and passes to the thunk. -/
theorem OwnStepM.thunkValue {Q Qm : Nat → Prop} {hf : Nat → Nat} (u : RunState) {t : Nat} {hdr : ObjHdr}
    {size r : Nat} {rd' : ByteReader} (hd : Discipline Q hf u) (hl : u.Laid A hf) (hQt : Q t)
    (hft : 1 ≤ hf t) (ht : u.g.V.heap t = some (hdr, .sealed .thunk size [0, 0])) (hr0 : r ≠ 0)
    (hrw : r < addrSpace) (hpos : isUnshared hdr.rc = true) (hm : ∀ q, argRefs [r] q ≤ u.mine q)
    (hw : WritesOnly u.g.rd rd' (t + 8) 8) (hv : WordAt rd' (t + 8) r) (hidle : u.g.CallIdle) :
    OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Qm hf (argRefs [r]) (fun _ => 0) u (u.thunkStore t hdr size r rd') := by
  obtain ⟨-, -, hD, hst⟩ := hd.held_clean (t := t) (by omega)
  have hX : ¬ (t ∈ u.g.D ∨ ¬ Visible hf u t) := fun h => h.elim hD fun h => h (.root (.inl (by omega)))
  have hlaid := AllocView.LaidOff.setThunkValue hl hX ht hw hv hrw
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  have hss := SlotStore.thunkValue (size := size) hr0
  have hact := UpdateAct.store (o := (hdr, .sealed .thunk size [0, 0])) hss
  simp only at hact
  rw [thunk_refWord_zero, thunk_refWord hr0] at hact
  have hpriv := hd.owned t _ hQt ht hpos
  have hu : UpdateStep A (fun a => Q a ∧ a ≠ t) (argRefs [r]) (fun _ => 0) u.g
      (u.thunkStore t hdr size r rd').g t (hdr, .sealed .thunk size [0, 0]) (hdr, .sealed .thunk size [r, 0]) :=
    { obj := ht, act := hact, guard := hpos, notQ := fun h => h.2 rfl, notD := hD, noStale := hst,
      consumed_le := fun q => Nat.le_trans (hm q) (Nat.le_trans (Nat.le_add_right _ _) (hd.held_ge q)),
      recv := .inl (by have := hd.held_ge t; have := hm t; omega),
      view := rfl, held := (by funext q; simp [RunState.thunkStore]), ledger := rfl, D := rfl,
      dels := rfl, raw := rfl, resv := rfl, marks := rfl, pend := rfl,
      writes := fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega),
      objAt := fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX,
      padded := fun _ objs sc h => (by cases h) }
  -- the store fills an empty slot, emptying none, so it keeps what every level retains
  refine .update hu
    (.inr (.inl ⟨size, [0, 0], .inr rfl, by omega⟩)) hpriv hm
    (by funext q; simp [RunState.thunkStore]) rfl rfl hidle
    (hu.updateKeeps_of_keepQ (hd.pendWF.getWin_none ht hpos)
      fun _ hu => by simp [ObjBody.stable, ObjBody.refs] at hu)

/-! ## The thunk's two writes on a thunk borrowed from a field (REFST-BORROW-THUNK) -/

/-- What the call reaches is visible, live, off the deletion list, with
no `stale` slot, in the discipline. -/
theorem Discipline.reach_clean {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {t : Nat} (hr : CallAccessible hf s t) :
    Visible hf s t ∧ (s.g.V.heap t).isSome ∧ t ∉ s.g.D ∧ ∀ z, s.g.L.count (.stale t z) = 0 := by
  have hv : Visible hf s t := hr.visible
  obtain ⟨hs, hD⟩ := Visible.live hd.inv.1 hd.held_ge hv
  refine ⟨hv, hs, hD, fun z => Nat.eq_zero_of_not_pos fun hp => ?_⟩
  rcases hd.staleSource t z hp with h | h
  · exact hD h
  · exact h hv

/-- **The exchange of `m_closure` with null on a thunk borrowed from a
field** (`lean_thunk_get` of a projected field, `b_lean_obj_arg`): an
in-place update of an unshared thunk none of whose references the call
or its caller holds, to which an object the call reaches, other than the
thunk, has an owning edge (`OwnStepM.update`'s third `own` disjunct,
REFST-BORROW-THUNK), outside the protected objects `Q'` of the call's own
steps. `OwnStepM.thunkClaim` is the lent thunk's. -/
theorem OwnStepM.thunkClaimField {Q Q' Qm : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t z : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hnQ : ¬ Q' t) (hzt : z ≠ t) (hzr : CallAccessible hf σ z) (hze : σ.g.OwnsEdge z t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz : WordAt rd₁ (t + 16) 0) (hidle : σ.g.CallIdle) :
    OwnStepM A Ψ Q' Qm hf (fun _ => 0) (argRefs [c]) σ (σ.thunkClaim t hdr size c rd₁) := by
  have hreach : CallAccessible hf σ t := by
    obtain ⟨oz, hoz, hlt⟩ := hze
    exact .edge hzr hoz (by omega) trivial
  obtain ⟨hv, -, hD, hst⟩ := hd.reach_clean hreach
  have hX : ¬ (t ∈ σ.g.D ∨ ¬ Visible hf σ t) := fun h => h.elim hD fun h => h hv
  have hlaid := AllocView.LaidOff.clearThunkSlot hl hX ht hw hz
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  have hss := SlotStore.thunkClaim (size := size) hc
  have hact := UpdateAct.store (o := (hdr, .sealed .thunk size [0, c])) hss
  simp only at hact
  rw [thunk_refWord_zero, thunk_refWord hc] at hact
  have hpriv := hd.threadLocal t _ hreach ht hpos
  have hu : UpdateStep A Q' (fun _ => 0) (argRefs [c]) σ.g
      (σ.thunkClaim t hdr size c rd₁).g t (hdr, .sealed .thunk size [0, c]) (hdr, .sealed .thunk size [0, 0]) :=
    { obj := ht, act := hact, guard := hpos, notQ := hnQ, notD := hD, noStale := hst,
      consumed_le := fun _ => Nat.zero_le _,
      recv := .inr ⟨⟨size, [0, c], .inr rfl⟩, z, hzt, hze⟩, view := rfl,
      held := (by funext q; simp [RunState.thunkClaim]), ledger := rfl, D := rfl, dels := rfl,
      raw := rfl, resv := rfl, marks := rfl, pend := rfl,
      writes := fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega),
      objAt := fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX,
      padded := fun _ objs sc h => (by cases h) }
  refine .update hu
    (.inr (.inr ⟨⟨size, [0, c], .inr rfl⟩, z, hzt, hzr, hze⟩)) hpriv (fun _ => Nat.zero_le _)
    (by funext q; simp [RunState.thunkClaim]) rfl rfl hidle
    (hu.updateKeeps_of_keepQ (hd.pendWF.getWin_none ht hpos)
      fun _ hu => by simp [ObjBody.stable, ObjBody.refs] at hu)

/-- **The store of `m_value` into a thunk borrowed from a field**: as
`OwnStepM.thunkValue`, the thunk's authority an owning edge from an
object the call reaches, other than the thunk (REFST-BORROW-THUNK). The
stored result may be the call's reference to the thunk itself. -/
theorem OwnStepM.thunkValueField {Q Q' Qm : Nat → Prop} {hf : Nat → Nat} (u : RunState) {t z : Nat}
    {hdr : ObjHdr} {size r : Nat} {rd' : ByteReader} (hd : Discipline Q hf u) (hl : u.Laid A hf)
    (hnQ : ¬ Q' t) (hzt : z ≠ t) (hzr : CallAccessible hf u z) (hze : u.g.OwnsEdge z t)
    (ht : u.g.V.heap t = some (hdr, .sealed .thunk size [0, 0])) (hr0 : r ≠ 0)
    (hrw : r < addrSpace) (hpos : isUnshared hdr.rc = true) (hm : ∀ q, argRefs [r] q ≤ u.mine q)
    (hw : WritesOnly u.g.rd rd' (t + 8) 8) (hv : WordAt rd' (t + 8) r) (hidle : u.g.CallIdle) :
    OwnStepM A Ψ Q' Qm hf (argRefs [r]) (fun _ => 0) u (u.thunkStore t hdr size r rd') := by
  have hreach : CallAccessible hf u t := by
    obtain ⟨oz, hoz, hlt⟩ := hze
    exact .edge hzr hoz (by omega) trivial
  obtain ⟨hvis, -, hD, hst⟩ := hd.reach_clean hreach
  have hX : ¬ (t ∈ u.g.D ∨ ¬ Visible hf u t) := fun h => h.elim hD fun h => h hvis
  have hlaid := AllocView.LaidOff.setThunkValue hl hX ht hw hv hrw
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  have hss := SlotStore.thunkValue (size := size) hr0
  have hact := UpdateAct.store (o := (hdr, .sealed .thunk size [0, 0])) hss
  simp only at hact
  rw [thunk_refWord_zero, thunk_refWord hr0] at hact
  have hpriv := hd.threadLocal t _ hreach ht hpos
  have hu : UpdateStep A Q' (argRefs [r]) (fun _ => 0) u.g
      (u.thunkStore t hdr size r rd').g t (hdr, .sealed .thunk size [0, 0]) (hdr, .sealed .thunk size [r, 0]) :=
    { obj := ht, act := hact, guard := hpos, notQ := hnQ, notD := hD, noStale := hst,
      consumed_le := fun q => Nat.le_trans (hm q) (Nat.le_trans (Nat.le_add_right _ _) (hd.held_ge q)),
      recv := .inr ⟨⟨size, [0, 0], .inr rfl⟩, z, hzt, hze⟩,
      view := rfl, held := (by funext q; simp [RunState.thunkStore]), ledger := rfl, D := rfl,
      dels := rfl, raw := rfl, resv := rfl, marks := rfl, pend := rfl,
      writes := fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega),
      objAt := fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX,
      padded := fun _ objs sc h => (by cases h) }
  refine .update hu
    (.inr (.inr ⟨⟨size, [0, 0], .inr rfl⟩, z, hzt, hzr, hze⟩)) hpriv hm
    (by funext q; simp [RunState.thunkStore]) rfl rfl hidle
    (hu.updateKeeps_of_keepQ (hd.pendWF.getWin_none ht hpos)
      fun _ hu => by simp [ObjBody.stable, ObjBody.refs] at hu)

/-! ## An unshared protected object stays unshared -/

/-- **Another thread's step leaves an unshared object of `Q` as it is**,
from a state of the discipline: it is the call's thread's alone
(`Discipline.owned`), which another thread's step cannot change. -/
theorem OtherStep.unshared_eq {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {a : Nat} {o : Obj} (hq : Q a)
    (ho : s.g.V.heap a = some o) (hu : isUnshared o.1.rc = true) : s'.g.V.heap a = s.g.V.heap a := by
  refine Classical.byContradiction fun hne => ?_
  rcases h.access_heap a hne with h0 | hacc | ⟨-, hdacc⟩ | ⟨hms, -⟩ | ⟨-, hpr⟩ |
      ⟨-, op, hop, -, hpx⟩
  · rw [ho] at h0; cases h0
  · exact (hd.owned a o hq ho hu).1 hacc.accessible
  · exact (hd.owned a o hq ho hu).2 hdacc
  · exact hne (hms.heap_eq_of hq)
  · exact (hd.owned a o hq ho hu).1 (hpr.trans_roots fun r hr => .root (.inl (by
      have := hd.markHeld_le r; omega)))
  · exact (hd.owned a o hq ho hu).1 (hd.opAccessible hop hpx)

/-- **A run of the call's own steps among the other threads' keeps an
unshared object of `Q` unshared**, from a state of the discipline: the
call's own steps share nothing of `Q` (`NoNewShared`; its own marking
writes only what it reserves, none of `Q`), and the other threads'
leave it as it is (`OtherStep.unshared_eq`). -/
theorem GRun.unshared_kept {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') (hd : Discipline Q hf s) {a : Nat}
    (hq : Q a) : (∀ o, s.g.V.heap a = some o → isUnshared o.1.rc = true) →
      ∀ o', s'.g.V.heap a = some o' → isUnshared o'.1.rc = true := by
  induction h with
  | done => exact id
  | @own c p c' p' s s₁ s₂ hs _ ih =>
    intro hu
    obtain ⟨-, hd₁, -⟩ := hs.discipline hd
    refine ih hd₁ fun o₁ ho₁ => ?_
    cases e : isUnshared o₁.1.rc with
    | true => rfl
    | false =>
      rcases hs.facts_or hd.inv with hF | hw
      · obtain ⟨o, ho, h0⟩ := hF.noNewShared a o₁ ho₁ e
        rw [hu o ho] at h0; cases h0
      · -- a walk writes only what a marking reserves, none of `Q`
        rw [hw.step.heap_eq_of hq] at ho₁
        rw [hu o₁ ho₁] at e; cases e
  | @env c p c' p' s s₁ s₂ hs _ ih =>
    intro hu
    obtain ⟨-, hd₁, -⟩ := hs.discipline hd
    refine ih hd₁ fun o₁ ho₁ => ?_
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.present a hq)
    have hu₀ := hu o ho
    rw [hs.unshared_eq hd hq ho hu₀, ho] at ho₁
    cases ho₁; exact hu₀

/-! ## Forcing as one run -/

/-- **The domain of the forcing of the thunk `t` from the caller state
`σ`** (`ThunkForce.ownRun`): what neither the discipline nor the layout
gives, at the states where the steps run:
- at `σ`, for the unforced thunk with closure `c`: an unshared count
  (`Obj.UpdateGuard`: positive, or overflowed from a single-threaded
  count, at or below `LEAN_RC_STUCK_ST`); the exchange's rule for the
  protected objects of the call's own steps (`UpdateKeepQ`, which gives
  `OwnStepM.update`'s `keeps`, `UpdateStep.keeps_of_keepQ`,
  `RetPolicy.Keeps.updateKeeps`) asks
  nothing of the closure: its slot is not a stable one, which the
  discipline's retention never counts on, so the closure may capture a
  protected object, multi-threaded or not;
- at the state the exchange leaves (`RunState.thunkClaim`, at the
  exchange's bytes), the domain of `lean_apply_1(c, lean_box(0))`
  (`ApplyDom`, its code's contract among other threads there,
  `ILiftsAt`),
  the thunk protected;
- of each return of that application, a scalar result is a 64-bit word
  (a heap result's address is derived from the layout).
The thunk's state at the code's end (still both slots null, its count
unshared) is derived: the thunk is protected through the application,
and no step shares an unshared protected object (`GRun.unshared_kept`).

It is the run's domain beyond the contract's, not a call domain on its
own: `ThunkForce.ownRun` asks it beside a successful `ThunkForce`
outcome, which gives a non-null closure word and a successful
application of it to `lean_box(0)` (a tagged scalar there takes
`lean_apply_1`'s erased-function arm, returned after the argument's
drop, `ApplyDom`'s scalar arm). Alone it is met by states outside the
runtime's domain: an unforced thunk whose closure slot is null (which
the runtime would wait on) or holds a live non-closure, where `ApplyDom`
is vacuous. -/
def ForceDom (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs) (E : RuntimeEnv A)
    (σ : RunState) (t : Nat) : Prop :=
  ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
    isUnshared hdr.rc = true ∧
    ∀ rd₁, WritesOnly σ.g.rd rd₁ (t + 16) 8 → WordAt rd₁ (t + 16) 0 →
      ApplyDom A Ψ Q Q hf S E (fun _ _ => True) 2 (σ.thunkClaim t hdr size c rd₁) c [box 0] ∧
      ∀ r V₂ rd₂, Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)) →
        IsScalar r → r < addrSpace

/-- **The domain of the forcing of the thunk `t` from `σ`, its result's
word derived** (FORCE-WORD-BOUND): `ForceDom` without its last clause.
At `σ`, for the unforced thunk with closure `c`: an unshared count; at
the state the exchange leaves (`RunState.thunkClaim`, at the exchange's
bytes), the domain of `lean_apply_1(c, lean_box(0))` (`ApplyDom`, its
code's contract among other threads there). Whether the thunk is
protected is the theorems' premise, not this domain's
(`ThunkForce.ownRunW` asks `Q t`; the field and frame-lent forms,
`ThunkForce.ownRunFieldW` and `ThunkForce.ownRunLentW`, `¬ Q t`). A
scalar result's word is derived where the forcing runs
(`ThunkForce.ownRunW`): `ApplyAux.nestRunWord` gives the result `c` or
below `addrSpace`, and the layout bounds `c`, a field of the thunk
(`Discipline.thunk_closure_lt_held`). It is weaker than `ForceDom`
(`ForceDom.toW`), strictly on arbitrary states: a thunk whose closure
slot holds a scalar above the word, its closure slot's bytes already
reading 0 (so the exchange's write leaves the bytes as they are), meets
it and not `ForceDom` (`forceDom_not_of_W` in the tests). As `ForceDom`,
it is asked beside a successful outcome, not as a call domain on its
own. -/
def ForceDomW (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (σ : RunState) (t : Nat) : Prop :=
  ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
    isUnshared hdr.rc = true ∧
    ∀ rd₁, WritesOnly σ.g.rd rd₁ (t + 16) 8 → WordAt rd₁ (t + 16) 0 →
      ApplyDom A Ψ Q Q hf S E (fun _ _ => True) 2 (σ.thunkClaim t hdr size c rd₁) c [box 0]

/-- `ForceDom` gives `ForceDomW`: its clauses but the last. -/
theorem ForceDom.toW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {σ : RunState} {t : Nat} (h : ForceDom A Ψ Q hf S E σ t) : ForceDomW A Ψ Q hf S E σ t :=
  fun hdr size c ht => ⟨(h hdr size c ht).1, fun rd₁ hw hz => ((h hdr size c ht).2 rd₁ hw hz).1⟩

/-- `ForceDomW` binds its own unforced lookup (FORCE-W-DOMAIN): asked
under a further lookup of the same thunk, it is asked once, and the outer
lookup is redundant. This supplies the `hdom` of each `ThunkGetAny` `…W`
form from a `ForceDomW`: `ThunkGetAny.ownRunW`, `ThunkGetAny.ownRunFieldW`,
`ThunkGetAny.ownRunField_directW` and `ThunkGetAny.ownRunLentW`. -/
theorem ForceDomW.at_lookup {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {σ : RunState} {t : Nat} (h : ForceDomW A Ψ Q hf S E σ t) :
    ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) → ForceDomW A Ψ Q hf S E σ t :=
  fun _ _ _ _ => h

/-- The converse of `ForceDomW.at_lookup`: `ForceDomW` under a lookup of
the thunk is `ForceDomW`, so the `hdom` of `ThunkGetAny.ownRunW`,
`ThunkGetAny.ownRunFieldW`, `ThunkGetAny.ownRunField_directW` and
`ThunkGetAny.ownRunLentW` is `ForceDomW` itself. -/
theorem ForceDomW.of_lookup {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {σ : RunState} {t : Nat}
    (h : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) → ForceDomW A Ψ Q hf S E σ t) :
    ForceDomW A Ψ Q hf S E σ t :=
  fun hdr size c ht => h hdr size c ht hdr size c ht

/-- A thunk's closure word is a machine word where the state is laid
out, the thunk off the deletion list and visible: a field of an object
laid out (`ObjAt`'s well-formedness). -/
theorem RunState.Laid.thunk_closure_lt {hf : Nat → Nat} {σ : RunState} (hl : σ.Laid A hf) {t : Nat}
    {hdr : ObjHdr} {size v c : Nat} (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]))
    (hX : ¬ (t ∈ σ.g.D ∨ ¬ Visible hf σ t)) : c < addrSpace :=
  (hl.1.objAt ht hX).2.1.2.2.2.2.2.1 c (by simp [ObjBody.fields])

/-- A thunk the call reaches has a machine word for its closure, in the
discipline and laid out (`Discipline.reach_clean`). -/
theorem Discipline.thunk_closure_lt_reach {Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) {t : Nat} (hr : CallAccessible hf σ t) {hdr : ObjHdr}
    {size v c : Nat} (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c])) : c < addrSpace := by
  obtain ⟨hv, -, hD, -⟩ := hd.reach_clean hr
  exact hl.thunk_closure_lt ht fun h => h.elim hD fun hn => hn hv

/-- A thunk the call or its frame holds has a machine word for its
closure, in the discipline and laid out (`Discipline.held_clean`). -/
theorem Discipline.thunk_closure_lt_held {Q : Nat → Prop} {hf : Nat → Nat} {σ : RunState}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) {t : Nat} (hpos : 0 < σ.mine t + hf t) {hdr : ObjHdr}
    {size v c : Nat} (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c])) : c < addrSpace := by
  obtain ⟨hv, -, hD, -⟩ := hd.held_clean hpos
  exact hl.thunk_closure_lt ht fun h => h.elim hD fun hn => hn hv

/-- A held result's word is a non-null address of the profile; a scalar
one is not null. -/
theorem RunState.result_word {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} (hd : Discipline Q hf u)
    (hl : u.Laid A hf) {r : Nat} (hm : ∀ q, resultRefs r q ≤ u.mine q)
    (hsc : IsScalar r → r < addrSpace) : r ≠ 0 ∧ r < addrSpace := by
  by_cases hs : IsScalar r
  · refine ⟨fun e => ?_, hsc hs⟩
    subst e; simp [IsScalar] at hs
  · have h1 : 1 ≤ u.mine r := by have := hm r; simp [resultRefs, hs] at this; omega
    obtain ⟨hv, hsome, hD, -⟩ := hd.held_clean (t := r) (by omega)
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨⟨h0, -, htop⟩, h8⟩ := hl.1.ok ho
    have := A.top_le
    exact ⟨h0, by simp only [addrSpace]; omega⟩

/-- **The forcing of an unforced thunk as one run of the caller's, its
result's word derived** (FORCE-WORD-BOUND): `ThunkForce.ownRun` under
`ForceDomW`, the canonical form; `ThunkForce.ownRun` is its
compatibility form under `ForceDom`. The result is the closure word or
below `addrSpace` (`ApplyAux.nestRunWord`), the closure word a field of
the thunk (`Discipline.thunk_closure_lt_held`). -/
theorem ThunkForce.ownRunW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDomW A Ψ Q hf S E σ t)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hQt : Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  obtain ⟨hpos, hrest⟩ := hdom hdr size c ht
  have hAD := hrest rd₁ hw1 hz1
  have hcA : c < addrSpace := hd.thunk_closure_lt_held hl (by omega) ht
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  -- the claim
  have hs1 := OwnStepM.thunkClaim (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hQt hft ht hc0 hpos hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have hl₁ := hs1.laid (hd.mono hQ₀) hl
  have ht₁ := hs1.tokens hl htk
  -- the application, the thunk protected
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ (σ.thunkClaim t hdr size c rd₁).mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
    simp [RunState.thunkClaim, resultRefs, box_isScalar]
  obtain ⟨hrc, c₂, p₂, u, hrun, huV, hurd, hum, huhf, hui, -⟩ :=
    ApplyAux.nestRunWord (Ψ := Ψ) (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      (σ.thunkClaim t hdr size c rd₁) happ.2 hAD hd₁ hl₁ ht₁ hidle hargs
  replace hrun := hrun.of_above
  obtain ⟨hdu, -, -, -, hR⟩ := hrun.call (Ψ := Ψ) hd₁
  have hlu := hrun.laid (Ψ := Ψ) hd₁ hl₁
  have htu := hrun.tokens hd₁ hl₁ ht₁
  have hmu : ∀ q, u.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e] at this
    simp only [RunState.thunkClaim] at this
    omega
  have ht2' : u.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) := by rw [huV]; exact ht2
  have hpos₂ : isUnshared hdr₂.rc = true :=
    hrun.unshared_kept hd₁ hQt (fun o ho => by
      rw [show (σ.thunkClaim t hdr size c rd₁).g.V.heap t = _ from
        AllocView.setThunk_heap_self _ _ _ _ _ _] at ho
      cases ho; exact hpos) _ ht2'
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdu hlu (fun q => by rw [hmu q]; omega)
    (fun _ => hrc.elim (fun e => e ▸ hcA) id)
  -- the store
  have hs3 := OwnStepM.thunkValue (Ψ := Ψ) (A := A) (Qm := Q) u hdu hlu hQt hft ht2' hr0 hrw hpos₂
    (fun q => by rw [argRefs_singleton, hmu q]; omega) (by rw [hurd]; exact hw2) hv2 hui
  obtain ⟨-, hd₃, -, -⟩ := hs3.discipline_mut hQ₀ hM hdu
  refine ⟨_, _, _, .own hs1 ((hrun.mono (fun _ _ _ _ h => OwnStepM.mono hQ₀ h) (fun _ _ _ _ h => h)).append
    (.own hs3 (.done _))), by simp [RunState.thunkStore, huV], rfl, ?_, by simp [RunState.thunkStore, huhf, RunState.thunkClaim],
    hd₃, hs3.laid (hdu.mono hQ₀) hlu, hs3.tokens hlu htu, hui⟩
  funext q
  simp only [RunState.thunkStore, hmu q, argRefs_singleton]
  omega

/-- **The forcing of an unforced thunk as one run of the caller's**
(`lean_thunk_get_core`'s single-threaded path, `ThunkForce`): from a
laid-out state of the discipline with well-formed tokens, the thunk `t`
protected (`Q t`) and lent by the caller's frame (`1 ≤ hf t`), under
`ForceDom`, a forcing's return is the end of a run whose own steps
protect `Q` but the thunk (the thunk's claim and store are in-place
updates of it, `OwnStepM.thunkClaim`, `OwnStepM.thunkValue`) and whose other
threads' steps protect `Q`, in the runtime's order: the claim, the
application `lean_apply_1(c, lean_box(0))` (`ApplyAux.nestRun`: the
closure's release, then the code's run, nested, the thunk protected),
the store. It ends at the contract's view and bytes, the call holding
what it held (the result's reference the thunk's, the result returned
borrowed), in a laid-out state of the discipline with well-formed
tokens; `GRun.callMut` gives the run's frame and the thunk's
`InPlaceRun`. -/
theorem ThunkForce.ownRun {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDom A Ψ Q hf S E σ t)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hQt : Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle :=
  ThunkForce.ownRunW σ h hdom.toW hd hl htk hidle hQt hft

/-! ## The increment of `lean_thunk_get_own` -/

/-- **`lean_inc(w)` as an own step**, or none for a tagged scalar: from a
state of the global invariant, `w` off the deletion list, its count word
readable and apart, reached by the call, and no single-threaded
protected object, the increment `Inc` is a run of at most one own step
(`Prim.incRefN` of 1), the call holding one more reference to `w` (none
for a scalar) and the ledger gaining the increment's skip, if any. -/
theorem OwnStepM.incRun {Q Qm : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} (s : RunState) {w : Nat}
    {V' : AllocView} {rd' : ByteReader} (h : Inc w s.g.V s.g.rd (.ok (V', rd'))) (hinv : s.g.Inv)
    (hidle : s.g.CallIdle) (hwD : ¬ IsScalar w → w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧
      CallAccessible hf s w ∧ (Q w → ∀ o, s.g.V.heap w = some o → o.1.rc ≤ 0)) :
    ∃ (c p : Nat → Nat) (u : RunState), GRun (OwnStepM A Ψ Q Qm hf) env c p s u ∧ u.g.V = V' ∧
      u.g.rd = rd' ∧ (∀ q, u.mine q = s.mine q + resultRefs w q) ∧ u.mineTok = s.mineTok ∧
      u.hfTok = s.hfTok ∧ u.g.Inv ∧ u.g.CallIdle := by
  by_cases hs : IsScalar w
  · simp only [Inc, hs, ite_true] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, s, .done s, rfl, rfl, fun q => by simp [resultRefs, hs], rfl, rfl, hinv, hidle⟩
  simp only [Inc, hs, ite_false] at h
  obtain ⟨hD, hcw, hca, hacc, hQ⟩ := hwD hs
  obtain ⟨o, ho, hok, hrr, hbytes, hhdr, -⟩ := hcw
  have hinc : IncRefN w 1 s.g.V s.g.rd (.ok (V', rd')) := h
  obtain ⟨o', ho', hG⟩ := hinv.incRefN hD (fun o₁ h₁ => by rw [ho] at h₁; cases h₁; exact hrr) hinc
  rw [ho] at ho'; cases ho'
  obtain ⟨o₂, ho₂, hV', -, -⟩ := h
  rw [ho] at ho₂; cases ho₂
  let s₁ : RunState := ⟨⟨V', rd', fun q => s.g.held q + (if q = w then 1 else 0),
    s.g.L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc w), s.g.D, s.g.dels, s.g.raw,
    s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + (if q = w then 1 else 0), s.mineTok, s.hfTok, s.callWin⟩
  have hinv₁ : s₁.g.Inv := by simpa [GState.Inv] using hG
  have hst₁ : OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun q => if q = w then 1 else 0) s s₁ :=
    OwnPrimStep.ownStep ⟨⟨.incRefN hD ho hrr ⟨o, ho, hok, hrr, hbytes, hhdr, fun _ => hca⟩
        (fun _ _ _ => hca) (by decide) hinc, rfl, rfl, hinv₁, rfl, rfl, rfl, rfl, rfl⟩,
      fun x ox hq hx hpos => by
        by_cases e : x = w
        · subst e; rw [ho] at hx; cases hx; exact absurd (hQ hq o ho) (by omega)
        · show V'.heap x = _; rw [hV']; simp [LeanHeap.setRc, e],
      fun _ => Nat.zero_le _, rfl,
      fun _ x hx => by
        by_cases e : x = w
        · subst e; exact hacc
        · simp [e] at hx,
      rfl, rfl, hidle⟩
  refine ⟨_, _, s₁, .own hst₁ (.done _), rfl, rfl, fun q => ?_, rfl, rfl, hinv₁, hidle⟩
  simp only [s₁, resultRefs, hs, not_false_eq_true, and_true]

/-- **`lean_inc(w)` as one step of the call's, its count kept apart only
where the increment writes, what the call reaches, its owning edges and
the tokens kept** (FORCE-W-DOMAIN): `OwnStepM.incRun`'s run, under
`IncCountApart` (the count's word apart from the rest of the view only
when `incRefN` changes the count, as `Prim.incRefN` asks) in place of
`CountApart`. The increment changes only `w`'s count (a persistent one
stays so), adds only skipped-increment entries, leaves the raw and
reserved blocks and the pending ones as they are, and takes none of the
call's references (`CallAccessible.keep`, `GState.TokensOK.keep`). -/
theorem OwnStepM.incRunKeep {Q Qm : Nat → Prop} {hf : Nat → Nat}
    {env : (Nat → Nat) → (Nat → Nat) → RunState → RunState → Prop} (s : RunState) {w : Nat}
    {V' : AllocView} {rd' : ByteReader} (h : Inc w s.g.V s.g.rd (.ok (V', rd'))) (hinv : s.g.Inv)
    (hidle : s.g.CallIdle)
    (hwD : ¬ IsScalar w → w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ IncCountApart s.g.V w ∧
      CallAccessible hf s w ∧ (Q w → ∀ o, s.g.V.heap w = some o → o.1.rc ≤ 0)) :
    ∃ (c p : Nat → Nat) (u : RunState), GRun (OwnStepM A Ψ Q Qm hf) env c p s u ∧ u.g.V = V' ∧
      u.g.rd = rd' ∧ (∀ q, u.mine q = s.mine q + resultRefs w q) ∧ u.mineTok = s.mineTok ∧
      u.hfTok = s.hfTok ∧ u.g.Inv ∧ u.g.CallIdle ∧
      (∀ x, CallAccessible hf s x → CallAccessible hf u x) ∧
      (∀ y x, s.g.OwnsEdge y x → u.g.OwnsEdge y x) ∧ (s.g.TokensOK → u.g.TokensOK) := by
  by_cases hs : IsScalar w
  · simp only [Inc, hs, ite_true] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, s, .done s, rfl, rfl, fun q => by simp [resultRefs, hs], rfl, rfl, hinv, hidle,
      fun _ hx => hx, fun _ _ he => he, id⟩
  simp only [Inc, hs, ite_false] at h
  obtain ⟨hD, hcw, hca, hacc, hQ⟩ := hwD hs
  obtain ⟨o, ho, hok, hrr, hbytes, hhdr, hcap⟩ := hcw
  have hinc : IncRefN w 1 s.g.V s.g.rd (.ok (V', rd')) := h
  obtain ⟨o', ho', hG⟩ := hinv.incRefN hD (fun o₁ h₁ => by rw [ho] at h₁; cases h₁; exact hrr) hinc
  rw [ho] at ho'; cases ho'
  obtain ⟨o₂, ho₂, hV', -, -⟩ := h
  rw [ho] at ho₂; cases ho₂
  let s₁ : RunState := ⟨⟨V', rd', fun q => s.g.held q + (if q = w then 1 else 0),
    s.g.L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc w), s.g.D, s.g.dels, s.g.raw,
    s.g.resv, s.g.marks, s.g.pend⟩, fun q => s.mine q + (if q = w then 1 else 0), s.mineTok, s.hfTok, s.callWin⟩
  have hinv₁ : s₁.g.Inv := by simpa [GState.Inv] using hG
  have hst₁ : OwnStepM A Ψ Q Qm hf (fun _ => 0) (fun q => if q = w then 1 else 0) s s₁ :=
    OwnPrimStep.ownStep ⟨⟨.incRefN hD ho hrr ⟨o, ho, hok, hrr, hbytes, hhdr, hcap⟩
        hca (by decide) hinc, rfl, rfl, hinv₁, rfl, rfl, rfl, rfl, rfl⟩,
      fun x ox hq hx hpos => by
        by_cases e : x = w
        · subst e; rw [ho] at hx; cases hx; exact absurd (hQ hq o ho) (by omega)
        · show V'.heap x = _; rw [hV']; simp [LeanHeap.setRc, e],
      fun _ => Nat.zero_le _, rfl,
      fun _ x hx => by
        by_cases e : x = w
        · subst e; exact hacc
        · simp [e] at hx,
      rfl, rfl, hidle⟩
  have hH : ∀ y oy, s.g.V.heap y = some oy → ∃ o', s₁.g.V.heap y = some o' ∧ o'.2.refs = oy.2.refs ∧
      (oy.1.rc = 0 → o'.1.rc = 0) := by
    intro y oy hy
    by_cases e : y = w
    · subst e; rw [ho] at hy; cases hy
      refine ⟨({ o.1 with rc := incRefN o.1.rc 1 }, o.2), ?_, rfl, fun h0 => ?_⟩
      · show V'.heap y = _; rw [hV']; simp [LeanHeap.setRc, ho]
      · show incRefN o.1.rc 1 = 0; rw [h0, incRefN_zero]
    · exact ⟨oy, by show V'.heap y = _; rw [hV']; simp [LeanHeap.setRc, e, hy], rfl, id⟩
  have hL : ∀ y x, s₁.g.L.count (.stale y x) ≤ s.g.L.count (.stale y x) := by
    intro y x; simp [s₁, List.count_append, List.count_replicate]
  refine ⟨_, _, s₁, .own hst₁ (.done _), rfl, rfl, fun q => ?_, rfl, rfl, hinv₁, hidle,
    fun x hx => hx.keep hH hL (fun q => Nat.le_add_right (s.mine q) _) rfl, fun y x ⟨oy, hy, hlt⟩ => ?_,
    fun htk => htk.keep rfl rfl (by show V'.pending = _; rw [hV'])⟩
  · simp only [s₁, resultRefs, hs, not_false_eq_true, and_true]
  · obtain ⟨o', ho', hr, -⟩ := hH y oy hy
    refine ⟨o', ho', ?_⟩
    rw [hr]
    simpa [s₁, List.count_append, List.count_replicate] using hlt

/-- In the discipline and laid out, what an object the call or its
caller holds refers to through an edge is in an increment's domain but
for `Q`: off the deletion list, its count word readable and apart,
reached by the call. -/
theorem Discipline.incDomain_held {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) {t : Nat} (ht : 0 < s.mine t + hf t) {o : Obj}
    (ho : s.g.V.heap t = some o) {w : Nat} (hw : w ∈ o.2.refs) :
    w ∉ s.g.D ∧ CountWordAt A s.g.V s.g.rd w ∧ s.g.V.CountApart w ∧ CallAccessible hf s w := by
  obtain ⟨-, -, -, hst⟩ := hd.held_clean ht
  have hca : CallAccessible hf s w :=
    .edge (.root (.inl ht)) ho (by rw [hst w]; exact List.count_pos_iff.mpr hw) trivial
  obtain ⟨hs, hD⟩ := Visible.live hd.inv.1 hd.held_ge hca.visible
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨hD, AllocView.LaidOff.countWordAt hl how fun h => h.elim hD fun hn => hn hca.visible,
    AllocView.LaidOff.countApart hl how, hca⟩

/-! ## `lean_thunk_get` and `lean_thunk_get_own` -/

/-- **`lean_thunk_get(t)` as one run of the caller's, under
`ForceDomW`** (FORCE-WORD-BOUND): the canonical form of
`ThunkGetAny.ownRun`, the forcing `ThunkForce.ownRunW`. The forcing's
premises (`Q t`, the frame's loan `1 ≤ hf t`) are asked only of an
unforced thunk: the forced branch, a read with no step, uses neither. -/
theorem ThunkGetAny.ownRunW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDomW A Ψ Q hf S E σ t)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hQt : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → Q t)
    (hft : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle := by
  obtain ⟨hdr, size, v, c, ht, h⟩ := h
  by_cases hv : v = 0
  · subst hv
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    exact ThunkForce.ownRunW σ h (hdom hdr size c ht) hd hl htk hidle (hQt ⟨hdr, size, c, ht⟩)
      (hft ⟨hdr, size, c, ht⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨-, -, -, -, -, rfl, rfl⟩ := h
    exact ⟨_, _, σ, .done σ, rfl, rfl, rfl, rfl, hd, hl, htk, hidle⟩

/-- **`lean_thunk_get(t)` as one run of the caller's** (`ThunkGetAny`):
a forced thunk's value read, with no step; an unforced one's forcing
(`ThunkForce.ownRun`, under `ForceDom`). -/
theorem ThunkGetAny.ownRun {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDom A Ψ Q hf S E σ t)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hQt : Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle :=
  ThunkGetAny.ownRunW σ h (fun hdr size c ht => (hdom hdr size c ht).toW) hd hl htk hidle
    (fun _ => hQt) (fun _ => hft)

/-- **The domain of `lean_thunk_get_own(t)` from `σ`**
(`ThunkGetOwn.ownRun`): for an unforced thunk, the forcing's
(`ForceDom`) and, of each return of the closure's application, that the
result's increment is of no single-threaded object protected by the
call's own steps (`Q` but the thunk); for a forced thunk, the same of
its value at `σ`. Like `ForceDom`, it is asked beside a successful
outcome (`ThunkGetOwn`), not as a call domain on its own. -/
def ThunkGetOwnDom (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (σ : RunState) (t : Nat) : Prop :=
  ∀ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) →
    (v = 0 → ForceDom A Ψ Q hf S E σ t ∧
      ∀ rd₁, WritesOnly σ.g.rd rd₁ (t + 16) 8 → WordAt rd₁ (t + 16) 0 →
        ∀ r V₂ rd₂, Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)) →
          Q r → r ≠ t → ∀ o, V₂.heap r = some o → o.1.rc ≤ 0) ∧
    (v ≠ 0 → Q v → v ≠ t → ∀ o, σ.g.V.heap v = some o → o.1.rc ≤ 0)

/-- **The domain of `lean_thunk_get_own(t)` at its selected get, the
forcing's under `ForceDomW`** (FORCE-W-DOMAIN): at the selected
`lean_thunk_get`'s result `r` and view `Vget` (the state just before the
result's `lean_inc`), the forcing's domain (`ForceDomW`, itself asked
only of an unforced thunk at `t`), and, of a heap result, that it is not
at a positive count where protected by the increment's own step (`Qinc`:
`Q` but the thunk for `ThunkGetOwn.ownRunW`, `Q` for the field and
frame-lent forms; a count at or below zero, persistent, multi-threaded or
an overflowed single-threaded one, is admitted). Unlike `ThunkGetOwnDom`, it asks the result's clause
of the selected result alone, not of every return of the closure's
application, and not of a scalar result. Like `ThunkGetOwnDom`, it is
asked beside a successful outcome, not as a call domain on its own. -/
def ThunkGetOwnDomW (A : AddrProfile) (Ψ : RetPolicy) (Qinc Q : Nat → Prop) (hf : Nat → Nat)
    (S : CodeSpecs) (E : RuntimeEnv A) (σ : RunState) (t r : Nat) (Vget : AllocView) : Prop :=
  ForceDomW A Ψ Q hf S E σ t ∧
    (¬ IsScalar r → Qinc r → ∀ o, Vget.heap r = some o → o.1.rc ≤ 0)

/-- A forced thunk's `lean_thunk_get`: its value, the view and bytes as
they are. -/
theorem ThunkGetAny.cached {S : CodeSpecs} {E : RuntimeEnv A} {t r : Nat} {V Vget : AllocView}
    {rd rdget : ByteReader} (hget : ThunkGetAny S E t V rd (.ok (r, Vget, rdget))) {hdr : ObjHdr}
    {size v c : Nat} (ht : V.heap t = some (hdr, .sealed .thunk size [v, c])) (hv : v ≠ 0) :
    r = v ∧ Vget = V ∧ rdget = rd := by
  obtain ⟨hdr', size', v', c', ht', hif⟩ := hget
  rw [ht] at ht'; cases ht'
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
  obtain ⟨hdr'', size'', c'', ht'', hr0, rfl, rfl⟩ := hif
  rw [ht] at ht''; cases ht''
  exact ⟨rfl, rfl, rfl⟩

/-- `ThunkGetOwnDom` gives `ThunkGetOwnDomW` at a selected get, the
increment's protection `Q` but the thunk (`ThunkGetOwn.ownRunW`): the
forcing's domain by `ForceDom.toW`; of an unforced thunk, the merged
clause at the selected application's return, carried to the stored view
(`AllocView.setThunk_heap_ne`); of a forced one, the merged clause at
its value. -/
theorem ThunkGetOwnDom.toW_plain {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    {σ : RunState} {t r : Nat} {Vget : AllocView} {rdget : ByteReader}
    (hdom : ThunkGetOwnDom A Ψ Q hf S E σ t)
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, Vget, rdget))) :
    ThunkGetOwnDomW A Ψ (fun a => Q a ∧ a ≠ t) Q hf S E σ t r Vget := by
  refine ⟨ForceDomW.of_lookup fun hdr size c ht => ((hdom hdr size 0 c ht).1 rfl).1.toW,
    fun _ ⟨hq, hrt⟩ o ho => ?_⟩
  obtain ⟨hdr, size, v, c, ht, hif⟩ := hget
  by_cases hv : v = 0
  · subst hv
    have hF := (hdom hdr size 0 c ht).1 rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hif
    obtain ⟨hdr', size', c', ht', -, rd₂, hw₂, hz₂, V₂, rd₃, hdr₂, happ, -, hV₁, -, -⟩ := hif
    rw [ht] at ht'; cases ht'
    rw [hV₁, AllocView.setThunk_heap_ne _ _ _ _ _ hrt] at ho
    exact hF.2 rd₂ hw₂ hz₂ r V₂ rd₃ happ hq hrt o ho
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
    obtain ⟨hdr', size', c', ht', hr0, rfl, rfl⟩ := hif
    exact (hdom _ _ _ _ ht').2 hr0 hq hrt o ho

/-- `ThunkGetOwnDom` gives `ThunkGetOwnDomW` at a selected get, the
increment's protection `Q`, for an unprotected thunk (`¬ Q t`, the
field and frame-lent forms): `ThunkGetOwnDom.toW_plain`'s argument, the
result told from the thunk by its protection. -/
theorem ThunkGetOwnDom.toW_unprot {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} {σ : RunState} {t r : Nat} {Vget : AllocView} {rdget : ByteReader}
    (hdom : ThunkGetOwnDom A Ψ Q hf S E σ t)
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, Vget, rdget))) (htQ : ¬ Q t) :
    ThunkGetOwnDomW A Ψ Q Q hf S E σ t r Vget :=
  ⟨(hdom.toW_plain hget).1, fun hs hq o ho =>
    (hdom.toW_plain hget).2 hs ⟨hq, fun e => htQ (e ▸ hq)⟩ o ho⟩

/-- **`lean_thunk_get_own(t)` as one run of the caller's, under
`ThunkGetOwnDomW`** (FORCE-W-DOMAIN): the canonical form of
`ThunkGetOwn.ownRun`, at the selected get (`hget`) and increment
(`hinc`) of the outcome. The forcing's premises (the discipline, the
layout and well-formed tokens, `hforce`; `Q t`; the frame's loan
`1 ≤ hf t`) are asked only of an unforced thunk, whose forcing
(`ThunkForce.ownRunW`) is followed by the result's increment, its
domain derived through the stored thunk's edge
(`Discipline.incDomain_held`) and `ThunkGetOwnDomW`'s clause. A cached
read is the increment alone: its invariant (`hinv`) asked of a forced
thunk, and its result's own increment domain (`hcount`, with
`IncCountApart`, and the call's reach of the result, `hreach`) of a
forced thunk whose value is a heap object. `ThunkGetOwn.ownRun`
recovers its conclusion as it is: its discipline, layout and tokens
give `hforce` and `hinv`, and the frame's loan the result's domain
(`Discipline.incDomain_held`, `ThunkGetOwnDom.toW_plain`). -/
theorem ThunkGetOwn.ownRunW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {Vget V' : AllocView} {rdget rd' : ByteReader}
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, Vget, rdget)))
    (hinc : Inc r Vget rdget (.ok (V', rd')))
    (hdom : ThunkGetOwnDomW A Ψ (fun a => Q a ∧ a ≠ t) Q hf S E σ t r Vget)
    (hidle : σ.g.CallIdle)
    (hforce : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      Discipline Q hf σ ∧ σ.Laid A hf ∧ σ.g.TokensOK)
    (hinv : ThunkGetPre t σ.g.V → σ.g.Inv)
    (hcount : (∃ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) ∧ v ≠ 0 ∧
      ¬ IsScalar v) → r ∉ σ.g.D ∧ CountWordAt A σ.g.V σ.g.rd r ∧ IncCountApart σ.g.V r)
    (hreach : (∃ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) ∧ v ≠ 0 ∧
      ¬ IsScalar v) → CallAccessible hf σ r)
    (hQt : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → Q t)
    (hft : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ u.g.Inv ∧ u.g.CallIdle := by
  have hget' := hget
  obtain ⟨hdr, size, v, c, ht, hif⟩ := hget'
  by_cases hv : v = 0
  · subst hv
    have hu : ∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) := ⟨hdr, size, c, ht⟩
    obtain ⟨hd, hl, htk⟩ := hforce hu
    have h1 := hft hu
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hif
    obtain ⟨c₁, p₁, u, hrun, huV, hurd, hum, huhf, hdu, hlu, -, hui⟩ :=
      ThunkForce.ownRunW σ hif (hdom.1) hd hl htk hidle (hQt hu) h1
    -- the stored thunk refers to the result; its clause on `Q` is the domain's
    have hdomR : ¬ IsScalar r → r ∉ u.g.D ∧ CountWordAt A u.g.V u.g.rd r ∧ u.g.V.CountApart r ∧
        CallAccessible hf u r ∧ ((Q r ∧ r ≠ t) → ∀ o, u.g.V.heap r = some o → o.1.rc ≤ 0) := by
      intro hs
      obtain ⟨hdr', size', c', ht', -, rd₂, hw₂, hz₂, V₂, rd₃, hdr₂, happ, -, hV₁, -, -⟩ := hif
      rw [ht] at ht'; cases ht'
      have hr0 : r ≠ 0 := by
        have hinc' := hinc
        simp only [Inc, hs, ite_false] at hinc'
        obtain ⟨o, ho, -⟩ := hinc'
        rw [← huV] at ho
        exact (hlu.1.ok ho).1.1
      obtain ⟨k1, k2, k3, k4⟩ := hdu.incDomain_held hlu (t := t) (w := r) (by omega)
        (by rw [huV, hV₁]; exact AllocView.setThunk_heap_self _ _ _ _ _ _)
        (by simp [ObjBody.refs, hs, hr0])
      exact ⟨k1, k2, k3, k4, fun hq o ho => hdom.2 hs hq o (by rw [← huV]; exact ho)⟩
    obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, hwinv, hwi⟩ :=
      OwnStepM.incRun (Q := fun a => Q a ∧ a ≠ t) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) u
        (by rw [huV, hurd]; exact hinc) hdu.inv hui hdomR
    exact ⟨_, _, w, hrun.append hrun₂, hwV, hwrd, fun q => by rw [hwm, hum], by rw [hwhf, huhf],
      hwinv, hwi⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
    obtain ⟨hdr', size', c', ht', hr0, rfl, rfl⟩ := hif
    obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, hwinv, hwi, -, -, -⟩ :=
      OwnStepM.incRunKeep (Q := fun a => Q a ∧ a ≠ t) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) σ
        hinc (hinv ⟨hdr', size', r, c', ht', hr0⟩) hidle fun hs =>
          let ⟨k1, k2, k3⟩ := hcount ⟨hdr', size', r, c', ht', hr0, hs⟩
          ⟨k1, k2, k3, hreach ⟨hdr', size', r, c', ht', hr0, hs⟩, fun hq o ho => hdom.2 hs hq o ho⟩
    exact ⟨_, _, w, hrun₂, hwV, hwrd, hwm, hwhf, hwinv, hwi⟩

/-- **`lean_thunk_get_own(t)` as one run of the caller's**
(`ThunkGetOwn`, `Thunk.get`): `lean_thunk_get` (a forced thunk's read, or
the forcing, `ThunkGetAny.ownRun`), then the result's `lean_inc`
(`OwnStepM.incRun`: one `lean_inc_ref` of a heap result, reached through
the thunk's edge to it, its domain derived but for `ThunkGetOwnDom`'s
clause on `Q`; none for a scalar). The call ends holding what it held
and the returned reference. -/
theorem ThunkGetOwn.ownRun {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetOwn S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ThunkGetOwnDom A Ψ Q hf S E σ t)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hQt : Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ u.g.Inv ∧ u.g.CallIdle := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  have hcached : ∀ {hdr size v c}, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
      ¬ IsScalar v → r ∉ σ.g.D ∧ CountWordAt A σ.g.V σ.g.rd r ∧ σ.g.V.CountApart r ∧
        CallAccessible hf σ r := by
    intro hdr size v c ht hv hs
    obtain ⟨rfl, -, -⟩ := hget.cached ht hv
    exact hd.incDomain_held hl (t := t) (by omega) ht (by simp [ObjBody.refs, hs, hv])
  exact ThunkGetOwn.ownRunW σ hget hinc (hdom.toW_plain hget) hidle (fun _ => ⟨hd, hl, htk⟩)
    (fun _ => hd.inv)
    (fun ⟨_, _, _, _, ht, hv, hs⟩ =>
      let ⟨k1, k2, k3, _⟩ := hcached ht hv hs
      ⟨k1, k2, fun _ _ _ => k3⟩)
    (fun ⟨_, _, _, _, ht, hv, hs⟩ => (hcached ht hv hs).2.2.2) (fun _ => hQt) (fun _ => hft)

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.unshared_eq` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.unshared_eq : type_of% @OtherStep.unshared_eq := @OtherStep.unshared_eq

/-- `Discipline.held_clean` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.held_clean : type_of% @Discipline.held_clean := @Discipline.held_clean

/-- `Discipline.incDomain_held` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.incDomain_held : type_of% @Discipline.incDomain_held := @Discipline.incDomain_held

end LeanObjectModel
