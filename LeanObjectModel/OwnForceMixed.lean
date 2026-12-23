/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnForceShared

/-!
# Forcing a thunk shared during its forcing (milestone 5)

`lean_thunk_get_core(t)` (v4.38.0-rc1, object.cpp:550-584) decides
`mark_mt` on the result by re-reading `!is_unshared(t)` after the
application (object.cpp:569). A thunk unshared at its claim and shared
at its store takes a mixed path: the single-threaded claim
(`OwnStepM.thunkClaim`), then something the call does shares the thunk
(its own `lean_mark_mt` of an object reaching it, the frame's
reference to it parked, `OwnStepM.walk`), then the result's marking
and the shared-path store (`OwnStepM.thunkValueShared`).

- `ThunkForceShared.ShareWalk`: a run with the thunk protected, then
  the call's own walk reserving it, the thunk unprotected for exactly
  the walk's span;
- `ThunkForceShared.ShareWalk.protect`: at the walk's finish the thunk
  is shared, its body kept, and protected again (`Discipline.protect`,
  no separate ledger premise needed);
- `ThunkForceShared.MixedOutcome`: the mixed path's phases, as
  `ThunkForceShared.Outcome` takes the shared path's;
- `ThunkForceShared.mixedRunAt`, `ThunkForceShared.mixedRunApply`: the
  phases as one run, ending in the discipline
  (`ThunkForceShared.mixedRunApplyWith`: any continuation of the
  application, the marking given where it holds;
  `ThunkForceShared.mixedRunApplyPrivate`, `MarkPublish.lean`: the
  marking derived from the result's privacy);
- `ThunkForceShared.shareThenWin`: the call shares a lent unshared
  thunk itself, then forces it as the shared path's winner.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## Other threads' steps for fewer protected objects -/

/-- Another thread's step for the protected objects `Q'` is one for
fewer, `Q`: each rule asks less of an object outside the protected set. -/
theorem EnvStepP.mono {P : Nat → Prop} {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (hQ : ∀ x, Q x → Q' x) (h : EnvStepP A Ψ Q' P hf c p s s') : EnvStepP A Ψ Q P hf c p s s' := by
  cases h with
  | prim h => exact .prim h
  | stale h => exact .stale h
  | mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .mark h1 h2 h3 (fun x hx hq => h4 x hx (hQ x hq)) h5 h6 h7 h8 h9 h10 h11
  | assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    exact .assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
  | write h1 h2 h3 h4 h5 =>
    apply EnvStepP.write h1 h2 h3 (fun hq => h4 (hQ _ hq)) (h5.imp_right (Or.imp_right (RefSwapOK.mono
      fun P R hm => by
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact ⟨Q', List.mem_cons_self .., hQ⟩
        · exact ⟨P, .tail _ hm, fun _ h => h⟩))) <;> assumption
  | del => apply EnvStepP.del <;> assumption
  | alloc => apply EnvStepP.alloc <;> assumption
  | slot h1 h2 h3 h4 =>
    apply EnvStepP.slot h1 h2 h3 (fun hq => h4 (hQ _ hq)) <;> assumption
  | walk h => exact .walk (h.mono hQ)
  | update h hk =>
    refine .update (h.mono hQ) (hk.mono (Nat.le_refl _) fun P R hm => ?_)
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ⟨Q', List.mem_cons_self .., hQ⟩
    · exact ⟨P, .tail _ hm, fun _ h => h⟩
  | cleanup => apply EnvStepP.cleanup <;> assumption
  | pending h hq => exact .pending h fun x w b l hc hx => hq x w b l hc (hQ x hx)

/-- Another thread's step for the run index `P` is one for any larger
index `P'`: the index only relaxes the rules (a write of a protected
object, a pending get's window on one), so a larger one admits more. -/
theorem EnvStepP.monoP {P P' Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (hP : ∀ x, P x → P' x) (h : EnvStepP A Ψ Q P hf c p s s') : EnvStepP A Ψ Q P' hf c p s s' := by
  cases h with
  | prim h => exact .prim h
  | stale h => exact .stale h
  | mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .mark h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    exact .assumed a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
  | write h1 h2 h3 h4 h5 =>
    apply EnvStepP.write h1 h2 h3 (fun hq => hP _ (h4 hq)) h5 <;> assumption
  | del => apply EnvStepP.del <;> assumption
  | alloc => apply EnvStepP.alloc <;> assumption
  | slot h1 h2 h3 h4 => apply EnvStepP.slot h1 h2 h3 h4 <;> assumption
  | walk h => exact .walk h
  | update h hk => exact .update h hk
  | cleanup => apply EnvStepP.cleanup <;> assumption
  | pending h hq => exact .pending h fun x w b l hc hx => hP x (hq x w b l hc hx)

/-- The discipline at the run index `P` holds at any larger index. -/
theorem DisciplineP.monoP {P P' Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hP : ∀ x, P x → P' x) (hd : DisciplineP Q P hf s) : DisciplineP Q P' hf s :=
  { hd with winNotQ := fun x w b l hm hq => hP x (hd.winNotQ x w b l hm hq) }

/-- Another thread's step for the run index `P` is one for any larger index. -/
theorem OtherStepP.monoP {P P' Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hP : ∀ x, P x → P' x) (h : OtherStepP A Ψ Q P hf c p s s') : OtherStepP A Ψ Q P' hf c p s s' :=
  { h with step := h.step.monoP hP }

/-- `EnvStep.mono` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.mono {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (hQ : ∀ x, Q x → Q' x) (h : EnvStep A Ψ Q' hf c p s s') : EnvStep A Ψ Q hf c p s s' :=
  EnvStepP.mono (P := fun _ => False) hQ h

/-- **Another thread's step for the protected objects `Q'` is one for
fewer, `Q`.** -/
theorem OtherStep.mono {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hQ : ∀ x, Q x → Q' x) (h : OtherStep A Ψ Q' hf c p s s') : OtherStep A Ψ Q hf c p s s' :=
  { h with
    step := h.step.mono hQ
    access := fun x hx => (h.access x hx).imp_right (Or.imp_right (Or.imp_right
      (Or.imp_left fun h => ⟨h.1.mono hQ, h.2⟩)))
    reserved := fun x hx hc => (h.reserved x hx hc).imp_left (MarkSplit.mono hQ) }

/-! ## The ledger about one object across a walk -/

/-- No skipped increment and no undercounting reset about `x` (what
`Discipline.ledgerWF` gives of an object at a tracked count). -/
def LedgerClean (x : Nat) (L : List InFlight) : Prop :=
  L.count (.skippedInc x) = 0 ∧ ∀ d, .reset x d ∈ L → 0 ≤ d

/-- A split marking's step marks only unshared objects, each count then
changed (`markMtRc_ne_self`). -/
theorem MarkSplit.Writes.changes {Q : Nat → Prop} {s s' : GState} {N : List Nat}
    (h : MarkSplit.Writes A Q s s' N) {a : Nat} (ha : a ∈ N) : s'.V.heap a ≠ s.V.heap a := by
  obtain ⟨-, -, -, ⟨o, ho, hu, -⟩, -⟩ := h.2.1 a ha
  rw [h.2.2.1.1]
  simp only [LeanHeap.markRc, ha, ↓reduceIte, ho, Option.map_some, ne_eq, Option.some.injEq]
  intro e
  have := congrArg (fun o : Obj => o.1.rc) e
  exact markMtRc_ne_self hu this

/-- **Another thread's step adds no reset about an object whose heap
entry it keeps**: a reset is a marking's, which changes the count of
what it marks (`EnvMark.changes`, `MarkSplit.Writes.changes`). -/
theorem EnvStepP.reset_back_kept {P : Nat → Prop} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStepP A Ψ Q P hf c p s s') (hsh : s.DelShape) {a : Nat} (hk : s'.V.heap a = s.V.heap a)
    {d : Int} (hx : .reset a d ∈ s'.L) : .reset a d ∈ s.L := by
  cases h with
  | prim h => exact (h.1.ledger (R := fun _ => False)).reset (fun h => h) hx
  | stale h => exact h.ledger.1.reset (fun h => h) hx
  | mark hm => exact hm.ledger.1.reset (fun hR => hm.changes hR hk) hx
  | assumed _ _ _ _ _ h => rw [h] at hx; exact hx
  | write _ _ _ _ _ _ _ _ _ _ _ h => rw [h] at hx; exact hx
  | del h => exact (h.ledger hsh).1.reset (fun h => h) hx
  | alloc h => rw [h.kept.1] at hx; exact hx
  | update h => rw [h.ledger] at hx; exact hx
  | slot _ ha =>
    have := List.count_pos_iff.mpr hx
    rw [ha.count_other fun _ h => by cases h] at this
    exact List.count_pos_iff.mp this
  | walk h =>
    obtain ⟨N, hw⟩ := h.writes
    exact hw.ledger.1.reset (fun hN => hw.changes hN hk) hx
  | cleanup h =>
    cases h with
    | spendLive _ _ _ h => exact (h.1.ledger (R := fun _ => False)).reset (fun h => h) hx
    | spendDel _ _ _ h => exact (h.ledger hsh).1.reset (fun h => h) hx
    | release _ _ _ _ e => subst e; exact hx
    | erase _ _ _ _ _ e => subst e; exact hx
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; exact hx
    | spendCommit _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hx; exact hx
    | spendAbort _ _ _ _ e => subst e; exact hx
  | pending h => exact h.ledger.1.mem_back (InFlight.untouched_reset _ _) hx

/-- `EnvStep.reset_back_kept` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.reset_back_kept {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hsh : s.DelShape) {a : Nat} (hk : s'.V.heap a = s.V.heap a)
    {d : Int} (hx : .reset a d ∈ s'.L) : .reset a d ∈ s.L :=
  EnvStepP.reset_back_kept (P := fun _ => False) h hsh hk hx

/-- An object the call's walk reserves, between its start and its finish. -/
theorem MarkMtCall.Inv.callReserved {H₀ : LeanHeap} {w : Nat} {M : List Nat} {s : RunState}
    (h : MarkMtCall.Inv H₀ w M s) {x : Nat} (hx : x ∈ M) : s.g.CallReserved x := by
  obtain ⟨r, hc, -, hres, -⟩ := h
  have hr := List.mem_filter.mp (by rw [hc]; exact List.mem_singleton_self r)
  exact ⟨r, hr.1, by simpa using hr.2, by rw [hres]; exact hx⟩

/-- Between the walk's start and its finish, an object of its `MarkSet`
holds its count at the start or `markMtRc` of it. -/
theorem MarkMtCall.Inv.rc {H₀ : LeanHeap} {w : Nat} {M : List Nat} {s : RunState}
    (h : MarkMtCall.Inv H₀ w M s) {x : Nat} (hx : x ∈ M) {o₀ : Obj} (ho₀ : H₀ x = some o₀) :
    s.g.V.heap x = some o₀ ∨ s.g.V.heap x = some ({ o₀.1 with rc := markMtRc o₀.1.rc }, o₀.2) := by
  obtain ⟨r, -, -, -, -, -, -, -, hH⟩ := h
  rw [hH x hx]
  by_cases hd : x ∈ r.done
  · right; simp [LeanHeap.markRc, hd, ho₀]
  · left; simp [LeanHeap.markRc, hd, ho₀]

/-- **A walk step keeps the ledger clean about `x`** when `x`, if it is
unshared there, is at a count the marking does not reset: what the step
adds is the resets of what it marks (`markResetLedger`), each at an
unshared count it resets. -/
theorem MarkSplit.ledgerClean {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s') {x : Nat}
    (hnr : ∀ o, s.V.heap x = some o → isUnshared o.1.rc = true → markMtResets o.1.rc = false)
    (hok : LedgerClean x s.L) : LedgerClean x s'.L := by
  obtain ⟨N, hW⟩ := h.writes
  obtain ⟨S, -, hL⟩ := hW.2.2.2
  have hnot : ∀ y ∈ markResetLedger s.V.heap S s.held s.L N, ∀ d, y ≠ .reset x d := by
    intro y hy d e
    obtain ⟨c, hc, hany, -, e'⟩ := markResetLedger_mem hy
    rw [e] at e'
    cases e'
    obtain ⟨-, -, -, ⟨o, ho, hu, -⟩, -⟩ := hW.2.1 x hc
    rw [ho] at hany
    simp [hnr o ho hu] at hany
  refine ⟨?_, fun d hd => ?_⟩
  · rw [hL, List.count_append, hok.1, Nat.zero_add]
    refine List.count_eq_zero_of_not_mem fun hm => ?_
    obtain ⟨c, -, -, -, e⟩ := markResetLedger_mem hm
    cases e
  · rw [hL] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hok.2 d hd
    · exact absurd rfl (hnot _ hd d)

/-- Another thread's step keeps the ledger clean about an object the
call's walk reserves at a count above `LEAN_RC_STICKY_DROP`: it keeps
the object's heap entry (`OtherStep.callFrame`), so records no reset of
it (`EnvStep.reset_back_kept`), and records a skipped increment only at
a frozen count (`SkipsUntracked`). -/
theorem OtherStep.ledgerClean {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Ψ Q hf c p s s') (hd : Discipline Q hf s) {x : Nat} (hx : s.g.CallReserved x)
    (hrc : ∀ o, s.g.V.heap x = some o → Layout.rcStickyDrop < o.1.rc)
    (hok : LedgerClean x s.g.L) : LedgerClean x s'.g.L := by
  have hk := (h.callFrame hd hx).1
  obtain ⟨-, -, -, hsk⟩ := h.step.ledger hd.deletions
  refine ⟨Nat.eq_zero_of_not_pos fun hp => ?_, fun d hm => hok.2 d
    (h.step.reset_back_kept hd.deletions hk hm)⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hd.reservedLive x hx.reserved)
  have := hsk x o (by rw [hok.1]; exact hp) (by rw [hk]; exact ho)
  have := hrc o ho
  have : Layout.rcSticky ≤ Layout.rcStickyDrop := by decide
  omega

/-- **The call's own step between its walk's start and its finish keeps
the ledger clean about an object of the walk's `MarkSet` whose count at
the start the marking does not reset**: it is a walk step (every other
own step is idle), and the object, unshared there, is at its count at
the start (`MarkMtCall.Inv.rc`, `isUnshared_markMtRc`). -/
theorem OwnStep.ledgerClean {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') {H₀ : LeanHeap} {w : Nat} {M : List Nat}
    (hI : MarkMtCall.Inv H₀ w M s) {x : Nat} (hx : x ∈ M) {o₀ : Obj} (ho₀ : H₀ x = some o₀)
    (hu₀ : isUnshared o₀.1.rc = true) (hnr : markMtResets o₀.1.rc = false)
    (hok : LedgerClean x s.g.L) : LedgerClean x s'.g.L := by
  have hni := hI.notIdle
  have hnr' : ∀ o, s.g.V.heap x = some o → isUnshared o.1.rc = true →
      markMtResets o.1.rc = false := fun o ho hu => by
    rcases hI.rc hx ho₀ with e | e <;> rw [e] at ho <;> cases ho
    · exact hnr
    · simp [isUnshared_markMtRc hu₀] at hu
  cases h with
  | prim _ _ _ _ _ _ _ hid => exact absurd hid hni
  | alloc _ _ _ _ _ _ _ _ _ hid => exact absurd hid hni
  | update _ _ _ _ _ _ _ hid => exact absurd hid hni
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hid _ => exact absurd hid hni
  | refx hrefx =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hid, _, _⟩ := hrefx
    exact absurd hid hni
  | walk step => exact step.ledgerClean hnr' hok

/-- **The walk between its start and its finish keeps the ledger clean
about an object of its `MarkSet`** at a count at the start the marking
does not reset (a positive one, `markMtRc_not_resets`). -/
theorem GRun.ledgerClean {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf) c p s s')
    (hd : Discipline Q hf s) {H₀ : LeanHeap} {w : Nat} {M : List Nat}
    (hI : MarkMtCall.Inv H₀ w M s) {x : Nat} (hx : x ∈ M) {o₀ : Obj} (ho₀ : H₀ x = some o₀)
    (hu₀ : isUnshared o₀.1.rc = true) (hnr : markMtResets o₀.1.rc = false)
    (hok : LedgerClean x s.g.L) : LedgerClean x s'.g.L := by
  induction h with
  | done => exact hok
  | own hs _ ih =>
    exact ih (hs.1.discipline hd).2.1 ((hs.1.markMtCall hd hI).resolve_right fun h => hs.2 h.1)
      (hs.1.ledgerClean hI hx ho₀ hu₀ hnr hok)
  | env hs _ ih =>
    refine ih (hs.discipline hd).2.1 (hs.markMtCall hd hI) (hs.ledgerClean hd (hI.callReserved hx)
      (fun o ho => ?_) hok)
    obtain ⟨h1, h2⟩ := markMtRc_not_resets hu₀ hnr
    have : Layout.rcStickyDrop < 0 := by decide
    rcases hI.rc hx ho₀ with e | e <;> rw [e] at ho <;> cases ho
    · omega
    · show Layout.rcStickyDrop < markMtRc o₀.1.rc
      rw [(markMtRc_logical h1 h2).1]; exact h2

/-! ## The call's own walk sharing a thunk -/

/-- A run for the protected objects `Q` is one for fewer, `Q'`. -/
theorem GRun.monoQ {Q Q' : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (hQ : ∀ x, Q' x → Q x) (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p s s') :
    GRun (OwnStep A Ψ Q' hf) (OtherStep A Ψ Q' hf) c p s s' :=
  h.mono (fun _ _ _ _ h => (h.mono hQ).monoM hQ) (fun _ _ _ _ h => h.mono hQ)

/-- **The call's own `lean_mark_mt` sharing the thunk `t`** (derived),
from `κ` to `v₁`: a run of the call among other threads with `t`
protected (`Q t`), ending idle at `u₁`; then the call's own walk with
`t` no longer protected (its protected objects `Q` but `t`: a protected
object no marking reserves, `Discipline.reserved`), as
`MarkMtCall.realize_ret` takes it (a start from idle, the call's own
steps that keep it marking among other threads', a finish back to idle
at `v₁`), whose record, of the call's, reserves `t`. When `Q t` (as
`ShareWalk.protect` asks and `MixedOutcome` records) the thunk is
unprotected for exactly the walk's span, while the call's record
reserves it, so no other thread changes it (`OtherStep.reserved`); the
frame's reference to it is parked by the walk (`OwnStepM.walk`'s
`calls`, bounded by `mine + hf`). The walk's root is an object the
call or its caller's frame holds a reference to (`MarkSplit.start`'s
`0 < parked w`, bounded by `mine w + hf w`), whose `MarkSet` contains
`t`: `t` itself, or an object whose graph includes it, as
`lean_st_ref_swap` (`IO.Ref.set`) on a multi-threaded ref marks the
value it stores before swapping it in. Only the walk is described here;
the swap itself is the call's own exchange, `OwnStepM.refx`, a step of
the run after it (io.cpp:1595-1604: `lean_st_ref_swap` marks the value,
then exchanges it in). -/
def ThunkForceShared.ShareWalk (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (t : Nat)
    (κ v₁ : RunState) : Prop :=
  ∃ (c₀ p₀ c₃ p₃ c₄ p₄ c₅ p₅ : Nat → Nat) (u₁ s₀ s₁ : RunState),
    GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₀ p₀ κ u₁ ∧ u₁.g.CallIdle ∧
    OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf c₃ p₃ u₁ s₀ ∧ ¬ s₀.g.CallIdle ∧
    GRun (fun c p a b => OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf c p a b ∧ ¬ b.g.CallIdle)
      (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c₄ p₄ s₀ s₁ ∧
    OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf c₅ p₅ s₁ v₁ ∧ v₁.g.CallIdle ∧
    ∃ rec ∈ s₀.g.marks, rec.byCall = true ∧ t ∈ rec.res

/-- A sharing walk is a run of the call among other threads, for the
protected objects `Q` but `t`. -/
theorem ThunkForceShared.ShareWalk.grun {Q : Nat → Prop} {hf : Nat → Nat} {t : Nat}
    {κ v₁ : RunState} (h : ThunkForceShared.ShareWalk A Ψ Q hf t κ v₁) :
    ∃ c p, GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf)
      c p κ v₁ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpre, -, hst, -, hrun, hfin, -, -⟩ := h
  exact ⟨_, _, (hpre.monoQ fun _ h => h.1).append (.own hst ((hrun.mono (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ h => h)).append (.own hfin (.done _))))⟩

/-- The walk's start, from idle, keeps the ledger clean about an object
at a count the marking does not reset (`MarkSplit.ledgerClean`): an own
step that leaves the call marking is a walk step. -/
theorem OwnStep.ledgerClean_start {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') (hinv : s.g.Inv) (hidle : s.g.CallIdle) (hb : ¬ s'.g.CallIdle)
    {x : Nat} (hnr : ∀ o, s.g.V.heap x = some o → isUnshared o.1.rc = true →
      markMtResets o.1.rc = false)
    (hok : LedgerClean x s.g.L) : LedgerClean x s'.g.L := by
  rcases h.facts_or hinv with hF | hw
  · exact absurd (by intro r hr; rw [hF.marks] at hr; exact hidle r hr) hb
  · exact hw.step.ledgerClean hnr hok

/-- **The thunk shared by the call's own walk, protected again at its
finish** (derived): from a laid-out state `κ` of the discipline with
well-formed tokens, the lent thunk `t` protected (`Q t`, `1 ≤ hf t`) and
unshared, a sharing walk (`ShareWalk`) ends at `v₁` with `t` shared
(`isUnshared_markMtRc`: the walk's `MarkMtCall.Ret`), its body kept (the
prefix protects it, the walk changes only its count), and the
discipline for `Q` again (`Discipline.protect`, with no separate ledger
premise: the caller's frame holds `t`, the call is idle at the finish,
and `t` is shared there, `isUnshared_markMtRc`). -/
theorem ThunkForceShared.ShareWalk.protect {Q : Nat → Prop} {hf : Nat → Nat} {t : Nat}
    {κ v₁ : RunState} (h : ThunkForceShared.ShareWalk A Ψ Q hf t κ v₁) (hd : Discipline Q hf κ)
    (hl : κ.Laid A hf) (htk : κ.g.TokensOK) (hQt : Q t) (hft : 1 ≤ hf t) {hdr : ObjHdr}
    {b : ObjBody} (ht : κ.g.V.heap t = some (hdr, b)) (hu : isUnshared hdr.rc = true)
    (hbr : ∀ size, b ≠ .sealed .ref size [0] := by intro _ h; cases h) :
    (∃ hdr₂, v₁.g.V.heap t = some (hdr₂, b) ∧ isUnshared hdr₂.rc = false) ∧
      Discipline Q hf v₁ ∧ v₁.Laid A hf ∧ v₁.g.TokensOK ∧ v₁.g.CallIdle := by
  obtain ⟨_, _, _, _, _, _, _, _, u₁, s₀, s₁, hpre, hi₁, hst, hb₀, hrun, hfin, hi₂, rec, hrec,
    hby, htr⟩ := h
  have hQ' : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun _ h => h.1
  obtain ⟨hd₁, -, -, -, hR⟩ := hpre.call hd
  have hl₁ := hpre.laid hd hl
  have htk₁ := hpre.tokens hd hl htk
  obtain ⟨hdr₁, ht₁, -, -⟩ := (hR t hQt).1.some ht
  have hu₁ : isUnshared hdr₁.rc = true :=
    hpre.unshared_kept hd hQt (fun o ho => by rw [ht] at ho; cases ho; exact hu) _ ht₁
  have hd₁' := hd₁.mono hQ'
  -- the walk, its `MarkSet` holding `t`
  obtain ⟨w, M, hI₀, -⟩ := hst.markMtCall_start hd₁'.inv hi₁ hb₀
  have htM : t ∈ M := by
    obtain ⟨r, hc, -, hres, -⟩ := hI₀
    have : rec ∈ s₀.g.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hrec, by simpa using hby⟩
    rw [hc, List.mem_singleton] at this
    subst this; rw [← hres]; exact htr
  have hd₀ := (hst.discipline hd₁').2.1
  obtain ⟨hdS, hI₁⟩ := hrun.markMtCall hd₀ hI₀
  have hRet : MarkMtCall.Ret u₁.g.V.heap w M v₁.g.V.heap v₁.g.rd := by
    rcases hfin.markMtCall hdS hI₁ with hI₂ | ⟨-, hR'⟩
    · exact absurd hi₂ hI₂.notIdle
    · exact hR'
  have hwalk : GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf)
      _ _ u₁ v₁ :=
    .own hst ((hrun.mono (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h)).append (.own hfin (.done _)))
  have hdv := (hwalk.call hd₁').1
  have htv : v₁.g.V.heap t = some ({ hdr₁ with rc := markMtRc hdr₁.rc }, b) := by
    rw [hRet.2.1 t htM]; simp [LeanHeap.markRc, htM, ht₁]
  have hsh : isUnshared (markMtRc hdr₁.rc) = false := isUnshared_markMtRc hu₁
  have hP := hdv.protect hft hi₂
    (fun o ho => by rw [htv] at ho; cases ho; exact hsh) (hdv.pendWF.noWindow_of_body htv hbr)
  refine ⟨⟨_, htv, hsh⟩, hP.mono fun a ha => ?_, hwalk.laid hd₁' hl₁, hwalk.tokens hd₁' hl₁ htk₁, hi₂⟩
  by_cases e : a = t
  · exact .inr e
  · exact .inl ⟨ha, e⟩

/-! ## The call's references across a marking -/

/-- **An own step from or to a marking state keeps the call's
references**: every own step but a walk starts idle and keeps the
markings, so one from a marking state, or ending in one, is a walk,
which holds no reference more or less (`OwnStepM.walk`'s `mine`). -/
theorem OwnStepM.mine_of_busy {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hb : ¬ s.g.CallIdle ∨ ¬ s'.g.CallIdle) : s'.mine = s.mine := by
  have hk : s'.g.marks = s.g.marks → s.g.CallIdle → s'.mine = s.mine := fun hm hi =>
    hb.elim (fun h => absurd hi h) fun h => absurd (fun r hr => hi r (hm ▸ hr)) h
  cases h with
  | prim step => exact hk step.marks ‹s.g.CallIdle›
  | alloc => exact hk ‹s'.g.marks = s.g.marks› ‹s.g.CallIdle›
  | update step => exact hk step.marks ‹s.g.CallIdle›
  | thunk => exact hk ‹s'.g.marks = s.g.marks› ‹s.g.CallIdle›
  | refx h => exact hk h.marks h.idle
  | walk _ _ _ _ mine => exact mine

/-- **The result's marking keeps the call's references**: the other
threads' steps alone keep them (`GRun.envOnly_mine`), and the call's own
steps of a marking (a start ending busy, steps ending busy, a finish
from busy) are walks (`OwnStepM.mine_of_busy`). -/
theorem ThunkForceShared.MarkPhase.mine_eq {Q : Nat → Prop} {hf : Nat → Nat} {r : Nat}
    {u₀ v : RunState} (h : ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v) : v.mine = u₀.mine := by
  rcases h with ⟨⟨_, _, he⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, u₁, s₀, s₁, v₁, he₁, hst, hb₀, hrun, hfin, -, he₆, -⟩
  · exact he.envOnly_mine
  have hmid : ∀ {c p : Nat → Nat} {a b : RunState},
      GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf) c p a b →
        ¬ a.g.CallIdle → b.mine = a.mine ∧ ¬ b.g.CallIdle := by
    intro c p a b hr ha
    induction hr with
    | done => exact ⟨rfl, ha⟩
    | own hs _ ih =>
      obtain ⟨e, hb⟩ := ih hs.2
      exact ⟨e.trans (hs.1.mine_of_busy (.inl ha)), hb⟩
    | env hs _ ih =>
      obtain ⟨e, hb⟩ := ih (hs.busy ha)
      exact ⟨e.trans hs.mine_eq, hb⟩
  obtain ⟨e₁, hb₁⟩ := hmid hrun hb₀
  rw [he₆.envOnly_mine, hfin.mine_of_busy (.inl hb₁), e₁, hst.mine_of_busy (.inr hb₀),
    he₁.envOnly_mine]

/-- **`ThunkForceShared.ownRunWith` with its result's word derived and
the marking's references derived** (FORCE-WORD-BOUND): the canonical
form, without the premise that a scalar result is below `addrSpace`
(`ApplyAux.nestRunWord` and the layout give it) and without asking the
marking callback (`hmark`) that the marking keeps the call's references
(`ThunkForceShared.MarkPhase.mine_eq` gives it).
`ThunkForceShared.ownRunWith` is its compatibility form. -/
theorem ThunkForceShared.ownRunWithW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    {P : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E P 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → P r u₀ →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  -- the claim
  have hs1 := OwnStepM.thunkClaimShared (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hft ht hc hsh hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have hl₁ := hs1.laid (hd.mono hQ₀) hl
  have ht₁ := hs1.tokens hl htk
  -- the application, the thunk protected
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ (σ.thunkClaim t hdr size c rd₁).mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
    simp [RunState.thunkClaim, resultRefs, box_isScalar]
  obtain ⟨hrc, c₂, p₂, u₀, hrun, huV, hurd, hum, -, hui, hPr⟩ :=
    ApplyAux.nestRunWord (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      (σ.thunkClaim t hdr size c rd₁) happ.2 hAD hd₁ hl₁ ht₁ hidle hargs
  have hcA : c < addrSpace := hd.thunk_closure_lt_held hl (by omega) ht
  have hsc : IsScalar r → r < addrSpace := fun _ => hrc.elim (fun e => e ▸ hcA) id
  replace hrun := hrun.of_above
  obtain ⟨hd₀, -⟩ := hrun.call hd₁
  have hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e] at this
    simp only [RunState.thunkClaim] at this
    omega
  -- the marking, then the store
  obtain ⟨v, hph, hpub⟩ :=
    hmark u₀ hd₀ (hrun.laid hd₁ hl₁) (hrun.tokens hd₁ hl₁ ht₁) hui huV hurd hmu hPr
  have hmm := hph.mine_eq
  exact ThunkForceShared.ownRunAt σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hrun huV hurd
    hmu hui hsc hph hmm hpub

/-- **`ThunkForceShared.ownRun` with its result's word derived and the
marking's references derived** (FORCE-WORD-BOUND): the canonical form,
without the premise that a scalar result is below `addrSpace` and
without asking the marking callback that the marking keeps the call's
references (`ThunkForceShared.ownRunWithW`).
`ThunkForceShared.ownRun` is its compatibility form. -/
theorem ThunkForceShared.ownRunW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E (fun _ _ => True) 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  ThunkForceShared.ownRunWithW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD
    fun u₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ => hmark u₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇


/-! ## The mixed path's outcome -/

/-- **The outcome of the mixed path** (derived; `lean_thunk_get_core`
on a thunk unshared at its claim and shared at its store,
object.cpp:548-569): from `σ`, through the walk's finish `v₁` and the
application's end `u₀`, to `u`, with the thunk `t` forced to `r` (never
null), `t` protected (`Q t`) and the call holding what it held:
- `t` unshared and unforced with closure `c` at `σ`, the exchange
  (`rd₁`) as one of the call's own steps from `σ`
  (`OwnStepM.thunkClaim`, its single-threaded in-place update);
- the call's own walk sharing `t` (`ShareWalk`, from the claim to
  `v₁`), with `t` protected but for the walk's span;
- a run of the call among other threads with `t` protected again from
  `v₁` to `u₀`, the call holding the result there and idle;
- the result's marking (`MarkPhase`, from `u₀` to `v`), and the store of
  `r` at `v` on the shared path, `t` still both slots null and shared
  there, as one of the call's own steps from `v` to `u`.

The phases compose into one run (`ThunkForceShared.MixedOutcome.run`).
This is a composition of phases, not a verified execution of the
closure: the runs before and after the walk (`ShareWalk`'s prefix and
the run to `u₀`) are any runs of the call among other threads, so the
runtime's order (`lean_apply_1` entered after the claim, the closure's
code sharing `t` part way through) is an instance when both segments
are modelled runs (a code whose walk is `lean_st_ref_swap`'s on a
shared ref included: the swap after it is the call's own exchange,
`OwnStepM.refx`), but nothing here ties those runs to one application
of `c` returning `r`. `ThunkForceShared.mixedRunApply` ties the run
after the walk to a whole application by its contract, an order (the
walk before the closure's release) the runtime does not take;
`ThunkForce.ownRunLentShared` (`OwnForceLent.lean`, FORCE-ORDER) ties
the whole forcing to the closure's contract applied at the claim, its
marking segments lifted (`ILiftsP`'s `.mark` arm), the thunk
unprotected. -/
def ThunkForceShared.MixedOutcome (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (t r : Nat)
    (σ v₁ u₀ u : RunState) : Prop :=
  Q t ∧ r ≠ 0 ∧ u.mine = σ.mine ∧ (∃ hdr size, u.g.V.heap t = some (hdr, .sealed .thunk size [r, 0])) ∧
  ∃ (hdr : ObjHdr) (size c : Nat) (rd₁ : ByteReader) (v : RunState) (hdr₂ : ObjHdr),
    σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) ∧ c ≠ 0 ∧ isUnshared hdr.rc = true ∧
    WritesOnly σ.g.rd rd₁ (t + 16) 8 ∧ WordAt rd₁ (t + 16) 0 ∧
    (∃ c₁ p₁, OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁)) ∧
    ThunkForceShared.ShareWalk A Ψ Q hf t (σ.thunkClaim t hdr size c rd₁) v₁ ∧
    (∃ c₂ p₂, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ v₁ u₀) ∧
    (∀ q, u₀.mine q = σ.mine q + resultRefs r q) ∧ u₀.g.CallIdle ∧
    ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧ v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
    isUnshared hdr₂.rc = false ∧ u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
    ∃ c₅ p₅, OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf c₅ p₅ v u

/-- **A mixed outcome is one run of the forcing**: the claim, the walk,
the run to the application's end, the marking and the store compose,
for the protected objects `Q` but `t`. -/
theorem ThunkForceShared.MixedOutcome.run {Q : Nat → Prop} {hf : Nat → Nat} {t r : Nat}
    {σ v₁ u₀ u : RunState} (h : ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u) :
    ∃ c p, GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf)
      c p σ u := by
  have hQ' : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun _ h => h.1
  obtain ⟨-, -, -, -, _, _, _, _, _, _, -, -, -, -, -, ⟨_, _, hs1⟩, hsw, ⟨_, _, hrun⟩, -, -, hph, -, -,
    -, _, _, hs3⟩ := h
  obtain ⟨_, _, hw⟩ := hsw.grun
  obtain ⟨_, _, hmk⟩ := hph.grun
  exact ⟨_, _, .own (hs1.monoM hQ') (hw.append (((hrun.append hmk).monoQ hQ').append
    (.own (hs3.monoM hQ') (.done _))))⟩

/-- **The mixed path as one run** (`lean_thunk_get_core` on a thunk
unshared at its claim, shared at its store): from a laid-out state of
the discipline with well-formed tokens, the lent thunk `t` protected
(`Q t`, `1 ≤ hf t`), unshared and unforced with closure `c`: the claim
(`OwnStepM.thunkClaim`), the call's own walk sharing `t` (`hsw`, from
the claim to `v₁`), a run with `t` protected again to the application's
end `u₀` (`hrun`, holding the result, idle), the result's marking
(`hph`) and the shared store (`OwnStepM.thunkValueShared`) are one run
of the call among other threads for `Q` but `t`, ending with the call
holding what it held, `t` forced to `r`, in a laid-out state of the
discipline for `Q` with well-formed tokens, idle, a mixed outcome. What
`mixedRun` asked of `t` at the store, both slots null and a shared
count, is derived: shared at the walk's finish and protected again
there (`ShareWalk.protect`), no other thread writes its slots and its
count stays shared (`Rely`, `RelyCount.shared`). -/
theorem ThunkForceShared.mixedRunAt {Q : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0) {v₁ : RunState}
    (hsw : ThunkForceShared.ShareWalk A Ψ Q hf t (σ.thunkClaim t hdr size c rd₁) v₁)
    {c₂ p₂ : Nat → Nat} {u₀ : RunState} (hrun : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ v₁ u₀)
    {r : Nat} (hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q) (hui : u₀.g.CallIdle)
    (hsc : IsScalar r → r < addrSpace) {v : RunState}
    (hph : ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
      ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  -- the claim, of the unshared protected thunk
  have hs1 := OwnStepM.thunkClaim (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hQt hft ht hc hpos hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have hl₁ := hs1.laid (hd.mono hQ₀) hl
  have ht₁ := hs1.tokens hl htk
  have ht₁t : (σ.thunkClaim t hdr size c rd₁).g.V.heap t = some (hdr, .sealed .thunk size [0, 0]) :=
    AllocView.setThunk_heap_self _ _ _ _ _ _
  -- the walk, `t` protected again at its finish
  obtain ⟨⟨hdr₁, htv, hshv⟩, hdv, hlv, htkv, -⟩ := hsw.protect hd₁ hl₁ ht₁ hQt hft ht₁t hpos
  -- the application's run and the result's marking, `t` protected
  obtain ⟨hd₀, -⟩ := hrun.call hdv
  obtain ⟨⟨c₃, p₃, hmk⟩, hvi, -⟩ := hph.run hd₀ hui
  have hmid := hrun.append hmk
  obtain ⟨hdV, -, -, -, hR⟩ := hmid.call hdv
  have hlV := hmid.laid hdv hlv
  have htV := hmid.tokens hdv hlv htkv
  obtain ⟨hdr₂, ht2, -, -⟩ := (hR t hQt).1.some htv
  have hsh₂ : isUnshared hdr₂.rc = false := ((hR t hQt).2 _ _ htv ht2).2.shared hshv
  have hmv : ∀ q, v.mine q = σ.mine q + resultRefs r q := fun q => by rw [hph.mine_eq, hmu q]
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdV hlV (fun q => by rw [hmv q]; omega) hsc
  -- the store, on the shared path
  have hw2 : WritesOnly v.g.rd (writeBytes v.g.rd (t + 8) (leBytes 8 r)) (t + 8) 8 := by
    simpa using writeBytes_writesOnly v.g.rd (t + 8) (leBytes 8 r)
  have hs3 := OwnStepM.thunkValueShared (Ψ := Ψ) (A := A) (Qm := Q) v hdV hlV hft ht2 hr0 hrw hsh₂
    (fun q => by rw [argRefs_singleton, hmv q]; omega) hpub hw2
    (writeBytes_bytesAt v.g.rd (t + 8) (leBytes 8 r)) hvi
  obtain ⟨-, hdu, -, -⟩ := hs3.discipline_mut hQ₀ hM hdV
  have hO : ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀
      (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))) :=
    ⟨hQt, hr0, funext fun q => by simp only [RunState.thunkStore, hmv q, argRefs_singleton]; omega,
      ⟨hdr₂, size, by simp [RunState.thunkStore, AllocView.setThunk, LeanHeap.set]⟩,
      hdr, size, c, rd₁, v, hdr₂, ht, hc, hpos, hw1, hz1, ⟨_, _, hs1⟩, hsw, ⟨_, _, hrun⟩, hmu, hui,
      hph, ht2, hsh₂, rfl, _, _, hs3⟩
  obtain ⟨cr, pr, hR'⟩ := hO.run
  exact ⟨cr, pr, _, hR', hO.2.2.1, ⟨hdr₂, by simp [RunState.thunkStore, AllocView.setThunk, LeanHeap.set]⟩, hdu,
    hs3.laid (hdV.mono hQ₀) hlV, hs3.tokens hlV htV, hvi, hO⟩

/-- **`ThunkForceShared.mixedRunApplyWith` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForceShared.mixedRunApplyWith` is its
compatibility form. -/
theorem ThunkForceShared.mixedRunApplyWithW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0) {v₁ : RunState}
    (hsw : ThunkForceShared.ShareWalk A Ψ Q hf t (σ.thunkClaim t hdr size c rd₁) v₁)
    (hmv₁ : ∀ q, v₁.mine q = σ.mine q + argRefs [c] q)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) v₁.g.V v₁.g.rd (.ok (r, V₂, rd₂)))
    {P : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E P 2 v₁ c [box 0])
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → P r u₀ →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  have hs1 := OwnStepM.thunkClaim (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hQt hft ht hc hpos hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have ht₁t : (σ.thunkClaim t hdr size c rd₁).g.V.heap t = some (hdr, .sealed .thunk size [0, 0]) :=
    AllocView.setThunk_heap_self _ _ _ _ _ _
  obtain ⟨-, hdv, hlv, htkv, hiv⟩ :=
    hsw.protect hd₁ (hs1.laid (hd.mono hQ₀) hl) (hs1.tokens hl htk) hQt hft ht₁t hpos
  -- the application, `t` protected
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ v₁.mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0), hmv₁ q]
    simp [resultRefs, box_isScalar]
  obtain ⟨hrc, c₂, p₂, u₀, hrun, huV, hurd, hum, -, hui, hPr⟩ :=
    ApplyAux.nestRunWord (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2 v₁ happ.2 hAD hdv hlv
      htkv hiv hargs
  have hcA : c < addrSpace := hd.thunk_closure_lt_held hl (by omega) ht
  have hsc : IsScalar r → r < addrSpace := fun _ => hrc.elim (fun e => e ▸ hcA) id
  replace hrun := hrun.of_above
  obtain ⟨hd₀, -⟩ := hrun.call hdv
  have hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e, hmv₁ q] at this
    omega
  obtain ⟨v, hph, hpub⟩ :=
    hmark u₀ hd₀ (hrun.laid hdv hlv) (hrun.tokens hdv hlv htkv) hui huV hurd hmu hPr
  obtain ⟨cr, pr, u, hR, hm, hT, hdu, hlu, htu, hiu, hO⟩ :=
    ThunkForceShared.mixedRunAt σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hrun hmu hui
      hsc hph hpub
  exact ⟨cr, pr, u₀, u, hR, hm, hT, hdu, hlu, htu, hiu, hO, huV, hurd⟩

/-- **The mixed path with the closure's application, the marking
abstract**: `ThunkForceShared.mixedRunApply`'s run with the
application's continuation any `P` (`ApplyDom`'s) and the result's
marking given (`hmark`) at each laid-out state of the discipline at the
application's end holding the result at which `P` holds of it.
`mixedRunApply` takes `P` trivial;
`ThunkForceShared.mixedRunApplyPrivate` (`MarkPublish.lean`) takes the
result's privacy at the selected outcome and derives the marking. -/
theorem ThunkForceShared.mixedRunApplyWith {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0) {v₁ : RunState}
    (hsw : ThunkForceShared.ShareWalk A Ψ Q hf t (σ.thunkClaim t hdr size c rd₁) v₁)
    (hmv₁ : ∀ q, v₁.mine q = σ.mine q + argRefs [c] q)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) v₁.g.V v₁.g.rd (.ok (r, V₂, rd₂)))
    {P : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E P 2 v₁ c [box 0]) (hsc : IsScalar r → r < addrSpace)
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → P r u₀ →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ :=
  have _ := hsc
  ThunkForceShared.mixedRunApplyWithW σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hmv₁ happ hAD
    hmark

/-- **`ThunkForceShared.mixedRunApply` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForceShared.mixedRunApply` is its compatibility
form. -/
theorem ThunkForceShared.mixedRunApplyW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0) {v₁ : RunState}
    (hsw : ThunkForceShared.ShareWalk A Ψ Q hf t (σ.thunkClaim t hdr size c rd₁) v₁)
    (hmv₁ : ∀ q, v₁.mine q = σ.mine q + argRefs [c] q)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) v₁.g.V v₁.g.rd (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E (fun _ _ => True) 2 v₁ c [box 0])
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ :=
  ThunkForceShared.mixedRunApplyWithW σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hmv₁ happ
    hAD fun u₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ => hmark u₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- **The mixed path with the closure's application by its contract**:
`ThunkForceShared.mixedRunAt` with the run from the walk's finish `v₁`
to the application's end derived from the contract
(`lean_apply_1(c, lean_box(0))` returning `r` at `V₂`, `rd₂` from
`v₁`'s view and bytes, `happ`, in its domain `hAD`, `t` protected:
`ApplyAux.nestRun`), the call holding at `v₁` what it held after the
claim (`hmv₁`), and the result's marking given (`hmark`) for every
laid-out state of the discipline at the application's end holding the
result, as `ThunkForceShared.ownRun` takes it
(`ThunkForceShared.mixedRunApplyPrivate` derives it from the result's
privacy). The application is wholly
after the walk, from `v₁`'s view: `lean_thunk_get_core` itself runs no
walk between the exchange and `lean_apply_1`, so this order is not the
runtime's, where the walk is the closure's code's own (as
`lean_st_ref_swap` marking the value it stores into a multi-threaded
ref) inside the application: a code whose walk's root it allocates
itself, or whose return depends on what the walk shares, has runs that
are no instance here. That order is `mixedRunAt`'s with the runs around
the walk given, and, derived from the closure's contract applied at the
claim (whose marking segments `ILiftsP`'s `.mark` arm lifts), the
frame-lent thunk unprotected, `ThunkForce.ownRunLentShared`'s
(`OwnForceLent.lean`, FORCE-ORDER).
The callee is whatever object is at `c` at `v₁` (`happ`, `hAD` read
`v₁`'s view): a `ShareWalk` prefix may drop the claimed closure and
allocate another at the same address, and `hmv₁` counts references by
address alone, so this does not establish that the closure applied is
the one taken from the thunk. -/
theorem ThunkForceShared.mixedRunApply {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0) {v₁ : RunState}
    (hsw : ThunkForceShared.ShareWalk A Ψ Q hf t (σ.thunkClaim t hdr size c rd₁) v₁)
    (hmv₁ : ∀ q, v₁.mine q = σ.mine q + argRefs [c] q)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) v₁.g.V v₁.g.rd (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E (fun _ _ => True) 2 v₁ c [box 0]) (hsc : IsScalar r → r < addrSpace)
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ :=
  have _ := hsc
  ThunkForceShared.mixedRunApplyW σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hmv₁ happ hAD
    hmark

/-! ## A thunk the forcing call shares, then forces as the winner -/

/-- **A lent thunk the call shares itself, then forces as the shared
path's winner**: from a laid-out state `σ₀` of the discipline with
well-formed tokens, the lent thunk `t` protected (`Q t`, `1 ≤ hf t`),
unshared and unforced with closure `c`, the call's own walk sharing it
(`hsw`, to `σ₁`: for instance the walk `lean_st_ref_swap` runs on the
value it stores into a multi-threaded ref, an object reaching `t`)
leaves `t` shared at `σ₁`, in the discipline for `Q` again
(`ShareWalk.protect`); after a run of the call among other threads with
`t` protected (`hpre`, to `σ`, idle: whatever the call does between the
walk and the forcing, the ref's swap, `OwnStepM.refx`, included) `t` is still shared and
unforced at `σ`, and the forcing then takes the shared path from `σ`:
the claim, the application, the result's marking and the store
(`ThunkForceShared.ownRunAt`, its premises about the forcing from `σ`).
The whole is one run from `σ₀` for `Q` but `t`, and the forcing from
`σ` is a winner's outcome (`Outcome`). -/
theorem ThunkForceShared.shareThenWin {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ₀ : RunState) {t : Nat} {hdr₀ : ObjHdr} {size c : Nat}
    (hd : Discipline Q hf σ₀) (hl : σ₀.Laid A hf) (htk : σ₀.g.TokensOK) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht₀ : σ₀.g.V.heap t = some (hdr₀, .sealed .thunk size [0, c])) (hpos : isUnshared hdr₀.rc = true)
    {σ₁ : RunState} (hsw : ThunkForceShared.ShareWalk A Ψ Q hf t σ₀ σ₁) {cq pq : Nat → Nat}
    {σ : RunState} (hpre : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cq pq σ₁ σ)
    (hσi : σ.g.CallIdle) {hdr : ObjHdr}
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    {rd₁ : ByteReader} (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    {c₂ p₂ : Nat → Nat} {u₀ : RunState}
    (hrun : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀)
    (huV : u₀.g.V = V₂) (hurd : u₀.g.rd = rd₂) (hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q)
    (hui : u₀.g.CallIdle) (hsc : IsScalar r → r < addrSpace) {v : RunState}
    (hph : ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
      ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) :
    isUnshared hdr.rc = false ∧ ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ₀ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  obtain ⟨⟨hdr₁, ht₁, hsh₁⟩, hd₁, hl₁, htk₁, -⟩ := hsw.protect hd hl htk hQt hft ht₀ hpos
  -- the run to the forcing, `t` protected: its count stays shared
  obtain ⟨hdσ, -, -, -, hR₁⟩ := hpre.call hd₁
  have hlσ := hpre.laid hd₁ hl₁
  have htkσ := hpre.tokens hd₁ hl₁ htk₁
  have hsh : isUnshared hdr.rc = false := ((hR₁ t hQt).2 _ _ ht₁ ht).2.shared hsh₁
  obtain ⟨_, _, hW⟩ := hsw.grun
  obtain ⟨cw, pw, u, hR, hm, hT, hdu, hlu, htu, hiu, hO⟩ :=
    ThunkForceShared.ownRunAt σ hdσ hlσ htkσ hσi hQt hft ht hc hsh hw1 hz1 happ hrun huV hurd hmu hui
      hsc hph hph.mine_eq hpub
  exact ⟨hsh, _, _, u, hW.append ((hpre.monoQ hQ₀).append (hR.mono (fun _ _ _ _ h => h.monoM hQ₀)
    (fun _ _ _ _ h => h.mono hQ₀))), hm, hT, hdu, hlu, htu, hiu, hO⟩

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.ledgerClean` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.ledgerClean : type_of% @OtherStep.ledgerClean := @OtherStep.ledgerClean

/-- `OtherStep.mono` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.mono : type_of% @OtherStep.mono := @OtherStep.mono

end LeanObjectModel
