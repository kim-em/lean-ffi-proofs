/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkSolo
public import LeanObjectModel.OwnForceMixed

/-!
# What a shared result reaches is shared: the winner's marking derived

`ThunkForceShared.winnerRun`'s store publishes the result `r` into a
shared thunk, so it asks that everything `r` reaches by owning edges be
shared (`hpub`). That is not stated of the result: it follows from the
discipline's shared closure (`Discipline.sharedClosed`). From a state of
the discipline, the call idle and holding (or its caller's frame
holding) a reference to a shared `r`, everything `r` reaches by owning
edges is shared, off the deletion list and unmarked
(`Discipline.reach_shared`): each such object the call reaches
(`CallAccessible`), so it is off the deletion list (`CallAccessible.live_of`)
and, the call idle, no marking's (`Discipline.markedHidden`); and a shared
object off the deletion list and unmarked owns only shared objects
(`GState.SharedClosed`).

So the result's marking (`ThunkForceShared.MarkPhase`) and the store's
`hpub` follow at the application's end from the result's privacy
(`ResultPrivate`) and `lean_mark_mt`'s domain (`MarkMtPre`) alone
(`ThunkForceShared.MarkPhase.of_result`): a scalar or a shared result
needs no marking, its graph shared by `reach_shared`; an unshared one
the call marks alone (`ThunkForceShared.MarkPhase.of_private`, its
`MarkSet` the sequential walk's, `markRun_terminates_of`), `r` shared
at the finish, and `reach_shared` there. `ThunkForceShared.ownRun` and
`ThunkForceShared.mixedRunApply` take these two as the application's
continuation (`ApplyDom`'s `P`), with no marking premise.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **What a shared object the call holds reaches is shared**: in the
discipline, the call idle, from an object `r` the call or its caller's
frame holds a reference to, allocated and shared, every object owning
edges reach (their `stale` entries excluded) is allocated, shared, no
marking's and off the deletion list. By induction on the reach: each
object it reaches the call reaches (`CallAccessible`), so off the
deletion list (`CallAccessible.live_of`) and, the call idle so reserving
nothing (`CallReserved`), no marking's (`Discipline.markedHidden`); an
owning edge of a shared object off the deletion list and unmarked is to
a shared object (`Discipline.sharedClosed`). -/
theorem Discipline.reach_shared {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {r : Nat}
    (hd : Discipline Q hf u) (hidle : u.g.CallIdle) (hm : 0 < u.mine r + hf r)
    (hr : ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :
    ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ u.g.Marked x ∧ x ∉ u.g.D := by
  have hnm : ∀ x, CallAccessible hf u x → ¬ u.g.Marked x ∧ x ∉ u.g.D := fun x hx =>
    ⟨fun hmk => (hd.markedHidden x hmk).1 (fun ⟨rec, hrec, hb, _⟩ => by
      rw [hidle rec hrec] at hb; cases hb) hx, (hx.live_of hd).2⟩
  suffices h : ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      CallAccessible hf u x ∧ ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false from
    fun x hx => by
      obtain ⟨hca, ox, h1, h2⟩ := h x hx
      exact ⟨ox, h1, h2, hnm x hca⟩
  intro x h
  induction h with
  | root e =>
    subst e
    exact ⟨.root (.inl hm), hr⟩
  | @edge y x o _ ho hlt _ ih =>
    obtain ⟨hca, oy, hy, hs⟩ := ih
    rw [ho] at hy; cases hy
    obtain ⟨hnmk, hnD⟩ := hnm y hca
    exact ⟨.edge hca ho hlt trivial, hd.sharedClosed y o x ho hs hnD hnmk hlt⟩

/-- **The result's marking, derived from its privacy**: from `u₀`, a
laid-out state of the discipline, the call idle and holding the result
`r` when it is an object (`hm`), `r` private there (`ResultPrivate`) and
in `lean_mark_mt`'s domain when unshared (`hpre`), some marking phase
(`MarkPhase`) reaches a state `v` holding what `u₀` holds, where
everything `r` reaches by owning edges is shared (what the store's
publication asks, `hpub`). A tagged scalar needs no marking and
publishes nothing; a shared object needs none (`MarkPhase`'s first
case), its graph shared (`Discipline.reach_shared`); an unshared one
the call marks alone (`MarkPhase.of_private`): its `MarkSet` exists (the
sequential walk terminates from it, `markRun_terminates_of`, and its end
is a `MarkSet`, `MarkRun.complete`), is private by `ResultPrivate`'s third
case, and contains `r`, whose count the finish writes shared
(`isUnshared_markMtRc`), so `reach_shared` applies at the finish, in
the discipline (`MarkPhase.run`, `GRun.call`). -/
theorem ThunkForceShared.MarkPhase.of_result {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState}
    {r : Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : ¬ IsScalar r → 0 < u₀.mine r) (hP : ResultPrivate Q hf r u₀)
    (hpre : IsScalar r ∨ (∃ o, u₀.g.V.heap r = some o ∧ isUnshared o.1.rc = false) ∨
      MarkMtPre r u₀.g.V) :
    ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧ v.mine = u₀.mine ∧
      (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
        ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) := by
  by_cases hs : IsScalar r
  · exact ⟨u₀, .inl ⟨⟨_, _, .done _⟩, .inl hs⟩, rfl, fun h => absurd h (by simp [argRefs, hs])⟩
  have hm' := hm hs
  obtain ⟨o, ho⟩ : ∃ o, u₀.g.V.heap r = some o := Option.isSome_iff_exists.mp
    (CallAccessible.live_of hd (OwnedReach.root (.inl (by omega)) : CallAccessible hf u₀ r)).1
  cases hu : isUnshared o.1.rc
  · refine ⟨u₀, .inl ⟨⟨_, _, .done _⟩, .inr ⟨o, ho, hu⟩⟩, rfl, fun _ x hx => ?_⟩
    obtain ⟨ox, h1, h2, -⟩ := hd.reach_shared hidle (by omega) ⟨o, ho, hu⟩ x hx
    exact ⟨ox, h1, h2⟩
  -- an unshared result: its `MarkSet`, the sequential walk's end
  have hw : IsScalar r → u₀.g.V.heap r = none := fun h => absurd h hs
  obtain ⟨S, hS, -⟩ := hd.inv.1
  obtain ⟨tE, hrE, heE⟩ := markRun_terminates_of (P := isUnshared) (f := markMtRc)
    (fun _ h => isUnshared_markMtRc h) hS (.inr (by simp [LeanHeap.Live, ho])) hw
    fun c hc o' ho' b hb => (((MarkReach.callAccessible hd (by omega) hc).child hd ho' hb).live_of hd).1
  have hM := (MarkRun.complete (fun _ h => isUnshared_markMtRc h) hw hrE heE).1
  have hpriv := hP
  rcases hpriv with h | ⟨o', ho', hu'⟩ | hpriv
  · exact absurd h hs
  · rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'
  have hpre' : MarkMtPre r u₀.g.V := by
    rcases hpre with h | ⟨o', ho', hu'⟩ | h
    · exact absurd h hs
    · rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'
    · exact h
  obtain ⟨V, rd, K, hph, -, hW, -⟩ :=
    ThunkForceShared.MarkPhase.of_private (Ψ := Ψ) hd hl hidle ho hu hm' hM hpre' (hpriv _ hM)
  refine ⟨_, hph, rfl, fun _ x hx => ?_⟩
  obtain ⟨⟨c, p, hrun⟩, hvi, -⟩ := hph.run hd hidle
  have hdv := (hrun.call hd).1
  have hrv : V.heap r = some ({ o.1 with rc := markMtRc o.1.rc }, o.2) := by
    rw [hW.1]; exact LeanHeap.markRc_of_mem (hM.root o ho hu) ho
  obtain ⟨ox, h1, h2, -⟩ := hdv.reach_shared hvi (by simp only; omega)
    ⟨_, hrv, isUnshared_markMtRc hu⟩ x hx
  exact ⟨ox, h1, h2⟩

/-- **The winner's forcing of a shared thunk, from the closure's
application**: `ThunkForceShared.winnerRun` with its middle run derived
from the application's contract. The claim exchanges the closure out
(`rd₁`); the application `lean_apply_1(c, lean_box(0))` returns `r` at
`V₂`, `rd₂` (`happ`, in its domain `hAD`, the thunk protected:
`ApplyAux.nestRun`, as `ThunkForce.ownRun` runs it), whose
continuation at the application's end is the result's privacy
(`ResultPrivate`) and, unshared, `lean_mark_mt`'s domain (`MarkMtPre`);
then the result's marking (`MarkPhase`) from there, derived
(`ThunkForceShared.MarkPhase.of_result`: none for a scalar or a shared
result, the call's own marking run alone for an unshared one), keeping
what the call holds, the result's graph shared at its end
(`Discipline.reach_shared`, from the discipline's shared closure). The
store writes the result's word (`writeBytes`). The run ends with the
call holding what it held, the thunk forced to `r`, in a laid-out state
of the discipline with well-formed tokens, and is a forcing's winner
outcome (`Outcome`). -/
theorem ThunkForceShared.ownRun {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => ResultPrivate Q hf w u ∧ (IsScalar w ∨
      (∃ o, u.g.V.heap w = some o ∧ isUnshared o.1.rc = false) ∨ MarkMtPre w u.g.V))
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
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
  obtain ⟨c₂, p₂, u₀, hrun, huV, hurd, hum, -, hui, hPr⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      (σ.thunkClaim t hdr size c rd₁) happ.2 hAD hd₁ hl₁ ht₁ hidle hargs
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
  obtain ⟨v, hph, hmm, hpub⟩ := ThunkForceShared.MarkPhase.of_result (Ψ := Ψ) hd₀
    (hrun.laid hd₁ hl₁) hui (fun hs => by rw [hmu r]; simp [resultRefs, hs]) hPr.1 hPr.2
  exact ThunkForceShared.ownRunAt σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hrun huV hurd
    hmu hui hsc hph hmm hpub


/-- **The mixed path with the closure's application by its contract**:
`ThunkForceShared.mixedRunAt` with the run from the walk's finish `v₁`
to the application's end derived from the contract
(`lean_apply_1(c, lean_box(0))` returning `r` at `V₂`, `rd₂` from
`v₁`'s view and bytes, `happ`, in its domain `hAD`, `t` protected:
`ApplyAux.nestRun`), the call holding at `v₁` what it held after the
claim (`hmv₁`), the application's continuation the result's privacy
and `lean_mark_mt`'s domain, and the result's marking derived from them
(`ThunkForceShared.MarkPhase.of_result`), as `ThunkForceShared.ownRun`
takes it. The application is wholly
after the walk, from `v₁`'s view: `lean_thunk_get_core` itself runs no
walk between the exchange and `lean_apply_1`, so this order is not the
runtime's, where the walk is the closure's code's own (as
`lean_st_ref_swap` marking the value it stores into a multi-threaded
ref) inside the application. The model's code contracts have no marking
step (`CallStep`), so that order is `mixedRunAt`'s, with the runs
around the walk given rather than derived from the contract; deriving
them needs code contracts with own-marking segments (queued as SC).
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
    (hkeep : ∀ a oa, Q a → a ≠ t → σ.g.V.heap a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach σ.g.logHeap σ.g.L (fun _ => True) (· = c) a)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0) {v₁ : RunState}
    (hsw : ThunkForceShared.ShareWalk A Ψ Q hf t (σ.thunkClaim t hdr size c rd₁) v₁)
    (hmv₁ : ∀ q, v₁.mine q = σ.mine q + argRefs [c] q)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) v₁.g.V v₁.g.rd (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => ResultPrivate Q hf w u ∧ (IsScalar w ∨
      (∃ o, u.g.V.heap w = some o ∧ isUnshared o.1.rc = false) ∨ MarkMtPre w u.g.V))
      2 v₁ c [box 0]) (hsc : IsScalar r → r < addrSpace) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  have hs1 := OwnStepM.thunkClaim (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hQt hft ht hc hpos hkeep hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have ht₁t : (σ.thunkClaim t hdr size c rd₁).g.V.heap t = some (hdr, .sealed .thunk size [0, 0]) :=
    AllocView.setThunk_heap_self _ _ _ _ _ _
  obtain ⟨-, hdv, hlv, htkv, hiv⟩ :=
    hsw.protect hd₁ (hs1.laid (hd.mono hQ₀) hl) (hs1.tokens hl htk) hQt hft ht₁t hpos
  -- the application, `t` protected
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ v₁.mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0), hmv₁ q]
    simp [resultRefs, box_isScalar]
  obtain ⟨c₂, p₂, u₀, hrun, huV, hurd, hum, -, hui, hPr⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2 v₁ happ.2 hAD hdv hlv
      htkv hiv hargs
  replace hrun := hrun.of_above
  obtain ⟨hd₀, -⟩ := hrun.call hdv
  have hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e, hmv₁ q] at this
    omega
  obtain ⟨v, hph, -, hpub⟩ := ThunkForceShared.MarkPhase.of_result (Ψ := Ψ) hd₀
    (hrun.laid hdv hlv) hui (fun hs => by rw [hmu r]; simp [resultRefs, hs]) hPr.1 hPr.2
  obtain ⟨cr, pr, u, hR, hm, hT, hdu, hlu, htu, hiu, hO⟩ :=
    ThunkForceShared.mixedRunAt σ hd hl htk hidle hQt hft ht hc hpos hkeep hw1 hz1 hsw hrun hmu hui
      hsc hph hpub
  exact ⟨cr, pr, u₀, u, hR, hm, hT, hdu, hlu, htu, hiu, hO, huV, hurd⟩


end LeanObjectModel
