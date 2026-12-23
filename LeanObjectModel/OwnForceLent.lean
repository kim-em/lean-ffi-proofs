/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnForceField

/-!
# Forcing a frame-lent thunk its own closure may share, in the runtime's order (FORCE-ORDER)

`lean_thunk_get_core` (object.cpp:550-584) claims the closure, applies
it, and only then re-reads `!is_unshared(t)` (object.cpp:569) and marks
the result if the thunk is shared. A closure's own code may share the
thunk during the application: say it allocates `p := ctor [t]` and
stores `p` into a multi-threaded `IO.Ref`, whose `lean_st_ref_swap`
marks `p`'s graph. The merged frame-lent lifts do not take this run
from the closure's contract: `ThunkForce.ownRun` runs the application
with the thunk protected (`Q t`), and a protected object no marking
reserves (`Discipline.reserved`); `ThunkForceShared.mixedRunApply` and
its forms apply the closure by its contract after the sharing walk,
from the walk's end (an order the runtime does not take: the walk's
root `p` above does not exist before the application);
`ThunkForceShared.mixedRunAt` takes the runs around the walk as given.

Here the thunk is lent by the caller's frame (`1 ≤ hf t`) and not
protected (`¬ Q t`; a caller protecting it applies these with `Q` but
`t`, `Discipline.mono`), so the closure's contract may mark it, and the
whole forcing is derived from the contract in the runtime's order, as
`OwnForceField.lean` does for a thunk borrowed from a field:

- `OwnStepM.thunkClaimLent`, `OwnStepM.thunkValueLent`: the claim and
  the single-threaded store of a frame-lent unprotected thunk (the
  thread-locality of what the call reaches, `Discipline.threadLocal`, at
  the frame's root, for `OwnStepM.thunkClaim`'s and
  `OwnStepM.thunkValue`'s `Q t`);
- `ThunkForce.ownRunLent`, `ThunkGetAny.ownRunLent`,
  `ThunkGetOwn.ownRunLent`: a return at which the thunk is still
  unshared (`hu'`, of the selected outcome);
- `ThunkForce.ownRunLentShared` (and `…SharedDisjoint`),
  `ThunkGetAny.ownRunLentShared`, `ThunkGetOwn.ownRunLentSharedInc`: a return at which the code has
  shared the thunk: the result's marking (`ThunkForceShared.MarkPhase`,
  derived, `ThunkForceShared.MarkPhase.of_result_keep`) and the shared
  store (`OwnStepM.thunkValueSharedField`, the thunk reached at the
  frame's root).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- The frame's reference makes the thunk reached by the call. -/
theorem CallAccessible.of_frame {hf : Nat → Nat} {s : RunState} {t : Nat} (hft : 1 ≤ hf t) :
    CallAccessible hf s t :=
  .root (.inl (by omega))

/-! ## The claim and the store of a frame-lent, unprotected thunk -/

/-- **The exchange of `m_closure` with null on a frame-lent thunk the
call does not protect**: `OwnStepM.thunkClaim` with the thunk outside
`Q` (`hnQ`), its privacy the thread-locality of what the call reaches
(`Discipline.threadLocal`, the frame's root) rather than `Q`'s
(`Discipline.owned`). -/
theorem OwnStepM.thunkClaimLent {Q Q' Qm : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hnQ : ¬ Q' t) (hft : 1 ≤ hf t) (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]))
    (hc : c ≠ 0) (hpos : isUnshared hdr.rc = true)
    (hw : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz : WordAt rd₁ (t + 16) 0) (hidle : σ.g.CallIdle) :
    OwnStepM A Ψ Q' Qm hf (fun _ => 0) (argRefs [c]) σ (σ.thunkClaim t hdr size c rd₁) := by
  obtain ⟨-, -, hD, hst⟩ := hd.held_clean (t := t) (by omega)
  have hX : ¬ (t ∈ σ.g.D ∨ ¬ Visible hf σ t) := fun h => h.elim hD fun h => h (.root (.inl (by omega)))
  have hlaid := AllocView.LaidOff.clearThunkSlot hl hX ht hw hz
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  have hss := SlotStore.thunkClaim (size := size) hc
  have hact := UpdateAct.store (o := (hdr, .sealed .thunk size [0, c])) hss
  simp only at hact
  rw [thunk_refWord_zero, thunk_refWord hc] at hact
  have hpriv := hd.threadLocal t _ (CallAccessible.of_frame hft) ht hpos
  have hu : UpdateStep A Q' (fun _ => 0) (argRefs [c]) σ.g
      (σ.thunkClaim t hdr size c rd₁).g t (hdr, .sealed .thunk size [0, c]) (hdr, .sealed .thunk size [0, 0]) :=
    { obj := ht, act := hact, guard := hpos, notQ := hnQ, notD := hD, noStale := hst,
      consumed_le := fun _ => Nat.zero_le _,
      recv := .inl (by have := hd.held_ge t; show 0 < σ.g.held t; omega), view := rfl,
      held := (by funext q; simp [RunState.thunkClaim]), ledger := rfl, D := rfl, dels := rfl,
      raw := rfl, resv := rfl, marks := rfl, pend := rfl,
      writes := fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega),
      objAt := fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX,
      padded := fun _ objs sc h => (by cases h) }
  refine .update hu
    (.inr (.inl ⟨size, [0, c], .inr rfl, by omega⟩)) hpriv (fun _ => Nat.zero_le _)
    (by funext q; simp [RunState.thunkClaim]) rfl rfl hidle
    (hu.updateKeeps_of_keepQ (hd.pendWF.getWin_none ht hpos)
      fun _ hu => by simp [ObjBody.stable, ObjBody.refs] at hu)

/-- **The store of `m_value` into a frame-lent thunk the call does not
protect, still unshared**: `OwnStepM.thunkValue` with the thunk outside
`Q` (`hnQ`), its privacy `Discipline.threadLocal`'s at the frame's
root. -/
theorem OwnStepM.thunkValueLent {Q Q' Qm : Nat → Prop} {hf : Nat → Nat} (u : RunState) {t : Nat}
    {hdr : ObjHdr} {size r : Nat} {rd' : ByteReader} (hd : Discipline Q hf u) (hl : u.Laid A hf)
    (hnQ : ¬ Q' t) (hft : 1 ≤ hf t) (ht : u.g.V.heap t = some (hdr, .sealed .thunk size [0, 0]))
    (hr0 : r ≠ 0) (hrw : r < addrSpace) (hpos : isUnshared hdr.rc = true)
    (hm : ∀ q, argRefs [r] q ≤ u.mine q)
    (hw : WritesOnly u.g.rd rd' (t + 8) 8) (hv : WordAt rd' (t + 8) r) (hidle : u.g.CallIdle) :
    OwnStepM A Ψ Q' Qm hf (argRefs [r]) (fun _ => 0) u (u.thunkStore t hdr size r rd') := by
  obtain ⟨-, -, hD, hst⟩ := hd.held_clean (t := t) (by omega)
  have hX : ¬ (t ∈ u.g.D ∨ ¬ Visible hf u t) := fun h => h.elim hD fun h => h (.root (.inl (by omega)))
  have hlaid := AllocView.LaidOff.setThunkValue hl hX ht hw hv hrw
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  have hss := SlotStore.thunkValue (size := size) hr0
  have hact := UpdateAct.store (o := (hdr, .sealed .thunk size [0, 0])) hss
  simp only at hact
  rw [thunk_refWord_zero, thunk_refWord hr0] at hact
  have hpriv := hd.threadLocal t _ (CallAccessible.of_frame hft) ht hpos
  have hu : UpdateStep A Q' (argRefs [r]) (fun _ => 0) u.g
      (u.thunkStore t hdr size r rd').g t (hdr, .sealed .thunk size [0, 0]) (hdr, .sealed .thunk size [r, 0]) :=
    { obj := ht, act := hact, guard := hpos, notQ := hnQ, notD := hD, noStale := hst,
      consumed_le := fun q => Nat.le_trans (hm q) (Nat.le_trans (Nat.le_add_right _ _) (hd.held_ge q)),
      recv := .inl (by have := hd.held_ge t; have := hm t; omega),
      view := rfl, held := (by funext q; simp [RunState.thunkStore]), ledger := rfl, D := rfl,
      dels := rfl, raw := rfl, resv := rfl, marks := rfl, pend := rfl,
      writes := fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega),
      objAt := fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX,
      padded := fun _ objs sc h => (by cases h) }
  refine .update hu
    (.inr (.inl ⟨size, [0, 0], .inr rfl, by omega⟩)) hpriv hm
    (by funext q; simp [RunState.thunkStore]) rfl rfl hidle
    (hu.updateKeeps_of_keepQ (hd.pendWF.getWin_none ht hpos)
      fun _ hu => by simp [ObjBody.stable, ObjBody.refs] at hu)

/-! ## A return at which the thunk is still unshared -/

/-- **`ThunkForce.ownRunLent` under `ForceDomW`** (FORCE-WORD-BOUND): the
canonical form, the result's word derived (`ApplyAux.nestRunWord`, the
closure a field of the thunk); `ThunkForce.ownRunLent` is its
compatibility form. -/
theorem ThunkForce.ownRunLentW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDomW A Ψ Q hf S E σ t)
    (hu' : ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  obtain ⟨hpos, hrest⟩ := hdom hdr size c ht
  have hAD := hrest rd₁ hw1 hz1
  -- the claim
  have hs1 : OwnStep A Ψ Q hf _ _ σ (σ.thunkClaim t hdr size c rd₁) :=
    OwnStepM.thunkClaimLent (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) σ hd hl htQ hft ht hc0
      hpos hw1 hz1 hidle
  obtain ⟨-, hd₁, -⟩ := OwnStep.discipline hs1 hd
  have hl₁ := hs1.laid hd hl
  have ht₁ := hs1.tokens hl htk
  -- the application
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ (σ.thunkClaim t hdr size c rd₁).mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
    simp [RunState.thunkClaim, resultRefs, box_isScalar]
  obtain ⟨hrc, c₂, p₂, u, hrun, huV, hurd, hum, huhf, hui, -⟩ :=
    ApplyAux.nestRunWord (Ψ := Ψ) (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      (σ.thunkClaim t hdr size c rd₁) happ.2 hAD hd₁ hl₁ ht₁ hidle hargs
  have hcA : c < addrSpace := hd.thunk_closure_lt_held hl (by omega) ht
  have hsc : IsScalar r → r < addrSpace := fun _ => hrc.elim (fun e => e ▸ hcA) id
  replace hrun := hrun.of_above
  obtain ⟨hdu, -, -, -, -⟩ := GRun.call hrun hd₁
  have hlu := GRun.laid hrun hd₁ hl₁
  have htu := GRun.tokens hrun hd₁ hl₁ ht₁
  have hmu : ∀ q, u.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e] at this
    simp only [RunState.thunkClaim] at this
    omega
  have ht2' : u.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) := by rw [huV]; exact ht2
  have hpos₂ : isUnshared hdr₂.rc = true := hu' _ (AllocView.setThunk_heap_self _ _ _ _ _ _)
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdu hlu (fun q => by rw [hmu q]; omega)
    hsc
  have hR₁ : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ u := .own hs1 hrun
  -- the store
  have hs3 : OwnStep A Ψ Q hf _ _ u _ :=
    OwnStepM.thunkValueLent (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) u hdu hlu htQ hft ht2' hr0
      hrw hpos₂ (fun q => by rw [argRefs_singleton, hmu q]; omega) (by rw [hurd]; exact hw2) hv2 hui
  obtain ⟨-, hd₃, -⟩ := OwnStep.discipline hs3 hdu
  have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ _ := hR₁.append (.own hs3 (.done _))
  have hm₃ : (u.thunkStore t hdr₂ size r rd').mine = σ.mine := by
    funext q
    simp only [RunState.thunkStore, hmu q, argRefs_singleton]
    omega
  exact ⟨_, _, _, hR, by simp [RunState.thunkStore, huV], rfl, hm₃,
    by simp [RunState.thunkStore, huhf, RunState.thunkClaim], hd₃, hs3.laid hdu hlu,
    hs3.tokens hlu htu, hui⟩

/-- **The forcing of a frame-lent thunk the call does not protect, as one
run of the caller's** (FORCE-ORDER, the unshared return): the claim
(`OwnStepM.thunkClaimLent`), the application (`ApplyAux.nestRun`, under
the merged `ForceDom` for a `Q` without the thunk, so the closure's
contract may mark it), and the single-threaded store
(`OwnStepM.thunkValueLent`), at a selected outcome at which the thunk
is still unshared (`hu'`; a return at which the code shared it is
`ThunkForce.ownRunLentShared`'s). The run ends with the call holding
what it held, at the outcome's view and bytes, in a laid-out state of
the discipline with well-formed tokens, idle. -/
theorem ThunkForce.ownRunLent {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkForce S E t σ.g.V σ.g.rd (.ok (r, V', rd'))) (hdom : ForceDom A Ψ Q hf S E σ t)
    (hu' : ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle :=
  ThunkForce.ownRunLentW σ h hdom.toW hu' hd hl htk hidle htQ hft

/-- **`ThunkGetAny.ownRunLent` under `ForceDomW`** (FORCE-WORD-BOUND): the
canonical form, the result's word derived (`ApplyAux.nestRunWord`, the
closure a field of the thunk); `ThunkGetAny.ownRunLent` is its
compatibility form. The forcing's premises (`htQ`, the frame's loan
`hft`), like `hu'`, are asked only of an unforced thunk: the forced
branch, a read with no step, uses neither. -/
theorem ThunkGetAny.ownRunLentW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDomW A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → ¬ Q t)
    (hft : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle := by
  obtain ⟨hdr, size, v, c, ht, h⟩ := h
  by_cases hv : v = 0
  · subst hv
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    exact ThunkForce.ownRunLentW σ h (hdom hdr size c ht) (hu' ⟨hdr, size, c, ht⟩) hd hl htk hidle
      (htQ ⟨hdr, size, c, ht⟩) (hft ⟨hdr, size, c, ht⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨-, -, -, -, -, rfl, rfl⟩ := h
    exact ⟨_, _, σ, .done σ, rfl, rfl, rfl, rfl, hd, hl, htk, hidle⟩

/-- **`lean_thunk_get(t)` on a frame-lent thunk the call does not
protect, as one run of the caller's** (`ThunkGetAny`): a forced thunk's
value read, with no step; an unforced one's forcing
(`ThunkForce.ownRunLent`, the thunk unshared at the selected outcome
when it was unforced, `hu'`). -/
theorem ThunkGetAny.ownRunLent {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V' : AllocView} {rd' : ByteReader}
    (h : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V', rd')))
    (hdom : ∀ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      ForceDom A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V'.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle :=
  ThunkGetAny.ownRunLentW σ h (fun hdr size c ht => (hdom hdr size c ht).toW) hu' hd hl htk hidle
    (fun _ => htQ) (fun _ => hft)

/-- **`lean_thunk_get_own(t)` on a frame-lent thunk the call does not
protect, as one run of the caller's, under `ThunkGetOwnDomW`**
(FORCE-W-DOMAIN): the canonical form of `ThunkGetOwn.ownRunLent`, at the
selected get (`hget`) and increment (`hinc`). The forcing's premises
(`hforce`: the discipline, the layout and well-formed tokens; the thunk
unprotected, `htQ`; the frame's loan, `hft`; unshared at the selected
outcome, `hu'`) are asked only of an unforced thunk, whose forcing
(`ThunkForce.ownRunLentW`) is followed by the result's increment, its
domain through the stored thunk at the frame's root
(`Discipline.incDomain_reach`) and `ThunkGetOwnDomW`'s clause. A cached
read is the increment alone: its invariant (`hinv`) asked of a forced
thunk, the result's own increment domain (`hcount`, `hreach`) of a
forced thunk whose value is a heap object. The discipline, the layout
and the tokens are returned conditionally: the discipline where it held
at entry, the layout where the discipline and the layout did, the
tokens where they did.
`ThunkGetOwn.ownRunLent` recovers its conclusion as it is: its
discipline, layout and tokens give `hforce`, `hinv` and the returned
ones, the frame's loan the result's domain
(`Discipline.incDomain_reach`), its `¬ Q t` the domain
(`ThunkGetOwnDom.toW_unprot`). -/
theorem ThunkGetOwn.ownRunLentW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {Vget V' : AllocView} {rdget rd' : ByteReader}
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, Vget, rdget)))
    (hinc : Inc r Vget rdget (.ok (V', rd')))
    (hdom : ThunkGetOwnDomW A Ψ Q Q hf S E σ t r Vget)
    (hidle : σ.g.CallIdle)
    (hforce : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      Discipline Q hf σ ∧ σ.Laid A hf ∧ σ.g.TokensOK)
    (hinv : ThunkGetPre t σ.g.V → σ.g.Inv)
    (hcount : (∃ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) ∧ v ≠ 0 ∧
      ¬ IsScalar v) → r ∉ σ.g.D ∧ CountWordAt A σ.g.V σ.g.rd r ∧ IncCountApart σ.g.V r)
    (hreach : (∃ hdr size v c, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) ∧ v ≠ 0 ∧
      ¬ IsScalar v) → CallAccessible hf σ r)
    (htQ : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → ¬ Q t)
    (hft : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) → 1 ≤ hf t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, Vget.heap t = some o → isUnshared o.1.rc = true) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ u.g.Inv ∧ u.g.CallIdle ∧
      (Discipline Q hf σ → Discipline Q hf u) ∧ (Discipline Q hf σ → σ.Laid A hf → u.Laid A hf) ∧
      (σ.g.TokensOK → u.g.TokensOK) := by
  have hget' := hget
  obtain ⟨hdr, size, v, c, ht, hif⟩ := hget'
  by_cases hv : v = 0
  · subst hv
    have hu : ∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) := ⟨hdr, size, c, ht⟩
    obtain ⟨hd, hl, htk⟩ := hforce hu
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hif
    obtain ⟨c₁, p₁, u, hrun, huV, hurd, hum, huhf, hdu, hlu, htu, hui⟩ :=
      ThunkForce.ownRunLentW σ hif hdom.1 (hu' hu) hd hl htk hidle (htQ hu) (hft hu)
    have htu' : CallAccessible hf u t := CallAccessible.of_frame (hft hu)
    -- the stored thunk refers to the result; its clause on `Q` is the domain's
    have hdomR : ¬ IsScalar r → r ∉ u.g.D ∧ CountWordAt A u.g.V u.g.rd r ∧ IncCountApart u.g.V r ∧
        CallAccessible hf u r ∧ (Q r → ∀ o, u.g.V.heap r = some o → o.1.rc ≤ 0) := by
      intro hs
      obtain ⟨hdr', size', c', ht', -, rd₂, hw₂, hz₂, V₂, rd₃, hdr₂, happ, -, hV₁, -, -⟩ := hif
      rw [ht] at ht'; cases ht'
      have hr0 : r ≠ 0 := by
        have hinc' := hinc
        simp only [Inc, hs, ite_false] at hinc'
        obtain ⟨o, ho, -⟩ := hinc'
        rw [← huV] at ho
        exact (hlu.1.ok ho).1.1
      obtain ⟨k1, k2, k3, k4⟩ := hdu.incDomain_reach (w := r) hlu htu'
        (by rw [huV, hV₁]; exact AllocView.setThunk_heap_self _ _ _ _ _ _)
        (by simp [ObjBody.refs, hs, hr0])
      exact ⟨k1, k2, fun _ _ _ => k3, k4, fun hq o ho => hdom.2 hs hq o (by rw [← huV]; exact ho)⟩
    obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, hwinv, hwi, -, -, htoks⟩ :=
      OwnStepM.incRunKeep (Q := Q) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) u
        (by rw [huV, hurd]; exact hinc) hdu.inv hui hdomR
    have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ w := hrun.append hrun₂
    exact ⟨_, _, w, hR, hwV, hwrd, fun q => by rw [hwm, hum], by rw [hwhf, huhf], hwinv, hwi,
      fun hd' => (GRun.call hR hd').1, fun hd' hl' => GRun.laid hR hd' hl', fun _ => htoks htu⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hif
    obtain ⟨hdr', size', c', ht', hr0, rfl, rfl⟩ := hif
    have hpre : ThunkGetPre t σ.g.V := ⟨hdr', size', r, c', ht', hr0⟩
    obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, hwinv, hwi, -, -, htoks⟩ :=
      OwnStepM.incRunKeep (Q := Q) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) σ
        hinc (hinv hpre) hidle fun hs =>
          let ⟨k1, k2, k3⟩ := hcount ⟨hdr', size', r, c', ht', hr0, hs⟩
          ⟨k1, k2, k3, hreach ⟨hdr', size', r, c', ht', hr0, hs⟩, fun hq o ho => hdom.2 hs hq o ho⟩
    have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ w := hrun₂
    exact ⟨_, _, w, hR, hwV, hwrd, hwm, hwhf, hwinv, hwi,
      fun hd' => (GRun.call hR hd').1, fun hd' hl' => GRun.laid hR hd' hl', htoks⟩

/-- **`lean_thunk_get_own(t)` on a frame-lent thunk the call does not
protect, as one run of the caller's** (`ThunkGetOwn`'s successful
outcome taken apart, `hu'` of the selected `lean_thunk_get`'s state
`V₁`): `ThunkGetAny.ownRunLent`, then the result's `lean_inc`
(`OwnStepM.incRun`, the result reached through the thunk, at the
frame's root, `Discipline.incDomain_reach`; its clause on `Q`
`ThunkGetOwnDom`'s, whose exception for a result that is the thunk is
idle here, the thunk unprotected). -/
theorem ThunkGetOwn.ownRunLent {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs} {E : RuntimeEnv A}
    (σ : RunState) {t r : Nat} {V₁ V' : AllocView} {rd₁ rd' : ByteReader}
    (hget : ThunkGetAny S E t σ.g.V σ.g.rd (.ok (r, V₁, rd₁))) (hinc : Inc r V₁ rd₁ (.ok (V', rd')))
    (hdom : ThunkGetOwnDom A Ψ Q hf S E σ t)
    (hu' : (∃ hdr size c, σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) →
      ∀ o, V₁.heap t = some o → isUnshared o.1.rc = true)
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.g.V = V' ∧ u.g.rd = rd' ∧ (∀ q, u.mine q = σ.mine q + resultRefs r q) ∧
      u.hfTok = σ.hfTok ∧ Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle := by
  have htσ : CallAccessible hf σ t := CallAccessible.of_frame hft
  have hcached : ∀ {hdr size v c}, σ.g.V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
      ¬ IsScalar v → r ∉ σ.g.D ∧ CountWordAt A σ.g.V σ.g.rd r ∧ σ.g.V.CountApart r ∧
        CallAccessible hf σ r := by
    intro hdr size v c ht hv hs
    obtain ⟨rfl, -, -⟩ := hget.cached ht hv
    exact hd.incDomain_reach hl htσ ht (by simp [ObjBody.refs, hs, hv])
  obtain ⟨c, p, u, hR, hV, hrd, hm, hhf, -, hi, hD, hL, hT⟩ :=
    ThunkGetOwn.ownRunLentW σ hget hinc (hdom.toW_unprot hget htQ) hidle (fun _ => ⟨hd, hl, htk⟩)
      (fun _ => hd.inv)
      (fun ⟨_, _, _, _, ht, hv, hs⟩ =>
        let ⟨k1, k2, k3, _⟩ := hcached ht hv hs
        ⟨k1, k2, fun _ _ _ => k3⟩)
      (fun ⟨_, _, _, _, ht, hv, hs⟩ => (hcached ht hv hs).2.2.2) (fun _ => htQ) (fun _ => hft) hu'
  exact ⟨c, p, u, hR, hV, hrd, hm, hhf, hD hd, hL hd hl, hT htk, hi⟩

/-! ## A return at which the closure's code has shared the thunk -/

/-- **`ThunkForce.ownRunLentSharedWith` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForce.ownRunLentSharedWith` is its compatibility
form. -/
theorem ThunkForce.ownRunLentSharedWithW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    {Pc : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E Pc 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hX : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.g.CallIdle →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → u₀.g.V = V₂ → u₀.g.rd = rd₂ → Pc r u₀ →
        ResultPrivate Q hf r u₀) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) := by
  -- the claim
  have hs1 : OwnStep A Ψ Q hf _ _ σ (σ.thunkClaim t hdr size c rd₁) :=
    OwnStepM.thunkClaimLent (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) σ hd hl htQ hft ht hc
      hpos hw1 hz1 hidle
  obtain ⟨-, hd₁, -⟩ := OwnStep.discipline hs1 hd
  have hl₁ := hs1.laid hd hl
  have ht₁ := hs1.tokens hl htk
  -- the application
  have hargs : ∀ q, argRefs (c :: [box 0]) q ≤ (σ.thunkClaim t hdr size c rd₁).mine q := fun q => by
    rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
    simp [RunState.thunkClaim, resultRefs, box_isScalar]
  obtain ⟨hrc, c₂, p₂, u₀, hrun, huV, hurd, hum, huhf, hui, hPu⟩ :=
    ApplyAux.nestRunWord (Ψ := Ψ) (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      (σ.thunkClaim t hdr size c rd₁) happ.2 hAD hd₁ hl₁ ht₁ hidle hargs
  have hcA : c < addrSpace := hd.thunk_closure_lt_held hl (by omega) ht
  have hsc : IsScalar r → r < addrSpace := fun _ => hrc.elim (fun e => e ▸ hcA) id
  replace hrun := hrun.of_above
  obtain ⟨hd₀, -⟩ := GRun.call hrun hd₁
  have hl₀ := GRun.laid hrun hd₁ hl₁
  have htk₀ := GRun.tokens hrun hd₁ hl₁ ht₁
  have hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q := fun q => by
    have := hum q
    have e : argRefs (c :: [box 0]) q = argRefs [c] q := by
      rw [show c :: [box 0] = [c] ++ [box 0] from rfl, argRefs_append, argRefs_singleton (box 0)]
      simp [resultRefs, box_isScalar]
    rw [e] at this
    simp only [RunState.thunkClaim] at this
    omega
  have ht2' : u₀.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) := by rw [huV]; exact ht2
  -- the result's marking, the thunk kept
  obtain ⟨v, hph, hvm, hvhf, hpub, hkeep⟩ :=
    ThunkForceShared.MarkPhase.of_result_keep (Ψ := Ψ) hd₀ hl₀ hui
      (fun hs => by rw [hmu r]; simp [resultRefs, hs]) (hX u₀ hd₀ hui hmu huV hurd hPu)
  obtain ⟨⟨c₃, p₃, hmk⟩, hvi, -⟩ := hph.run hd₀ hui
  obtain ⟨hdv, -⟩ := GRun.call hmk hd₀
  have hlv := GRun.laid hmk hd₀ hl₀
  have htkv := GRun.tokens hmk hd₀ hl₀ htk₀
  have htv := hkeep t _ ht2' hsh₂
  have hmv : ∀ q, v.mine q = σ.mine q + resultRefs r q := fun q => by rw [hvm, hmu q]
  have hRv : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ v := (GRun.own hs1 hrun).append hmk
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdv hlv (fun q => by rw [hmv q]; omega) hsc
  -- the shared store
  have hw2 : WritesOnly v.g.rd (writeBytes v.g.rd (t + 8) (leBytes 8 r)) (t + 8) 8 := by
    simpa using writeBytes_writesOnly v.g.rd (t + 8) (leBytes 8 r)
  have hs3 : OwnStep A Ψ Q hf _ _ v _ :=
    OwnStepM.thunkValueSharedField (Ψ := Ψ) (A := A) (Q' := Q) (Qm := Q) v hdv hlv htQ
      (CallAccessible.of_frame hft) htv hr0 hrw hsh₂ (fun q => by rw [argRefs_singleton, hmv q]; omega)
      hpub hw2 (writeBytes_bytesAt v.g.rd (t + 8) (leBytes 8 r)) hvi
  obtain ⟨-, hdu, -⟩ := OwnStep.discipline hs3 hdv
  have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ _ := hRv.append (.own hs3 (.done _))
  have hmu' : (v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r))).mine = σ.mine := by
    funext q
    simp only [RunState.thunkStore, hmv q, argRefs_singleton]
    omega
  have hres : ¬ IsScalar r → ∃ o, (v.thunkStore t hdr₂ size r
      (writeBytes v.g.rd (t + 8) (leBytes 8 r))).g.V.heap r = some o ∧ isUnshared o.1.rc = false := by
    intro hs
    by_cases e : r = t
    · subst e
      exact ⟨_, AllocView.setThunk_heap_self _ _ _ _ _ _, hsh₂⟩
    · obtain ⟨ox, hox, hsx⟩ := hpub (by simp [argRefs, hs]) r (.root rfl)
      have hh : (v.g.V.setThunk t hdr₂ size r 0).heap r = some ox := by
        rw [AllocView.setThunk_heap_ne _ _ _ _ _ e]; exact hox
      exact ⟨ox, hh, hsx⟩
  exact ⟨_, _, u₀, v, _, hR, huV, hurd, hph, ⟨_, _, _, _, _, _, hs1, hrun, hs3⟩, htv, rfl, hmu',
    by simp [RunState.thunkStore, hvhf, huhf, RunState.thunkClaim], hdu, hs3.laid hdv hlv,
    hs3.tokens hlv htkv, hvi, hres⟩

/-- **The made-shared frame-lent forcing, at any continuation of the
application from which the result's privacy follows at its end**
(`hX`): the proof of `ThunkForce.ownRunLentShared` and
`ThunkForce.ownRunLentSharedDisjoint`. -/
theorem ThunkForce.ownRunLentSharedWith {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    {Pc : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E Pc 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hX : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.g.CallIdle →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → u₀.g.V = V₂ → u₀.g.rd = rd₂ → Pc r u₀ →
        ResultPrivate Q hf r u₀)
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkForce.ownRunLentSharedWithW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD hX

/-- **`ThunkForce.ownRunLentShared` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForce.ownRunLentShared` is its compatibility
form. -/
theorem ThunkForce.ownRunLentSharedW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  ThunkForce.ownRunLentSharedWithW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD
    (fun _ _ _ _ huV hurd h => h rfl huV hurd)

/-- **The forcing of a frame-lent thunk that the closure's code shares,
as one run of the caller's, in the runtime's order** (FORCE-ORDER, the
made-shared return): `lean_thunk_get_core` (object.cpp:550-584) claims
the closure (`OwnStepM.thunkClaimLent`), applies it
(`ApplyAux.nestRun`, from the claim's state, by the closure's contract,
its continuation the result's privacy at the selected outcome,
`ResultPrivate`), the code sharing the thunk inside the application
(`hsh₂`: say it stores an object reaching the thunk into a
multi-threaded ref, whose swap marks it, the thunk unprotected,
`¬ Q t`), then re-reads `!is_unshared(t)` (object.cpp:569), runs the
result's `mark_mt` (`ThunkForceShared.MarkPhase`, derived,
`ThunkForceShared.MarkPhase.of_result_keep`, keeping the shared thunk)
and the shared store (`OwnStepM.thunkValueSharedField`, the thunk
reached at the frame's root). The phases are linked in the conclusion:
the claim's step from `σ`, the application's run from it to `u₀`, the
marking from `u₀` to `v`, the store's step from `v` to `u`. The run ends
with the call holding what it held, the thunk forced to `r` with the
header the application left, in a laid-out state of the discipline
with well-formed tokens, idle. A return at which the thunk is still
unshared is `ThunkForce.ownRunLent`'s; each theorem lifts its kind of
return when that branch's own premises hold there (here the
application's domain with the result's privacy at this outcome, which a
shared return does not meet when its result's `MarkSet` meets `Q`).
`ThunkForceShared.mixedRunApply` applies the closure after a walk
instead, from the walk's end. -/
theorem ThunkForce.ownRunLentShared {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkForce.ownRunLentSharedW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD

/-- **`ThunkForce.ownRunLentSharedDisjoint` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForce.ownRunLentSharedDisjoint` is its
compatibility form. -/
theorem ThunkForce.ownRunLentSharedDisjointW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  ThunkForce.ownRunLentSharedWithW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD
    (fun _ hd₀ hi₀ hm₀ huV hurd h => ResultPrivate.of_threadLocal hd₀ hi₀
      (fun hs => Nat.lt_of_lt_of_le (by rw [hm₀ r]; simp [resultRefs, hs]) (Nat.le_add_right _ _))
      (h rfl huV hurd))

/-- **`ThunkForce.ownRunLentShared` with the result's continuation its
`MarkSet`'s disjointness from `Q`**: the rest of `ResultPrivate` is
derived at the application's end (`ResultPrivate.of_threadLocal`). -/
theorem ThunkForce.ownRunLentSharedDisjoint {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkForce.ownRunLentSharedDisjointW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂
    hAD

/-- **`ThunkGetAny.ownRunLentShared` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkGetAny.ownRunLentShared` is its compatibility
form. -/
theorem ThunkGetAny.ownRunLentSharedW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  ThunkForce.ownRunLentSharedW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD

/-- **`lean_thunk_get(t)` on an unforced frame-lent thunk that the
closure's code shares**: `ThunkForce.ownRunLentShared` for
`ThunkGetAny`'s callers (an unforced thunk's `lean_thunk_get` is
`lean_thunk_get_core`, lean.h:1744-1748). -/
theorem ThunkGetAny.ownRunLentShared {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (cr pr : Nat → Nat) (u₀ v u : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) cr pr σ u ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      (∃ c₁ p₁ c₂ p₂ c₃ p₃ : Nat → Nat, OwnStep A Ψ Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁) ∧
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀ ∧
        OwnStep A Ψ Q hf c₃ p₃ v u) ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      u.mine = σ.mine ∧ u.hfTok = σ.hfTok ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      (¬ IsScalar r → ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :=
  have _ := hsc
  ThunkGetAny.ownRunLentSharedW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD

/-- **`ThunkGetOwn.ownRunLentSharedInc` at any continuation of the application that gives the
result's privacy at its end** (FORCE-W-DOMAIN): `hX` turns the
continuation `Pc`, at the application's end (a state of the
discipline, idle, the call holding the result), into `ResultPrivate`.
`ThunkGetOwn.ownRunLentSharedIncW` takes `MarkSet` disjointness from `Q` (`ResultPrivate.of_threadLocal`),
`ThunkGetOwn.ownRunLentSharedInc` `ResultPrivate` itself. -/
theorem ThunkGetOwn.ownRunLentSharedIncWithW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    {Pc : Nat → RunState → Prop}
    (hAD : ApplyDom A Ψ Q Q hf S E Pc 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hX : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.g.CallIdle →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → u₀.g.V = V₂ → u₀.g.rd = rd₂ → Pc r u₀ →
        ResultPrivate Q hf r u₀) :
    ∃ (c₀ p₀ c p : Nat → Nat) (u w : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₀ p₀ σ u ∧
      u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      (∃ c' p' : Nat → Nat, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c' p' u w) ∧
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ w ∧
      Inc r u.g.V u.g.rd (.ok (w.g.V, w.g.rd)) ∧
      (∀ q, w.mine q = σ.mine q + resultRefs r q) ∧
      w.hfTok = σ.hfTok ∧ Discipline Q hf w ∧ w.Laid A hf ∧ w.g.TokensOK ∧ w.g.CallIdle := by
  obtain ⟨c₀, p₀, -, v, u, hrun, -, -, -, -, -, hu, hum, huhf, hdu, hlu, -, hui, hres⟩ :=
    ThunkForce.ownRunLentSharedWithW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD hX
  have hut : u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) := by
    rw [hu]; exact AllocView.setThunk_heap_self _ _ _ _ _ _
  -- the increment, constructed
  have hI : ∃ V' rd', Inc r u.g.V u.g.rd (.ok (V', rd')) := by
    by_cases hs : IsScalar r
    · exact ⟨u.g.V, u.g.rd, by simp [Inc, hs]⟩
    · obtain ⟨o, ho, -⟩ := hres hs
      refine ⟨{ u.g.V with heap := u.g.V.heap.setRc r (incRefN o.1.rc 1) },
        writeBytes u.g.rd r (rcBytes (incRefN o.1.rc 1)), ?_⟩
      simp only [Inc, hs, ite_false]
      exact ⟨o, ho, rfl, fun x hx => writeBytes_writesOnly _ r _ x (by simpa [rcBytes] using hx),
        writeBytes_bytesAt _ _ _⟩
  obtain ⟨V', rd', hI⟩ := hI
  -- its domain: the result, shared, reached through the thunk
  have hdomR : ¬ IsScalar r → r ∉ u.g.D ∧ CountWordAt A u.g.V u.g.rd r ∧ u.g.V.CountApart r ∧
      CallAccessible hf u r ∧ (Q r → ∀ o, u.g.V.heap r = some o → o.1.rc ≤ 0) := fun hs => by
    obtain ⟨o, ho, hsh⟩ := hres hs
    have hr0 : r ≠ 0 := (hlu.1.ok ho).1.1
    obtain ⟨h1, h2, h3, h4⟩ :=
      hdu.incDomain_reach (w := r) hlu (CallAccessible.of_frame hft) hut (by simp [ObjBody.refs, hs, hr0])
    refine ⟨h1, h2, h3, h4, fun _ o' ho' => ?_⟩
    rw [ho] at ho'; cases ho'
    simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hsh
    omega
  obtain ⟨c₂, p₂, w, hrun₂, hwV, hwrd, hwm, -, hwhf, -, hwi⟩ :=
    OwnStepM.incRun (Q := Q) (Qm := Q) (hf := hf) (env := OtherStep A Ψ Q hf) u hI hdu.inv hui hdomR
  have hR : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) _ _ σ w := hrun.append hrun₂
  have hmw : ∀ q, w.mine q = σ.mine q + resultRefs r q := fun q => by rw [hwm, hum]
  obtain ⟨hdw, -⟩ := GRun.call hR hd
  exact ⟨c₀, p₀, _, _, u, w, hrun, hut, ⟨_, _, hrun₂⟩, hR, by rw [hwV, hwrd]; exact hI, hmw,
    by rw [hwhf, huhf], hdw, GRun.laid hR hd hl, GRun.tokens hR hd hl htk, hwi⟩


/-- **`ThunkGetOwn.ownRunLentSharedInc` with its result's word derived and its continuation
the result's `MarkSet` disjointness from `Q`** (FORCE-W-DOMAIN): the
canonical form, without the premise that a scalar result is below
`addrSpace` (`ApplyAux.nestRunWord` and the layout give it), and
asking of the application's continuation only that the result's
marking set avoid `Q`: the rest of `ResultPrivate` is derived at the
application's end (`ResultPrivate.of_threadLocal`), as
`ThunkForce.ownRunLentSharedDisjointW` does. `ThunkGetOwn.ownRunLentSharedInc` is its
compatibility form through `ThunkGetOwn.ownRunLentSharedIncWithW`, its conclusion recovered as
it is, the premise `hsc` unused. -/
theorem ThunkGetOwn.ownRunLentSharedIncW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (c₀ p₀ c p : Nat → Nat) (u w : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₀ p₀ σ u ∧
      u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      (∃ c' p' : Nat → Nat, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c' p' u w) ∧
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ w ∧
      Inc r u.g.V u.g.rd (.ok (w.g.V, w.g.rd)) ∧
      (∀ q, w.mine q = σ.mine q + resultRefs r q) ∧
      w.hfTok = σ.hfTok ∧ Discipline Q hf w ∧ w.Laid A hf ∧ w.g.TokensOK ∧ w.g.CallIdle :=
  ThunkGetOwn.ownRunLentSharedIncWithW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD
    (fun _ hd₀ hi₀ hm₀ huV hurd h => ResultPrivate.of_threadLocal hd₀ hi₀
      (fun hs => Nat.lt_of_lt_of_le (by rw [hm₀ r]; simp [resultRefs, hs]) (Nat.le_add_right _ _))
      (h rfl huV hurd))

/-- **`lean_thunk_get_own(t)` on an unforced frame-lent thunk that the
closure's code shares, its `lean_inc` taken**: the forcing's run
(`ThunkForce.ownRunLentShared`) to the store's state `u`, the thunk
forced to the result there, and at `u` the result's increment succeeds
(a scalar's a no-op; a heap result's, live and shared there, `Inc`'s
count update, which for a persistent or frozen count writes the count
unchanged, `incRefN`, the reference acquired all the same,
`OwnStepM.incRun`, the result reached through the thunk at the frame's
root), the run extending from `u` through it to one ending holding the
returned reference. -/
theorem ThunkGetOwn.ownRunLentSharedInc {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat} {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader}
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (htQ : ¬ Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader} {hdr₂ : ObjHdr}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (ht2 : V₂.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (c₀ p₀ c p : Nat → Nat) (u w : RunState),
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₀ p₀ σ u ∧
      u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      (∃ c' p' : Nat → Nat, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c' p' u w) ∧
      GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ w ∧
      Inc r u.g.V u.g.rd (.ok (w.g.V, w.g.rd)) ∧
      (∀ q, w.mine q = σ.mine q + resultRefs r q) ∧
      w.hfTok = σ.hfTok ∧ Discipline Q hf w ∧ w.Laid A hf ∧ w.g.TokensOK ∧ w.g.CallIdle :=
  have _ := hsc
  ThunkGetOwn.ownRunLentSharedIncWithW σ hd hl htk hidle htQ hft ht hc hpos hw1 hz1 happ ht2 hsh₂ hAD
    (fun _ _ _ _ huV hurd h => h rfl huV hurd)

end LeanObjectModel
