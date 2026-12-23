/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnForce
public import LeanObjectModel.MarkMtCall

/-!
# Forcing a shared thunk among other threads (milestone 5)

`lean_thunk_get_core(t)` (v4.38.0-rc1, object.cpp:550-584) on a shared
thunk (`is_unshared` false: a multi-threaded count above
`LEAN_RC_STUCK_ST`, or a persistent one) takes the atomic path:
1. `m_closure` is exchanged with null; the thread that reads a non-null
   closure wins (`OwnStepM.thunk`, its claim `SlotWrite.thunkClaim`);
2. the winner applies the closure (`lean_apply_1(c, lean_box(0))`),
   marks the result multi-threaded (`lean_mark_mt`, the call's own
   marking, `MarkMtCall.realize_ret`) and stores it in `m_value`
   (`OwnStepM.thunk`, its publication `SlotWrite.thunkValue`);
3. a thread that reads a null closure waits until `m_value` is non-null
   (another thread's publication, `EnvStepP.write`), then reads it.

The winner's thunk stays protected for the whole run (`Q t`, lent by the
caller's frame, `1 ≤ hf t`), outside the protected objects of the call's
own steps, as in `ThunkForce.ownRun`: no other thread's step changes its
slots (`EnvStepP.write`, `EnvStepP.slot` and `UpdateStep` ask `¬ Q`), and
its count moves only as `RelyCount` allows another thread's increments
and drops of a multi-threaded count. A waiter's thunk is not protected:
another thread publishes it (`EnvStepP.write` on a shared thunk the
caller retains).

- `OwnStepM.thunkClaimShared`, `OwnStepM.thunkValueShared`: the claim and
  the publication as own steps;
- `ThunkForceShared.winnerRun`: claim, a run of the call (the
  application, the result's marking), publication, as one run;
- `ThunkForceShared.winnerRun_marked`: the same, the marking's run given
  as `MarkMtCall.realize_ret` takes it, with its `MarkMtCall.Ret`;
- `ThunkForceShared.ownRun`: the same, its middle run the closure's
  application by its contract (`ApplyAux.nestRun`) and then the
  result's marking, given at every application end
  (`ThunkForceShared.ownRunWith`: the same with any continuation of the
  application, the marking given where it holds;
  `ThunkForceShared.ownRunPrivate`, `MarkPublish.lean`: the marking
  derived from the result's privacy);
- `ThunkForceShared.waiterRun`: a waiter's run, the other threads' steps
  alone, ending at the published value;
- `ThunkForceShared.ownRunAt`: the same at a given application end, its
  run and the result's marking from there given;
- `ThunkForceShared.MarkPhase`: the result's marking, none or the call's
  own `lean_mark_mt` rooted at the result;
- `ThunkForceShared.Outcome`: the two paths, each with its witness, as one
  relation.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

theorem thunk_refs_count_claim {size c : Nat} (hc : c ≠ 0) (y : Nat) :
    (ObjBody.sealed .thunk size [0, c]).refs.count y = argRefs [c] y := by
  simp only [ObjBody.refs, argRefs, List.filter_cons, List.filter_nil]
  by_cases hs : IsScalar y <;> by_cases e : y = c <;> (try subst e) <;> (repeat' split) <;>
    simp_all [List.count_singleton] <;> (try intro h) <;> (try exact e h.symm) <;> (try exact e h)

theorem thunk_refs_count_value {size r : Nat} (hr : r ≠ 0) (y : Nat) :
    (ObjBody.sealed .thunk size [r, 0]).refs.count y = argRefs [r] y := by
  simp only [ObjBody.refs, argRefs, List.filter_cons, List.filter_nil]
  by_cases hs : IsScalar y <;> by_cases e : y = r <;> (try subst e) <;> (repeat' split) <;>
    simp_all [List.count_singleton] <;> (try intro h) <;> (try exact e h.symm) <;> (try exact e h)

theorem thunk_refs_count_empty {size : Nat} (y : Nat) :
    (ObjBody.sealed .thunk size [0, 0]).refs.count y = 0 := by
  simp [ObjBody.refs]

/-- A shared count stays shared under another thread's moves
(`RelyCount`): a multi-threaded one above the stuck band stays there,
any other is unchanged. -/
theorem RelyCount.shared {held : Nat} {rc rc' : Int} (h : RelyCount held rc rc')
    (hs : isUnshared rc = false) : isUnshared rc' = false := by
  unfold RelyCount at h
  simp only [isUnshared, Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt,
    Int.not_le] at hs ⊢
  split at h
  · omega
  · subst h; exact hs

/-- **A shared object stays shared along a `SharedRun`**: an in-place
step keeps a shared count shared (`InPlaceRun.shared`), the call's own
marking takes only an unshared one (`LentMark`), a `Rely` step's count
moves as `RelyCount` moves it (`RelyCount.shared`), and another thread's
write keeps the header (`SharedWrite`). -/
theorem SharedRun.shared {lent : Bool} {held : Nat} {o o' : Obj} (h : SharedRun lent held o o')
    (hs : isUnshared o.1.rc = false) : isUnshared o'.1.rc = false := by
  induction h with
  | refl => exact hs
  | @step o o₁ o₂ hst _ ih =>
    refine ih ?_
    rcases hst with hst | ⟨e, -, -⟩
    · cases lent
      · exact RelyCount.shared hst.2.2.2.2 hs
      · rcases hst with hst | ⟨hu, -, -⟩
        · exact InPlaceRun.shared (.step hst (.refl _)) hs
        · rw [hs] at hu; cases hu
    · rw [e]; exact hs

/-- **Protecting one more object the caller's frame holds**, for a
forcing: an idle call's discipline for `Q` is one for `Q` and `t`, given
its count shared. The rest follows:
`t` is held by the frame, so allocated, off the deletion list, a root of
what the frame retains, and visible to an idle call, so reserved and
marked by no marking. A caller protects a shared thunk only for its own
forcing (`ThunkForceShared.winnerRun`): before its claim another thread
may claim and publish it, which a waiter's run admits (`t` unprotected). -/
theorem Discipline.protect {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} (hd : Discipline Q hf s)
    {t : Nat} (hft : 1 ≤ hf t) (_hidle : s.g.CallIdle)
    (hsh : ∀ o, s.g.V.heap t = some o → isUnshared o.1.rc = false)
    (hnw : ∀ w b l, PendingOp.refGet t w b l ∉ s.g.pend := by
      first | (apply GState.noWindow_of_nil; rfl) | intro _ _ _ h; simp at h) :
    Discipline (fun a => Q a ∨ a = t) hf s := by
  obtain ⟨-, hsome, hD, -⟩ := hd.held_clean (t := t) (by omega)
  have hca : CallAccessible hf s t := .root (.inl (by omega))
  refine { hd with
    present := fun a ha => ha.elim (hd.present a) fun e => e ▸ hsome
    notDeleting := fun a ha => ha.elim (hd.notDeleting a) fun e => e ▸ hD
    retained := fun a o ha => ha.elim (hd.retained a o) fun e _ _ => e ▸ .root hft
    owned := fun a o ha => ha.elim (hd.owned a o) fun e ho hu => by
      subst e; rw [hsh o ho] at hu; cases hu
    reserved := fun x hx => ?_
    markedHidden := fun x hx => ?_
    winNotQ := fun x w b l hm hq => hq.elim (hd.winNotQ x w b l hm) fun e => hnw w b l (e ▸ hm) }
  · obtain ⟨h1, h2, h3⟩ := hd.reserved x hx
    refine ⟨h1, fun hc h => h.elim (h2 hc) fun e => ?_, h3⟩
    subst e; exact h1 hc hca.visible
  · obtain ⟨h1, h2, h3, h4⟩ := hd.markedHidden x hx
    refine ⟨h1, fun hc h => h.elim (h2 hc) fun e => ?_, h3, h4⟩
    subst e; exact h1 hc hca

/-- **Protecting one more object the caller's frame holds, at a nonzero
count**: `Discipline.protect`, the nonzero count no longer needed (kept
for its callers; before the Q-scoped `skipped` and `undercount` fields
were removed, a persistent `t` with an inherited correction was outside
the discipline). -/
theorem Discipline.protect_nonzero {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) {t : Nat} (hft : 1 ≤ hf t) (hidle : s.g.CallIdle)
    (hnz : ∀ o, s.g.V.heap t = some o → o.1.rc ≠ 0)
    (hsh : ∀ o, s.g.V.heap t = some o → isUnshared o.1.rc = false)
    (hnw : ∀ w b l, PendingOp.refGet t w b l ∉ s.g.pend := by
      first | (apply GState.noWindow_of_nil; rfl) | intro _ _ _ h; simp at h) :
    Discipline (fun a => Q a ∨ a = t) hf s :=
  have _ := hnz
  hd.protect hft hidle hsh hnw

/-- **The exchange of `m_closure` with null on a shared thunk** (the
winner's claim, `lean_thunk_get_core`'s atomic exchange, object.cpp:551)
as an own step: a slot write of the thunk, lent by the caller's frame,
outside the protected objects of the call's own steps, the closure's
reference the call's. -/
theorem OwnStepM.thunkClaimShared {Q Qm : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (hft : 1 ≤ hf t) (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz : WordAt rd₁ (t + 16) 0) (hidle : σ.g.CallIdle) :
    OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Qm hf (fun _ => 0) (argRefs [c]) σ
      (σ.thunkClaim t hdr size c rd₁) := by
  obtain ⟨-, -, hD, hst⟩ := hd.held_clean (t := t) (by omega)
  have hX : ¬ (t ∈ σ.g.D ∨ ¬ Visible hf σ t) := fun h => h.elim hD fun h => h (.root (.inl (by omega)))
  have hlaid := AllocView.LaidOff.clearThunkSlot hl hX ht hw hz
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  exact .thunk (o := (hdr, .sealed .thunk size [0, c])) (b := .sealed .thunk size [0, 0]) ht
    (.thunkClaim hc) ⟨size, _, rfl⟩ hsh (fun h => h.2 rfl) hD hst (.root (.inl (by omega))) rfl
    (fun y => (thunk_refs_count_empty y).symm) (fun y => (thunk_refs_count_claim hc y).symm)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (by funext q; simp [RunState.thunkClaim])
    (by funext q; simp [RunState.thunkClaim]) (fun _ _ hz => absurd hz (Nat.lt_irrefl 0))
    rfl rfl rfl rfl rfl rfl
    (fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega))
    (fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX)
    (.inr fun h => by simp at h; exact hc h.symm) rfl rfl hidle rfl

/-- **The store of `m_value` on a shared thunk** (the winner's
publication, object.cpp:573) as an own step: a slot write of the lent
thunk, both slots null, its value set to the result `r`, the call's
reference passing to the thunk. What a heap result `r` reaches by
owning edges (none for a scalar, `0 < argRefs [r] r`) is shared (`hpub`, `lean_mark_mt`'s result: the call's marking,
`ThunkForceShared.winnerRun_marked`), whoever holds it: the call and
its caller may keep aliases of an object already multi-threaded. -/
theorem OwnStepM.thunkValueShared {Q Qm : Nat → Prop} {hf : Nat → Nat} (u : RunState) {t : Nat}
    {hdr : ObjHdr} {size r : Nat} {rd' : ByteReader} (hd : Discipline Q hf u) (hl : u.Laid A hf)
    (hft : 1 ≤ hf t) (ht : u.g.V.heap t = some (hdr, .sealed .thunk size [0, 0])) (hr0 : r ≠ 0)
    (hrw : r < addrSpace) (hsh : isUnshared hdr.rc = false) (hm : ∀ q, argRefs [r] q ≤ u.mine q)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)
    (hw : WritesOnly u.g.rd rd' (t + 8) 8) (hv : WordAt rd' (t + 8) r) (hidle : u.g.CallIdle) :
    OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Qm hf (argRefs [r]) (fun _ => 0) u
      (u.thunkStore t hdr size r rd') := by
  obtain ⟨-, -, hD, hst⟩ := hd.held_clean (t := t) (by omega)
  have hX : ¬ (t ∈ u.g.D ∨ ¬ Visible hf u t) := fun h => h.elim hD fun h => h (.root (.inl (by omega)))
  have hlaid := AllocView.LaidOff.setThunkValue hl hX ht hw hv hrw
  have hsz : size = 24 := (hl.1.objAt ht hX).2.1.2.2.2.2.2.2.2.2.1
  refine .thunk (o := (hdr, .sealed .thunk size [0, 0])) (b := .sealed .thunk size [r, 0]) ht
    (.thunkValue hr0) ⟨size, _, rfl⟩ hsh (fun h => h.2 rfl) hD hst (.root (.inl (by omega))) rfl
    (fun y => (thunk_refs_count_value hr0 y).symm) (fun y => (thunk_refs_count_empty y).symm)
    hm (fun q => Nat.le_trans (hm q) (Nat.le_trans (Nat.le_add_right _ _) (hd.held_ge q)))
    (by funext q; simp [RunState.thunkStore]) (by funext q; simp [RunState.thunkStore])
    (fun z x hz hr => ?_) rfl rfl rfl rfl rfl rfl
    (fun x hx => hw x (by simp only [Obj.extent] at hx ⊢; omega))
    (fun _ => hlaid.1.objAt (AllocView.setThunk_heap_self _ _ _ _ _ _) hX)
    (.inr fun h => by simp at h; exact hr0 h) rfl rfl hidle rfl
  have hzr : z = r := by
    simp only [argRefs] at hz; split at hz
    · omega
    · simp only [List.count_singleton] at hz; split at hz <;> simp_all
  subst hzr
  obtain ⟨ox, hox, hs⟩ := hpub hz x hr
  refine ⟨ox, hox, hs, fun hmk => ?_⟩
  refine (hd.markedHidden x hmk).1 (hidle.not_callReserved x) ?_
  exact hr.trans_roots fun q e => .root (.inl (by subst e; have := hm q; omega))

/-- **The winner's forcing of a shared thunk as one run of the
caller's**: from a laid-out state of the discipline with well-formed
tokens, the shared thunk `t` protected (`Q t`) and lent by the caller's
frame (`1 ≤ hf t`), unforced with closure `c`: the claim
(`OwnStepM.thunkClaimShared`), a run of the call among other threads with
the thunk protected (`hmid`: the application of `c` to `lean_box(0)`,
`ApplyAux.nestRun`, and the result's marking, `lean_mark_mt`, ending idle
with the result's reference), and the publication
(`OwnStepM.thunkValueShared`) are one run whose own steps protect `Q` but
the thunk and whose other threads' steps protect `Q`. The thunk at the
run's middle end is derived: still both slots null (no other thread
writes a slot of a protected object), its count still shared (another
thread's increments and drops move it only as `RelyCount` allows,
`RelyCount.shared`). The run ends with the call holding what it held
(the result's reference the thunk's), in a laid-out state of the
discipline with well-formed tokens. -/
theorem ThunkForceShared.winnerRun {Q : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {c₂ p₂ : Nat → Nat} {u : RunState}
    (hmid : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u)
    {r : Nat} (hum : ∀ q, u.mine q = σ.mine q + resultRefs r q) (hui : u.g.CallIdle)
    (hsc : IsScalar r → r < addrSpace)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)
    {rd' : ByteReader} (hw2 : WritesOnly u.g.rd rd' (t + 8) 8) (hv2 : WordAt rd' (t + 8) r) :
    ∃ (c p : Nat → Nat) (hdr₂ : ObjHdr), u.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      isUnshared hdr₂.rc = false ∧
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ
        (u.thunkStore t hdr₂ size r rd') ∧
      (u.thunkStore t hdr₂ size r rd').mine = σ.mine ∧
      (u.thunkStore t hdr₂ size r rd').g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      Discipline Q hf (u.thunkStore t hdr₂ size r rd') ∧ (u.thunkStore t hdr₂ size r rd').Laid A hf ∧
      (u.thunkStore t hdr₂ size r rd').g.TokensOK ∧ (u.thunkStore t hdr₂ size r rd').g.CallIdle := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  -- the claim
  have hs1 := OwnStepM.thunkClaimShared (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hft ht hc hsh hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have hl₁ := hs1.laid (hd.mono hQ₀) hl
  have ht₁ := hs1.tokens hl htk
  -- the run, the thunk protected
  obtain ⟨hdu, -, -, -, hR⟩ := hmid.call hd₁
  have hlu := hmid.laid hd₁ hl₁
  have htu := hmid.tokens hd₁ hl₁ ht₁
  have ht₁t : (σ.thunkClaim t hdr size c rd₁).g.V.heap t = some (hdr, .sealed .thunk size [0, 0]) :=
    AllocView.setThunk_heap_self _ _ _ _ _ _
  obtain ⟨hdr₂, ht2, -, -⟩ := (hR t hQt).1.some ht₁t
  have hsh₂ : isUnshared hdr₂.rc = false := ((hR t hQt).2 _ _ ht₁t ht2).2.shared hsh
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdu hlu (fun q => by rw [hum q]; omega) hsc
  -- the publication
  have hs3 := OwnStepM.thunkValueShared (Ψ := Ψ) (A := A) (Qm := Q) u hdu hlu hft ht2 hr0 hrw hsh₂
    (fun q => by rw [argRefs_singleton, hum q]; omega) hpub hw2 hv2 hui
  obtain ⟨-, hd₃, -, -⟩ := hs3.discipline_mut hQ₀ hM hdu
  refine ⟨_, _, hdr₂, ht2, hsh₂,
    .own hs1 ((hmid.mono (fun _ _ _ _ h => OwnStepM.mono hQ₀ h) (fun _ _ _ _ h => h)).append
      (.own hs3 (.done _))), ?_, by simp [RunState.thunkStore, AllocView.setThunk, LeanHeap.set],
    hd₃, hs3.laid (hdu.mono hQ₀) hlu, hs3.tokens hlu htu, hui⟩
  funext q
  simp only [RunState.thunkStore, hum q, argRefs_singleton]
  omega

/-- **`ThunkForceShared.winnerRun_marked` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace`: the call's marking starts at the
result (`hroot`), a live object at the application's end
(`OwnStepM.markMtCall_start`), whose address the layout puts below the
profile's top. `ThunkForceShared.winnerRun_marked` is its compatibility
form. -/
theorem ThunkForceShared.winnerRun_markedW {Q : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {c₂ p₂ c₃ p₃ c₄ p₄ c₅ p₅ : Nat → Nat} {u₀ s₀ s₁ u : RunState}
    (hApp : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀)
    (hidle₀ : u₀.g.CallIdle) (hst : OwnStep A Ψ Q hf c₃ p₃ u₀ s₀) (hb₀ : ¬ s₀.g.CallIdle)
    (hrun : GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c₄ p₄ s₀ s₁)
    (hfin : OwnStep A Ψ Q hf c₅ p₅ s₁ u) (hui : u.g.CallIdle)
    {r : Nat} (hroot : ∀ rec ∈ s₀.g.marks, rec.byCall = true → rec.root = r) (hum : ∀ q, u.mine q = σ.mine q + resultRefs r q)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)
    {rd' : ByteReader} (hw2 : WritesOnly u.g.rd rd' (t + 8) 8) (hv2 : WordAt rd' (t + 8) r) :
    (∃ M, (∃ rec ∈ s₀.g.marks, rec.byCall = true ∧ rec.root = r ∧ rec.res = M) ∧
      MarkMtCall.Ret u₀.g.V.heap r M u.g.V.heap u.g.rd) ∧
    ∃ (c p : Nat → Nat) (hdr₂ : ObjHdr), u.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      isUnshared hdr₂.rc = false ∧
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ
        (u.thunkStore t hdr₂ size r rd') ∧
      (u.thunkStore t hdr₂ size r rd').mine = σ.mine ∧
      (u.thunkStore t hdr₂ size r rd').g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      Discipline Q hf (u.thunkStore t hdr₂ size r rd') ∧ (u.thunkStore t hdr₂ size r rd').Laid A hf ∧
      (u.thunkStore t hdr₂ size r rd').g.TokensOK ∧ (u.thunkStore t hdr₂ size r rd').g.CallIdle := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  have hsc : IsScalar r → r < addrSpace := fun _ => by
    have hs1 := OwnStepM.thunkClaimShared (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hft ht hc hsh hw1 hz1 hidle
    obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
    have hl₀ := hApp.laid hd₁ (hs1.laid (hd.mono hQ₀) hl)
    obtain ⟨w, M, ⟨rec, hc', hw, -⟩, o, ho, -⟩ := hst.markMtCall_start (hApp.call hd₁).1.inv hidle₀ hb₀
    have hr := List.mem_filter.mp (by rw [hc']; exact List.mem_singleton_self rec)
    have e : w = r := hw ▸ hroot rec hr.1 hr.2
    subst e
    obtain ⟨⟨-, -, htop⟩, h8⟩ := hl₀.1.ok ho
    have := A.top_le
    simp only [addrSpace]; omega
  have hs1 := OwnStepM.thunkClaimShared (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hft ht hc hsh hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have hd₀ := (hApp.call hd₁).1
  refine ⟨?_, ?_⟩
  · obtain ⟨w, M, ⟨rec, hrec, hby, hw, hM'⟩, hRet⟩ :=
      MarkMtCall.realize_ret hd₀ hidle₀ hst hb₀ hrun hfin hui
    have e : w = r := hw ▸ hroot rec hrec hby
    subst e
    exact ⟨M, ⟨rec, hrec, hby, hw, hM'⟩, hRet⟩
  exact ThunkForceShared.winnerRun σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1
    (hApp.append (.own hst ((hrun.mono (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h)).append
      (.own hfin (.done _))))) hum hui hsc hpub hw2 hv2

/-- **The winner's forcing, the result marked by the call's own
`lean_mark_mt`**: `ThunkForceShared.winnerRun`, its middle run the
application (`hApp`, ending idle at `u₀`) and then the call's marking as
`MarkMtCall.realize_ret` takes it (a start, steps that keep the call
marking, a finish back to idle), which gives the marking's
`MarkMtCall.Ret` on the heap at the application's end, for the result
`r` as the marking's root (`hroot`: the call's marking record is the
result's). -/
theorem ThunkForceShared.winnerRun_marked {Q : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {c₂ p₂ c₃ p₃ c₄ p₄ c₅ p₅ : Nat → Nat} {u₀ s₀ s₁ u : RunState}
    (hApp : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀)
    (hidle₀ : u₀.g.CallIdle) (hst : OwnStep A Ψ Q hf c₃ p₃ u₀ s₀) (hb₀ : ¬ s₀.g.CallIdle)
    (hrun : GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
      c₄ p₄ s₀ s₁)
    (hfin : OwnStep A Ψ Q hf c₅ p₅ s₁ u) (hui : u.g.CallIdle)
    {r : Nat} (hroot : ∀ rec ∈ s₀.g.marks, rec.byCall = true → rec.root = r) (hum : ∀ q, u.mine q = σ.mine q + resultRefs r q)
    (hsc : IsScalar r → r < addrSpace)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)
    {rd' : ByteReader} (hw2 : WritesOnly u.g.rd rd' (t + 8) 8) (hv2 : WordAt rd' (t + 8) r) :
    (∃ M, (∃ rec ∈ s₀.g.marks, rec.byCall = true ∧ rec.root = r ∧ rec.res = M) ∧
      MarkMtCall.Ret u₀.g.V.heap r M u.g.V.heap u.g.rd) ∧
    ∃ (c p : Nat → Nat) (hdr₂ : ObjHdr), u.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      isUnshared hdr₂.rc = false ∧
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ
        (u.thunkStore t hdr₂ size r rd') ∧
      (u.thunkStore t hdr₂ size r rd').mine = σ.mine ∧
      (u.thunkStore t hdr₂ size r rd').g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      Discipline Q hf (u.thunkStore t hdr₂ size r rd') ∧ (u.thunkStore t hdr₂ size r rd').Laid A hf ∧
      (u.thunkStore t hdr₂ size r rd').g.TokensOK ∧ (u.thunkStore t hdr₂ size r rd').g.CallIdle :=
  have _ := hsc
  ThunkForceShared.winnerRun_markedW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 hApp hidle₀ hst hb₀
    hrun hfin hui hroot hum hpub hw2 hv2

/-- The other threads' steps alone keep the call's references. -/
theorem GRun.envOnly_mine {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p s s') : s'.mine = s.mine := by
  induction h with
  | done => rfl
  | own hs => exact hs.elim
  | env hs _ ih => rw [ih, hs.mine_eq]

/-- **The result's marking** (derived; `if (!is_unshared(t))
mark_mt(r)`, object.cpp:569-570, the thunk shared): from `u₀`, the
application's end, to `v`, either nothing of the call's
(`lean_mark_mt` returns at once on a scalar or a shared result,
`is_unshared`), the other threads' steps alone meanwhile, or the call's
own marking as `MarkMtCall.realize_ret` takes it, between other
threads' steps alone before it (from `u₀` to `u₁`) and after it (from
`v₁` to `v`: the call preempted before `lean_mark_mt` and after it
returns): a start from idle at `u₁` rooted at `r`, the call's own steps
that keep it marking among other threads', and a finish back to idle
at `v₁`. -/
def ThunkForceShared.MarkPhase (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (r : Nat)
    (u₀ v : RunState) : Prop :=
  ((∃ c p, GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p u₀ v) ∧
      (IsScalar r ∨ ∃ o, u₀.g.V.heap r = some o ∧ isUnshared o.1.rc = false)) ∨
    ∃ (c₁ p₁ c₃ p₃ c₄ p₄ c₅ p₅ c₆ p₆ : Nat → Nat) (u₁ s₀ s₁ v₁ : RunState),
      GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c₁ p₁ u₀ u₁ ∧
      OwnStep A Ψ Q hf c₃ p₃ u₁ s₀ ∧ ¬ s₀.g.CallIdle ∧
      GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (OtherStep A Ψ Q hf)
        c₄ p₄ s₀ s₁ ∧
      OwnStep A Ψ Q hf c₅ p₅ s₁ v₁ ∧ v₁.g.CallIdle ∧
      GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c₆ p₆ v₁ v ∧
      ∀ rec ∈ s₀.g.marks, rec.byCall = true → rec.root = r

/-- The other threads' steps alone keep the call idle. -/
theorem GRun.envOnly_idle {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p s s') (hi : s.g.CallIdle) :
    s'.g.CallIdle := by
  induction h with
  | done => exact hi
  | own hs => exact hs.elim
  | env hs _ ih =>
    refine ih (GState.callIdle_of_filter ?_)
    rw [hs.callMarks]
    exact List.filter_eq_nil_iff.mpr fun r hr => by simp [hi r hr]

/-- A marking phase is a run of the call among other threads. -/
theorem ThunkForceShared.MarkPhase.grun {Q : Nat → Prop} {hf : Nat → Nat} {r : Nat}
    {u₀ v : RunState} (h : ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v) :
    ∃ c p, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p u₀ v := by
  have hE : ∀ {c p : Nat → Nat} {a b : RunState},
      GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p a b →
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p a b :=
    fun he => he.mono (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)
  rcases h with ⟨⟨c, p, he⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he₁, hst, -, hrun, hfin, -, he₆, -⟩
  · exact ⟨c, p, hE he⟩
  · exact ⟨_, _, (hE he₁).append (.own hst ((hrun.mono (fun _ _ _ _ h => h.1)
      (fun _ _ _ _ h => h)).append (.own hfin (hE he₆))))⟩

/-- A marking phase is a run of the call among other threads, ending
idle from idle; one that marks has the marking's `MarkMtCall.Ret` for
the result as root, from the heap at its start `u₁` to the state at its
finish `v₁`. -/
theorem ThunkForceShared.MarkPhase.run {Q : Nat → Prop} {hf : Nat → Nat} {r : Nat}
    {u₀ v : RunState} (h : ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v) (hd : Discipline Q hf u₀)
    (hidle : u₀.g.CallIdle) :
    (∃ c p, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p u₀ v) ∧ v.g.CallIdle ∧
      (v.mine = u₀.mine ∨ ∃ (u₁ v₁ : RunState) (M : List Nat),
        MarkMtCall.Ret u₁.g.V.heap r M v₁.g.V.heap v₁.g.rd) := by
  rcases h with ⟨⟨c, p, he⟩, -⟩ |
      ⟨c₁, p₁, c₃, p₃, c₄, p₄, c₅, p₅, c₆, p₆, u₁, s₀, s₁, v₁, he₁, hst, hb₀, hrun, hfin, hui,
        he₆, hroot⟩
  · exact ⟨⟨c, p, he.mono (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)⟩, he.envOnly_idle hidle,
      .inl he.envOnly_mine⟩
  have hE : ∀ {c p : Nat → Nat} {a b : RunState},
      GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p a b →
        GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p a b :=
    fun he => he.mono (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)
  refine ⟨⟨_, _, (hE he₁).append (.own hst ((hrun.mono (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ h => h)).append (.own hfin (hE he₆))))⟩, he₆.envOnly_idle hui, .inr ?_⟩
  obtain ⟨w, M, ⟨rec, hrec, hby, hw, -⟩, hRet⟩ :=
    MarkMtCall.realize_ret ((hE he₁).call hd).1 (he₁.envOnly_idle hidle) hst hb₀ hrun hfin hui
  have e : w = r := hw ▸ hroot rec hrec hby
  subst e
  exact ⟨u₁, v₁, M, hRet⟩

/-- **The outcome of forcing a shared thunk** (derived; the two paths of
`lean_thunk_get_core`, object.cpp:550-584): from `σ`, a run ending at
`u` with the thunk `t` forced to `r` (never null: a null `m_value` is
what a waiter spins on) and the call holding what it held, either

- the winner's: `t` shared and unforced with closure `c` at `σ`, the
  exchange (`rd₁`) as one of the call's own steps from `σ`, the
  application of `c` to `lean_box(0)` returning `r` by its contract
  (`Apply1`) at a state `u₀` with its view and bytes, the call idle
  there, a run of the call among other threads, the thunk protected,
  from the claim to `u₀`, the result's marking (`MarkPhase`) to `v`, and
  the store of `r` at `v`, `t` still both slots null there, as one of
  the call's own steps from `v` to `u`: the phases one run, whose own
  steps protect `Q` but `t` (`ThunkForceShared.Outcome.run`,
  `ThunkForceShared.ownRun`);
- or a waiter's: `t` shared at `σ` with its closure taken, kept alive
  by the caller's frame (`1 ≤ hf t`) or persistent (so the object at `t`
  at the end is the one polled, never freed and its address reused),
  and the other threads' steps alone (`ThunkForceShared.waiterRun`). -/
def ThunkForceShared.Outcome (A : AddrProfile) (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (S : CodeSpecs)
    (E : RuntimeEnv A) (t r : Nat) (σ u : RunState) : Prop :=
  r ≠ 0 ∧ u.mine = σ.mine ∧ (∃ hdr size, u.g.V.heap t = some (hdr, .sealed .thunk size [r, 0])) ∧
    ((∃ (hdr : ObjHdr) (size c : Nat) (rd₁ : ByteReader) (V₂ : AllocView) (rd₂ : ByteReader)
        (u₀ v : RunState) (hdr₂ : ObjHdr),
      σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c]) ∧ c ≠ 0 ∧ isUnshared hdr.rc = false ∧
      WritesOnly σ.g.rd rd₁ (t + 16) 8 ∧ WordAt rd₁ (t + 16) 0 ∧
      Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)) ∧
      (∃ c₁ p₁, OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf c₁ p₁ σ (σ.thunkClaim t hdr size c rd₁)) ∧
      (∃ c₂ p₂, GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀) ∧
      u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ ∧ u₀.g.CallIdle ∧ ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧
      v.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0]) ∧
      u = v.thunkStore t hdr₂ size r (writeBytes v.g.rd (t + 8) (leBytes 8 r)) ∧
      ∃ c₅ p₅, OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf c₅ p₅ v u) ∨
    ((∃ hdr size w, σ.g.V.heap t = some (hdr, .sealed .thunk size [w, 0]) ∧
        isUnshared hdr.rc = false ∧ (1 ≤ hf t ∨ hdr.rc = 0)) ∧
      ∃ c p, GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p σ u))

/-- **An outcome is one run of the forcing**: the winner's phases (the
claim, the application's run, the marking, the store) compose, its own
steps protecting `Q` but `t`, and a waiter's is the other threads'
steps alone. -/
theorem ThunkForceShared.Outcome.run {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} {t r : Nat} {σ u : RunState}
    (h : ThunkForceShared.Outcome A Ψ Q hf S E t r σ u) :
    ∃ c p, GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  rcases h with ⟨-, -, -, ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -,
      ⟨c₁, p₁, hs1⟩, ⟨c₂, p₂, hrun⟩, -, -, -, hph, -, -, c₅, p₅, hs3⟩ | ⟨-, c, p, he⟩⟩
  · obtain ⟨c₃, p₃, hmk⟩ := hph.grun
    exact ⟨_, _, .own hs1 (((hrun.append hmk).mono (fun _ _ _ _ h => OwnStepM.mono hQ₀ h)
      (fun _ _ _ _ h => h)).append (.own hs3 (.done _)))⟩
  · exact ⟨c, p, he.mono (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)⟩

/-- **The winner's forcing of a shared thunk, at a given application
end**: `ThunkForceShared.ownRun` with the run from the claim to the
application's end `u₀` given (`hrun`, at the contract's view and bytes,
holding the result), and the result's marking from `u₀` given
(`hph`). A client that builds the application's run itself, and so
knows `u₀`, marks the result there. -/
theorem ThunkForceShared.ownRunAt {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    {c₂ p₂ : Nat → Nat} {u₀ : RunState}
    (hrun : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u₀)
    (huV : u₀.g.V = V₂) (hurd : u₀.g.rd = rd₂) (hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs r q)
    (hui : u₀.g.CallIdle) (hsc : IsScalar r → r < addrSpace) {v : RunState}
    (hph : ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v) (hmm : v.mine = u₀.mine)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
      ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  have hs1 := OwnStepM.thunkClaimShared (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hft ht hc hsh hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
  have hl₁ := hs1.laid (hd.mono hQ₀) hl
  obtain ⟨hd₀, -⟩ := hrun.call hd₁
  obtain ⟨⟨c₃, p₃, hmk⟩, hui', -⟩ := hph.run hd₀ hui
  have hmid := hrun.append hmk
  have hw2 : WritesOnly v.g.rd (writeBytes v.g.rd (t + 8) (leBytes 8 r)) (t + 8) 8 := by
    simpa using writeBytes_writesOnly v.g.rd (t + 8) (leBytes 8 r)
  obtain ⟨cw, pw, hdr₂, ht2, hsh₂, hR, hm, ht', hdu, hlu, htu, hiu⟩ :=
    ThunkForceShared.winnerRun σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 hmid
      (fun q => by rw [hmm, hmu q]) hui' hsc hpub hw2 (writeBytes_bytesAt v.g.rd (t + 8) (leBytes 8 r))
  obtain ⟨hr0, hrw⟩ :=
    RunState.result_word hd₀ (hrun.laid hd₁ hl₁) (fun q => by rw [hmu q]; omega) hsc
  -- the store, one of the call's own steps from the marking's end
  have hs3 := OwnStepM.thunkValueShared (Ψ := Ψ) (A := A) (Qm := Q) v (hmid.call hd₁).1 (hmid.laid hd₁ hl₁)
    hft ht2 hr0 hrw hsh₂ (fun q => by rw [argRefs_singleton, hmm, hmu q]; omega) hpub hw2
    (writeBytes_bytesAt v.g.rd (t + 8) (leBytes 8 r)) hui'
  exact ⟨cw, pw, _, hR, hm, ⟨hdr₂, ht'⟩, hdu, hlu, htu, hiu, hr0, hm, ⟨hdr₂, size, ht'⟩,
    .inl ⟨hdr, size, c, rd₁, V₂, rd₂, u₀, v, hdr₂, ht, hc, hsh, hw1, hz1, happ, ⟨_, _, hs1⟩,
      ⟨c₂, p₂, hrun⟩, huV, hurd, hui, hph, ht2, rfl, _, _, hs3⟩⟩

/-- **`ThunkForceShared.ownRunWith` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForceShared.ownRunWith` is its compatibility
form. -/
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
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧ v.mine = u₀.mine ∧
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
  obtain ⟨v, hph, hmm, hpub⟩ :=
    hmark u₀ hd₀ (hrun.laid hd₁ hl₁) (hrun.tokens hd₁ hl₁ ht₁) hui huV hurd hmu hPr
  exact ThunkForceShared.ownRunAt σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hrun huV hurd
    hmu hui hsc hph hmm hpub

/-- **The winner's forcing from the closure's application, the marking
abstract**: `ThunkForceShared.ownRun`'s run with the application's
continuation any `P` (`ApplyDom`'s) and the result's marking given
(`hmark`) at each laid-out state of the discipline at the application's
end holding the result at which `P` holds of it. `ownRun` takes `P`
trivial; `ThunkForceShared.ownRunPrivate` (`MarkPublish.lean`) takes the
result's privacy at the selected outcome and derives the marking. -/
theorem ThunkForceShared.ownRunWith {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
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
    (hsc : IsScalar r → r < addrSpace)
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) → P r u₀ →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧ v.mine = u₀.mine ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  have _ := hsc
  ThunkForceShared.ownRunWithW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD hmark

/-- **`ThunkForceShared.ownRun` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForceShared.ownRun` is its compatibility form. -/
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
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧ v.mine = u₀.mine ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  ThunkForceShared.ownRunWithW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD
    fun u₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ => hmark u₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇


/-- **The winner's forcing of a shared thunk, from the closure's
application**: `ThunkForceShared.winnerRun` with its middle run derived
from the application's contract. The claim exchanges the closure out
(`rd₁`); the application `lean_apply_1(c, lean_box(0))` returns `r` at
`V₂`, `rd₂` (`happ`, in its domain `hAD`, the thunk protected:
`ApplyAux.nestRun`, as `ThunkForce.ownRun` runs it); then the result's
marking (`MarkPhase`), given (`hmark`) for every laid-out state of the
discipline at the application's end holding the result, keeping what
the call holds, the result's graph shared at its end. The store writes
the result's word (`writeBytes`). The run ends with the call holding
what it held, the thunk forced to `r`, in a laid-out state of the
discipline with well-formed tokens, and is a forcing's winner outcome
(`Outcome`). The marking is asked of every such state, which only a
result needing no marking (a scalar or a shared one, `MarkPhase`'s
first case) meets in general: a client marking an unshared result takes
`ThunkForceShared.ownRunAt` at the application end it built, or
`ThunkForceShared.ownRunPrivate` (`MarkPublish.lean`), which derives the
marking from the result's privacy. -/
theorem ThunkForceShared.ownRun {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E (fun _ _ => True) 2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace)
    (hmark : ∀ u₀ : RunState, Discipline Q hf u₀ → u₀.Laid A hf → u₀.g.TokensOK →
      u₀.g.CallIdle → u₀.g.V = V₂ → u₀.g.rd = rd₂ →
      (∀ q, u₀.mine q = σ.mine q + resultRefs r q) →
      ∃ v : RunState, ThunkForceShared.MarkPhase A Ψ Q hf r u₀ v ∧ v.mine = u₀.mine ∧
        (0 < argRefs [r] r → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = r) x →
          ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  have _ := hsc
  ThunkForceShared.ownRunW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD hmark

/-- **A thunk unshared at its claim is unshared at its store, while
protected**: the runtime decides `mark_mt` on the result after the
application (`!is_unshared(t)` re-read, object.cpp:569), so a thunk
shared during the application takes a mixed path. With the thunk
protected through the application, as `ThunkForce.ownRun` and
`ThunkForceShared.winnerRun` run it, no step shares it: another
thread's leaves a protected unshared object as it is
(`Discipline.owned`; its marking marks nothing protected, `EnvStepP.mark`,
`MarkSplit`), and the call's own marking reserves nothing protected
(`Discipline.reserved`). The runtime can share it there: the closure's
code may reach the thunk through a ref the program stored it in after
building it, and store it into a multi-threaded `IO.Ref`
(`lean_st_ref_swap`, `IO.Ref.set`'s binding, marks what it stores
before swapping it in), or spawn a task whose closure
captures it (the spawning thread marks the task's closure before
enqueueing it, object.cpp:1236-1262), the thunk among what is marked.
That run needs the thunk unprotected while it is marked (a protected
object no marking reserves), its frame's reference parked by the call's
marking (`OwnStepM.walk`'s `calls`, bounded by `mine + hf`):
`ThunkForceShared.mixedRun` composes it around a given run, and
`ThunkForceShared.MixedOutcome` (`OwnForceMixed.lean`) takes the mixed
path's phases, the call's own walk sharing the thunk among them, the
thunk protected again at the walk's finish, derived by
`ThunkForceShared.mixedRunAt`. The closure's own code running that walk,
from its contract applied at the claim, is
`ThunkForce.ownRunLentShared`'s (`OwnForceLent.lean`, FORCE-ORDER: its
marking segments lifted, `ILiftsP`'s `.mark` arm, the thunk
unprotected); a spawned task's is outside
the model (PLAN.md's `lean_apply_*`/`lean_task_get` row: tasks only when
already completed). -/
theorem ThunkForceShared.unshared_claim_kept {Q : Nat → Prop} {hf c p : Nat → Nat} {σ u : RunState}
    (h : GRun (OwnStep A Ψ Q hf) (OtherStep A Ψ Q hf) c p σ u) (hd : Discipline Q hf σ) {t : Nat}
    (hQt : Q t) (hu : ∀ o, σ.g.V.heap t = some o → isUnshared o.1.rc = true) :
    ∀ o', u.g.V.heap t = some o' → isUnshared o'.1.rc = true :=
  h.unshared_kept hd hQt hu

/-- **The mixed path: a thunk unshared at its claim, shared at its
store**: the claim as `ThunkForce.ownRun`'s (`OwnStepM.thunkClaim`, an
in-place update of the unshared lent thunk, protected), then a run of
the call among other threads with the thunk no longer protected (its
discipline's protected objects `Q` but `t`, so the call's own marking
may reserve it, its frame's reference parked, `OwnStepM.walk`), and the
publication of the shared path (`OwnStepM.thunkValueShared`): the
runtime's re-read of `!is_unshared(t)` (object.cpp:569) after an
application that shared the thunk. Unprotected, the thunk's state at
the store is asked (`ht2`, `hsh₂`: its slots still null, as no other
thread publishes a thunk whose closure the call claimed, its count
shared), as `ThunkForce`'s contract gives it on the single-threaded
path. The whole is one run of own and other steps over `Q` but `t`,
ending with the call holding what it held, in a laid-out state of that
discipline. A composition: the middle run is given, not asked to be the
closure's application and the result's marking (as `Outcome` asks of
the shared path's winner). -/
theorem ThunkForceShared.mixedRun {Q : Nat → Prop} {hf : Nat → Nat} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hpos : isUnshared hdr.rc = true)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {c₂ p₂ : Nat → Nat} {u : RunState}
    (hmid : GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf)
      c₂ p₂ (σ.thunkClaim t hdr size c rd₁) u)
    {r : Nat} (hum : ∀ q, u.mine q = σ.mine q + resultRefs r q) (hui : u.g.CallIdle)
    (hsc : IsScalar r → r < addrSpace) {hdr₂ : ObjHdr}
    (ht2 : u.g.V.heap t = some (hdr₂, .sealed .thunk size [0, 0])) (hsh₂ : isUnshared hdr₂.rc = false)
    (hpub : 0 < argRefs [r] r → ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false)
    {rd' : ByteReader} (hw2 : WritesOnly u.g.rd rd' (t + 8) 8) (hv2 : WordAt rd' (t + 8) r) :
    ∃ (c p : Nat → Nat),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ
        (u.thunkStore t hdr₂ size r rd') ∧
      (u.thunkStore t hdr₂ size r rd').mine = σ.mine ∧
      (u.thunkStore t hdr₂ size r rd').g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0]) ∧
      Discipline (fun a => Q a ∧ a ≠ t) hf (u.thunkStore t hdr₂ size r rd') ∧
      (u.thunkStore t hdr₂ size r rd').Laid A hf ∧
      (u.thunkStore t hdr₂ size r rd').g.TokensOK ∧ (u.thunkStore t hdr₂ size r rd').g.CallIdle := by
  have hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ t) a → Q a := fun a h => h.1
  have hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ t) → 0 < hf a := fun a hq hn => by
    have : a = t := Classical.byContradiction fun e => hn ⟨hq, e⟩
    subst this; omega
  -- the claim, of the unshared protected thunk
  have hs0 := OwnStepM.thunkClaim (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hQt hft ht hc hpos hw1 hz1 hidle
  have hs1 := OwnStepM.thunkClaim (Ψ := Ψ) (A := A) (Qm := fun a => Q a ∧ a ≠ t) σ hd hl hQt hft ht hc hpos
    hw1 hz1 hidle
  obtain ⟨-, hd₁, -, -⟩ := hs0.discipline_mut hQ₀ hM hd
  have hd₁' := hd₁.mono hQ₀
  have hl₁ := hs0.laid (hd.mono hQ₀) hl
  have ht₁ := hs0.tokens hl htk
  -- the run, the thunk unprotected
  obtain ⟨hdu, -, -, -, -⟩ := hmid.call hd₁'
  have hlu := hmid.laid hd₁' hl₁
  have htu := hmid.tokens hd₁' hl₁ ht₁
  obtain ⟨hr0, hrw⟩ := RunState.result_word hdu hlu (fun q => by rw [hum q]; omega) hsc
  -- the publication, of the shared thunk
  have hs3 := OwnStepM.thunkValueShared (Ψ := Ψ) (A := A) (Qm := fun a => Q a ∧ a ≠ t) u hdu hlu hft ht2 hr0
    hrw hsh₂ (fun q => by rw [argRefs_singleton, hum q]; omega) hpub hw2 hv2 hui
  have hs3' := hs3.mono (Q := fun a => Q a ∧ a ≠ t) fun x hx => ⟨hx, hx.2⟩
  obtain ⟨-, hd₃, -⟩ := OwnStep.discipline hs3' hdu
  refine ⟨_, _, .own hs1 (hmid.append (.own hs3' (.done _))), ?_,
    by simp [RunState.thunkStore, AllocView.setThunk, LeanHeap.set],
    hd₃, hs3'.laid hdu hlu, hs3'.tokens hlu htu, hui⟩
  funext q
  simp only [RunState.thunkStore, hum q, argRefs_singleton]
  omega

/-- **A waiter's run** (`lean_thunk_get_core`'s loser, object.cpp:575-583):
its exchange read a null closure, which changes nothing (a stutter, no
step), and it spins until `m_value` is non-null: the other threads'
steps alone, among which one publishes the value (`EnvStepP.write` on a
shared thunk the caller retains, the thunk unprotected). At the end it
reads the published value (`ThunkGet`), borrowed, holding what it held,
with the discipline kept (`GRun.call`, the run read as one of the
call's with no step of its own; `GRun.laid` keeps the bytes' layout the
same way).
Which thread published, and whether it was the claimant, the model does
not ask: `EnvStepP.write` lets any other thread write a shared thunk's
slot outside `Q`, an over-approximation of the runtime's (where only
the thread that exchanged the closure out stores the value). -/
theorem ThunkForceShared.waiterRun {Q : Nat → Prop} {hf c p : Nat → Nat} {σ σ' : RunState}
    (hd : Discipline Q hf σ)
    (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p σ σ') {t : Nat} {hdr : ObjHdr}
    {size r : Nat} (ht : σ'.g.V.heap t = some (hdr, .sealed .thunk size [r, 0])) (hr : r ≠ 0) :
    σ'.mine = σ.mine ∧ Discipline Q hf σ' ∧
      ThunkGet t σ'.g.V σ'.g.rd (.ok (r, σ'.g.V, σ'.g.rd)) := by
  have h' := h.mono (own' := OwnStep A Ψ Q hf) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)
  exact ⟨h.envOnly_mine, (h'.call hd).1, hdr, size, 0, ht, hr, rfl, rfl⟩

/-- **No other thread publishes a protected thunk**: from a state of the
discipline, the other threads' steps keep a protected unforced thunk's
body (`Rely`). So a waiter on a thunk the call protects (one it forces
itself, re-entrantly, `ThunkForceShared.winnerRun`'s middle run) waits
forever: its run has no end at a published value. -/
theorem ThunkForceShared.protected_unforced {Q : Nat → Prop} {hf c p : Nat → Nat} {σ σ' : RunState}
    (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p σ σ') (hd : Discipline Q hf σ)
    {t : Nat} (hQt : Q t) {hdr : ObjHdr} {size : Nat}
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, 0])) :
    ∃ hdr', σ'.g.V.heap t = some (hdr', .sealed .thunk size [0, 0]) := by
  obtain ⟨-, -, -, -, hR⟩ := (h.mono (own' := OwnStep A Ψ Q hf) (fun _ _ _ _ h => h.elim)
    (fun _ _ _ _ h => h)).call hd
  obtain ⟨hdr', h', -, -⟩ := (hR t hQt).1.some ht
  exact ⟨hdr', h'⟩

/-- A waiter's run, from a shared thunk whose closure another thread
has taken, kept alive by the caller's frame or persistent, is a
forcing's outcome. -/
theorem ThunkForceShared.Outcome.waiter {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} {t r : Nat} {σ u : RunState} {c p : Nat → Nat}
    {hdr₀ : ObjHdr} {size₀ w : Nat} (h₀ : σ.g.V.heap t = some (hdr₀, .sealed .thunk size₀ [w, 0]))
    (hsh : isUnshared hdr₀.rc = false) (h : GRun (fun _ _ _ _ => False) (OtherStep A Ψ Q hf) c p σ u)
    {hdr : ObjHdr} {size : Nat} (ht : u.g.V.heap t = some (hdr, .sealed .thunk size [r, 0]))
    (hr : r ≠ 0) (hkeep : 1 ≤ hf t ∨ hdr₀.rc = 0) : ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  ⟨hr, h.envOnly_mine, ⟨hdr, size, ht⟩, .inr ⟨⟨hdr₀, size₀, w, h₀, hsh, hkeep⟩, c, p, h⟩⟩

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `Discipline.protect` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.protect : type_of% @Discipline.protect := @Discipline.protect

/-- `Discipline.protect_nonzero` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.protect_nonzero : type_of% @Discipline.protect_nonzero := @Discipline.protect_nonzero

end LeanObjectModel
