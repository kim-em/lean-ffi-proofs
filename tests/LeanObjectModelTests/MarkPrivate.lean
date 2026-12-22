/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForceSharedFresh

/-!
# A private result's marking start

`OwnForceSharedFresh`'s application end `u₀`: the call holds the fresh,
unshared constructor `R` (`0x200`) alone, its one child `K` (`0x100`)
multi-threaded. `R` is private there (`ResultPrivate`), so the call's own
start of `lean_mark_mt` on it is one of its own steps
(`OwnStep.markStart_of_private`), its record parking the call's and its
caller's references. With `R` protected, `ResultPrivate` fails: what the
start would reserve must be outside the protected set. Through the
application's continuation: `F`'s application with `ResultPrivate` as
`ApplyDom`'s `P` (`hdomP`, at the one release outcome, `rel_det`), and
the marking started from the privacy `ApplyAux.nestRun` concludes, and
run alone to its finish (`ThunkForceShared.MarkPhase.of_private`), `R`
multi-threaded at the end.
-/

namespace LeanObjectModelTests.MarkPrivate

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnForceSharedWinner LeanObjectModelTests.OwnForceSharedFresh

private abbrev A : AddrProfile := .aarch64_va48

variable (K' : List InFlight)

/-- Every `MarkSet` of `R` at `u₀` is `R` alone: its child `K` is
multi-threaded. -/
theorem markSet_R {M : List Nat} (hM : MarkSet isUnshared (u₀ K').g.V.heap 0x200 M) {x : Nat}
    (hx : x ∈ M) : x = 0x200 := by
  have h := hM.sound x hx
  cases h with
  | root => rfl
  | child ha hao hb hbo hu =>
    rename_i a o ob
    have e : a = 0x200 := by
      clear hb hbo hu
      induction ha with
      | root => rfl
      | child _ _ _ hb' hu' _ =>
        rename_i b' _ _ _ ob'
        change V₂.heap _ = some _ at hb'
        rcases V₂_heap hb' with ⟨rfl, -⟩ | h'
        · rfl
        · rcases Vr_heap h' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd hu' (by decide)
    subst e
    change V₂.heap 0x200 = some o at hao
    rw [V₂_R] at hao; cases hao
    rw [R_refs, List.mem_singleton] at hb; subst hb
    change V₂.heap 0x100 = some ob at hbo
    rw [V₂_K] at hbo; cases hbo; exact absurd hu (by decide)

/-- **`R` is private at the application's end**: outside `Q`, and no
thread but the call reaches it, no deletion, marking or operation in
flight. -/
theorem private_R : ResultPrivate Q caller 0x200 (u₀ K') := by
  refine .inr (.inr fun M hM x hx => ?_)
  obtain rfl := markSet_R K' hM hx
  refine ⟨fun h => h.elim id (by decide), R_unreached ?_ fun a o h => V₂_noRef h,
    not_reach fun _ h => List.not_mem_nil h, GState.not_reserved_nil rfl _, ?_⟩
  · rintro (h | ⟨⟨o, ho, h0⟩, -⟩)
    · have hm : (u₀ K').mine 0x200 = 1 := by rw [u₀_mine]; decide
      have := u₀_held K'
      omega
    · change V₂.heap 0x200 = some o at ho
      rw [V₂_R] at ho; cases ho; exact absurd h0 (by decide)
  · refine not_reach fun q h => ?_
    have hp : (u₀ K').g.pend = [] := rfl
    rcases h with h | h | ⟨op, hop, -⟩
    · rw [GState.pendHeld_nil hp] at h; exact Nat.lt_irrefl _ h
    · rw [GState.pendAcq_nil hp] at h; exact Nat.lt_irrefl _ h
    · rw [hp] at hop; exact List.not_mem_nil hop

/-- **The call's own start of `R`'s marking is one of its own steps**
at the end of `F`'s application, from `ResultPrivate`: its record
reserves `R` alone and parks the call's reference to `R` and its
caller's to `T`. -/
example : ∃ (K' : List InFlight) (c p : Nat → Nat),
    GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) c p σ₁ (u₀ K') ∧
      OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) (u₀ K') ((u₀ K').markStart caller 0x200 [0x200]) ∧
      ((u₀ K').markStart caller 0x200 [0x200]).g.marks =
        [⟨0x200, [0x200], [0x200], markWorklistInline, [], [], false,
          fun q => resultRefs 0x200 q + caller q, true, none⟩] := by
  obtain ⟨K', c, p, hApp⟩ := appRun
  obtain ⟨hd₀, -⟩ := hApp.call disc₁
  have hl₀ := hApp.laid disc₁ laid₁
  have hpriv := private_R K'
  rcases hpriv with h | ⟨o, ho, h⟩ | hP
  · exact absurd h (by decide)
  · change V₂.heap 0x200 = some o at ho
    rw [V₂_R] at ho; cases ho; exact absurd h (by decide)
  refine ⟨K', c, p, hApp, OwnStep.markStart_of_private hd₀ hl₀ (GState.callIdle_nil rfl) (u₀_R K')
    (by decide) (mine_R K') markSetR preR (hP _ markSetR), ?_⟩
  simp only [RunState.markStart, RunState.markRecord, u₀_mine]
  rfl

/-- With `R` protected, it is not private: the start would reserve a
protected object. -/
example : ¬ ResultPrivate (· = 0x200) caller 0x200 (u₀ K') := by
  rintro (h | ⟨o, ho, h⟩ | h)
  · exact absurd h (by decide)
  · change V₂.heap 0x200 = some o at ho
    rw [V₂_R] at ho; cases ho; exact absurd h (by decide)
  · exact (h _ markSetR 0x200 (List.mem_singleton_self _)).1 rfl

/-! ## Through the application's continuation -/

/-- An update of one count is determined by its pre-state. -/
theorem RcUpdate.det {f : Int → Int} {a : Nat} {V V₁ V₂ : AllocView} {rd rd₁ rd₂ : ByteReader}
    (h₁ : RcUpdate f a V rd V₁ rd₁) (h₂ : RcUpdate f a V rd V₂ rd₂) : V₁ = V₂ ∧ rd₁ = rd₂ := by
  obtain ⟨o, ho, rfl, hw₁, hb₁⟩ := h₁
  obtain ⟨o', ho', rfl, hw₂, hb₂⟩ := h₂
  rw [ho] at ho'; cases ho'
  refine ⟨rfl, funext fun x => ?_⟩
  by_cases hx : x < a ∨ a + 4 ≤ x
  · rw [hw₁ x hx, hw₂ x hx]
  · have hl : (rcBytes (f o.1.rc)).length = 4 := by simp [rcBytes]
    have h1 := hb₁ (x - a) (by omega)
    have h2 := hb₂ (x - a) (by omega)
    rw [show a + (x - a) = x by omega] at h1 h2
    rw [h1, h2]

/-- The increments of each word in a list are determined by the
pre-state. -/
theorem IncEach.det {ws : List Nat} {V V₁ V₂ : AllocView} {rd rd₁ rd₂ : ByteReader}
    (h₁ : IncEach ws V rd V₁ rd₁) (h₂ : IncEach ws V rd V₂ rd₂) : V₁ = V₂ ∧ rd₁ = rd₂ := by
  obtain ⟨rfl, hw₁, hb₁⟩ := h₁
  obtain ⟨rfl, hw₂, hb₂⟩ := h₂
  refine ⟨rfl, funext fun x => ?_⟩
  by_cases hx : ∀ c o, V.heap c = some o → incIter o.1.rc (ws.count c) ≠ o.1.rc → x < c ∨ c + 4 ≤ x
  · rw [hw₁ x hx, hw₂ x hx]
  · obtain ⟨c, o, ho, hne, hx⟩ : ∃ c o, V.heap c = some o ∧ incIter o.1.rc (ws.count c) ≠ o.1.rc ∧
        ¬ (x < c ∨ c + 4 ≤ x) := Classical.byContradiction fun hn =>
      hx fun c o ho hne => Classical.byContradiction fun h => hn ⟨c, o, ho, hne, h⟩
    have hl : (rcBytes (incIter o.1.rc (ws.count c))).length = 4 := by simp [rcBytes]
    have h1 := hb₁ c o ho hne (x - c) (by omega)
    have h2 := hb₂ c o ho hne (x - c) (by omega)
    rw [show c + (x - c) = x by omega] at h1 h2
    rw [h1, h2]

/-- `F`'s release from the claimed state has the one outcome `hrel`'s. -/
theorem rel_det {V₁ : AllocView} {rd₁' : ByteReader} (h : ReleaseClosure 0x80 σ₁.g.V rd₁ V₁ rd₁') :
    V₁ = Vr ∧ rd₁' = rdr := by
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [σ₁_F] at ho; cases ho
  rw [iteF (show ¬ fHdr.rc = 1 by decide)] at h
  obtain ⟨V₂, rd₂, hi, hd⟩ := h
  obtain ⟨rfl, rfl⟩ := IncEach.det hi hincK
  obtain ⟨o, ho, hd⟩ := hd
  obtain ⟨o', ho', hd'⟩ := hdecF
  rw [ho] at ho'; cases ho'
  rw [VI_F] at ho; cases ho
  simp only [F, fHdr, show decRef (-2) = some (-1) by decide,
    show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte] at hd hd'
  exact RcUpdate.det hd hd'

/-- **The application's domain with `ResultPrivate` as its
continuation**: the shared release's domain (as `OwnForceSharedWinner`'s),
and `aSpec`'s sequential contract at the one entry the release leaves,
`R` private at each lifted end of its run (`private_R`). -/
theorem hdomP : ApplyDom A [] Q Q caller aSpecs (.anyRoom A) (ResultPrivate Q caller) 2 σ₁ 0x80
    [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [σ₁_F] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw hq => ?_, fun _ => by decide,
      fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS V₁ rd₁' hrel' s hRE => ?_⟩
  · rw [fRefs, List.mem_singleton] at hw; subst hw
    rcases hq with h | h
    · exact h.elim
    · exact absurd h (by decide)
  obtain ⟨rfl, rfl⟩ := rel_det hrel'
  obtain rfl := relEntry hRE
  simp only [aSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine CodeLiftsAt.iLiftsAt (fun _ _ _ _ _ => Iff.rfl) (fun _ h => h) ?_
  intro _ _ _ _ _ _ _ _ _
  refine ⟨aLegal, fun obs g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := hx
  refine ⟨fun _ => κ_entry, fun K _ => ?_⟩
  have e : (⟨(aV Vr).publish 0x200 R, aRd rdr, resultRefs 0x200, [], []⟩ : CallState) = aS₃ Vr rdr := by
    simp only [aS₃, ← aHeld_eq, R_extent]; rfl
  show ResultPrivate Q caller 0x200 (s₁.resume a₁ (κ.lift K _))
  rw [e]
  exact private_R K

/-- **The marking's start from the privacy `ApplyAux.nestRun` concludes**:
`F`'s application with `ResultPrivate` as its continuation (`hdomP`),
the end `u` holding `R`, private there, from which the call's own start
of `lean_mark_mt` on `R` is one of its own steps. -/
example : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] Q Q caller) (OtherStep A [] Q caller) c p σ₁ u ∧ u.g.V = V₂ ∧
      OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) u (u.markStart caller 0x200 [0x200]) := by
  obtain ⟨c, p, u, hrun, huV, -, hum, -, hui, hP⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      σ₁ happA.2 hdomP disc₁ laid₁ toks₁ (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  have hr := hrun.of_above
  have hd := (hr.callMut disc₁ (fun _ h => h) (fun _ h h' => absurd h h')).1
  have hl := hr.laidMut disc₁ (fun _ h => h) (fun _ h h' => absurd h h') laid₁
  have huR : u.g.V.heap 0x200 = some R := by rw [huV]; exact V₂_R
  have hm : 0 < u.mine 0x200 := by
    have := hum 0x200
    rw [argRefs_F] at this
    change u.mine 0x200 + argRefs [0x80] 0x200 = (0 + argRefs [0x80] 0x200) + resultRefs 0x200 0x200 at this
    simp [resultRefs, IsScalar, argRefs] at this; omega
  have hM : MarkSet isUnshared u.g.V.heap 0x200 [0x200] := by rw [huV]; exact markSetR
  rcases hP with h | ⟨o, ho, h⟩ | hP
  · exact absurd h (by decide)
  · rw [huR] at ho; cases ho; exact absurd h (by decide)
  refine ⟨c, p, u, hr, huV, OwnStep.markStart_of_private hd hl hui huR (by decide) hm hM
    (by rw [huV]; exact preR) (hP _ hM)⟩

/-- **The marking runs to its finish** (`ThunkForceShared.MarkPhase.of_private`,
`GRun.markSolo`): from `F`'s application end `u`, `R` private there, the
call's own start, its iterations alone and the finish (with no other
threads' step: the empty relation) are a `MarkPhase`
to `u` (the application run's actual end) but for its view, bytes and
ledger, `R`'s count written
multi-threaded (`markMtRc`): `R` shared at the end. -/
example : ∃ (c p : Nat → Nat) (u v : RunState),
    GRun (OwnStepM A [] Q Q caller) (OtherStep A [] Q caller) c p σ₁ u ∧ u.g.V = V₂ ∧
    ThunkForceShared.MarkPhase A [] Q caller 0x200 u v ∧
    (∃ (c₄ p₄ : Nat → Nat) (s₁ : RunState),
      GRun (fun c p a b => OwnStep A [] Q caller c p a b ∧ ¬ b.g.CallIdle) (fun _ _ _ _ => False)
        c₄ p₄ (u.markStart caller 0x200 [0x200]) s₁ ∧
      OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) s₁ v) ∧
    v.mine = u.mine ∧ v.g.CallIdle ∧
    ∃ o, v.g.V.heap 0x200 = some o ∧ isUnshared o.1.rc = false := by
  obtain ⟨c, p, u, hrun, huV, -, hum, -, hui, hP⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      σ₁ happA.2 hdomP disc₁ laid₁ toks₁ (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  have hr := hrun.of_above
  have hd := (hr.callMut disc₁ (fun _ h => h) (fun _ h h' => absurd h h')).1
  have hl := hr.laidMut disc₁ (fun _ h => h) (fun _ h h' => absurd h h') laid₁
  have huR : u.g.V.heap 0x200 = some R := by rw [huV]; exact V₂_R
  have hm : 0 < u.mine 0x200 := by
    have := hum 0x200
    rw [argRefs_F] at this
    change u.mine 0x200 + argRefs [0x80] 0x200 = (0 + argRefs [0x80] 0x200) + resultRefs 0x200 0x200 at this
    simp [resultRefs, IsScalar, argRefs] at this; omega
  have hM : MarkSet isUnshared u.g.V.heap 0x200 [0x200] := by rw [huV]; exact markSetR
  rcases hP with h | ⟨o, ho, h⟩ | hP
  · exact absurd h (by decide)
  · rw [huR] at ho; cases ho; exact absurd h (by decide)
  obtain ⟨V, rd, K, hph, hsolo, hW, -⟩ := ThunkForceShared.MarkPhase.of_private hd hl hui huR (by decide) hm hM
    (by rw [huV]; exact preR) (hP _ hM)
  refine ⟨c, p, u, _, hr, huV, hph, hsolo, rfl, hui, ({ R.1 with rc := markMtRc R.1.rc }, R.2), ?_,
    isUnshared_markMtRc_false R.1.rc⟩
  show V.heap 0x200 = _
  rw [hW.1]
  simp [LeanHeap.markRc, huR]

/-! ## The winner's forcing with no marking premise -/

/-- **The application's domain with `ThunkForceShared.ownRunPrivate`'s
continuation**: `hdomP`'s, at the same lifted ends, `R` private there
(`private_R`), asked only at the outcome `happA` selects (`R` at `V₂`,
`rd₂`). -/
theorem hdomR : ApplyDom A [] Q Q caller aSpecs (.anyRoom A)
    (fun w u => w = 0x200 → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q caller w u)
    2 σ₁ 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [σ₁_F] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw hq => ?_, fun _ => by decide,
      fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS V₁ rd₁' hrel' s hRE => ?_⟩
  · rw [fRefs, List.mem_singleton] at hw; subst hw
    rcases hq with h | h
    · exact h.elim
    · exact absurd h (by decide)
  obtain ⟨rfl, rfl⟩ := rel_det hrel'
  obtain rfl := relEntry hRE
  simp only [aSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine CodeLiftsAt.iLiftsAt (fun _ _ _ _ _ => Iff.rfl) (fun _ h => h) ?_
  intro _ _ _ _ _ _ _ _ _
  refine ⟨aLegal, fun obs g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := hx
  refine ⟨fun _ => κ_entry, fun K _ => ?_⟩
  have e : (⟨(aV Vr).publish 0x200 R, aRd rdr, resultRefs 0x200, [], []⟩ : CallState) = aS₃ Vr rdr := by
    simp only [aS₃, ← aHeld_eq, R_extent]; rfl
  show 0x200 = 0x200 → (s₁.resume a₁ (κ.lift K _)).g.V = V₂ → (s₁.resume a₁ (κ.lift K _)).g.rd = rd₂ →
    ResultPrivate Q caller 0x200 (s₁.resume a₁ (κ.lift K _))
  rw [e]
  exact fun _ _ _ => private_R K

/-- **`ThunkForceShared.ownRunPrivate` with an unshared result, no marking
premise**: the winner's forcing of the shared `T` with `F`'s allocating
application (`happA`, in `hdomR`), the result `R` fresh and unshared at
the application's end, the marking derived
(`ThunkForceShared.MarkPhase.of_result`, `lean_mark_mt`'s domain by
`Discipline.markPre`), and the store. `T` ends forced
to `R`, the call holding what it held, in the discipline, a winner's
outcome. -/
example : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x200, 0])) ∧
      Discipline Q caller u ∧ ThunkForceShared.Outcome A [] Q caller aSpecs (.anyRoom A) 0x40 0x200 σ u := by
  obtain ⟨c, p, u, h, hm, hT, hd, -, -, -, hO⟩ :=
    ThunkForceShared.ownRunPrivate (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ happA hdomR (fun h => absurd h (by decide))
  exact ⟨c, p, u, h, hm, hT, hd, hO⟩

/-- `R`'s `MarkSet` at the application's end is none of `Q`: what
`ThunkForceShared.ownRunDisjoint`'s continuation asks. -/
theorem disjoint_R :
    ∀ M, MarkSet isUnshared (u₀ K').g.V.heap 0x200 M → ∀ x ∈ M, ¬ Q x := fun M hM x hx => by
  obtain rfl := markSet_R K' hM hx
  exact fun h => h.elim id (by decide)

/-- **The application's domain with `ThunkForceShared.ownRunDisjoint`'s
continuation**: `hdomR`'s, asking only `R`'s `MarkSet` to be none of `Q`. -/
theorem hdomD : ApplyDom A [] Q Q caller aSpecs (.anyRoom A)
    (fun w u => w = 0x200 → u.g.V = V₂ → u.g.rd = rd₂ →
      ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
    2 σ₁ 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [σ₁_F] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw hq => ?_, fun _ => by decide,
      fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS V₁ rd₁' hrel' s hRE => ?_⟩
  · rw [fRefs, List.mem_singleton] at hw; subst hw
    rcases hq with h | h
    · exact h.elim
    · exact absurd h (by decide)
  obtain ⟨rfl, rfl⟩ := rel_det hrel'
  obtain rfl := relEntry hRE
  simp only [aSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine CodeLiftsAt.iLiftsAt (fun _ _ _ _ _ => Iff.rfl) (fun _ h => h) ?_
  intro _ _ _ _ _ _ _ _ _
  refine ⟨aLegal, fun obs g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := hx
  refine ⟨fun _ => κ_entry, fun K _ => ?_⟩
  have e : (⟨(aV Vr).publish 0x200 R, aRd rdr, resultRefs 0x200, [], []⟩ : CallState) = aS₃ Vr rdr := by
    simp only [aS₃, ← aHeld_eq, R_extent]; rfl
  show 0x200 = 0x200 → (s₁.resume a₁ (κ.lift K _)).g.V = V₂ → (s₁.resume a₁ (κ.lift K _)).g.rd = rd₂ →
    ∀ M, MarkSet isUnshared (s₁.resume a₁ (κ.lift K _)).g.V.heap 0x200 M → ∀ x ∈ M, ¬ Q x
  rw [e]
  exact fun _ _ _ => disjoint_R K

/-- **`ThunkForceShared.ownRunDisjoint`**: the same forcing, the
application's continuation asking only that `R`'s `MarkSet` be none of
`Q` (`disjoint_R`), the rest of `R`'s privacy the discipline's at the
application's end (`ResultPrivate.of_threadLocal`, from `threadLocal`). -/
example : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x200, 0])) ∧
      Discipline Q caller u ∧ ThunkForceShared.Outcome A [] Q caller aSpecs (.anyRoom A) 0x40 0x200 σ u := by
  obtain ⟨c, p, u, h, hm, hT, hd, -, -, -, hO⟩ :=
    ThunkForceShared.ownRunDisjoint (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ happA hdomD (fun h => absurd h (by decide))
  exact ⟨c, p, u, h, hm, hT, hd, hO⟩

/-- **The derived marking of `R` is the call's own**: at `F`'s application
end `u` (`ApplyAux.nestRun` with `hdomR`'s continuation), the marking
`ThunkForceShared.MarkPhase.of_result` gives is not `MarkPhase`'s first
case (which asks `R` scalar or shared at `u`), and `R` is shared at its
end, as the store's publication asks of what `R` reaches. -/
example : ∃ (c p : Nat → Nat) (u v : RunState),
    GRun (OwnStepM A [] Q Q caller) (OtherStep A [] Q caller) c p σ₁ u ∧ u.g.V = V₂ ∧
      ThunkForceShared.MarkPhase A [] Q caller 0x200 u v ∧
      ¬ ((∃ c p, GRun (fun _ _ _ _ => False) (OtherStep A [] Q caller) c p u v) ∧
        (IsScalar 0x200 ∨ ∃ o, u.g.V.heap 0x200 = some o ∧ isUnshared o.1.rc = false)) ∧
      ∃ o, v.g.V.heap 0x200 = some o ∧ isUnshared o.1.rc = false := by
  obtain ⟨c, p, u, hrun, huV, hurd, hum, -, hui, hP⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      σ₁ happA.2 hdomR disc₁ laid₁ toks₁ (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  have hr := hrun.of_above
  have hd := (hr.callMut disc₁ (fun _ h => h) (fun _ h h' => absurd h h')).1
  have hl := hr.laidMut disc₁ (fun _ h => h) (fun _ h h' => absurd h h') laid₁
  have huR : u.g.V.heap 0x200 = some R := by rw [huV]; exact V₂_R
  have hm : 0 < u.mine 0x200 := by
    have := hum 0x200
    rw [argRefs_F] at this
    change u.mine 0x200 + argRefs [0x80] 0x200 = (0 + argRefs [0x80] 0x200) + resultRefs 0x200 0x200 at this
    simp [resultRefs, IsScalar, argRefs] at this; omega
  obtain ⟨v, hph, -, hpub⟩ :=
    ThunkForceShared.MarkPhase.of_result (Ψ := []) hd hl hui (fun _ => hm) (hP rfl huV hurd)
  refine ⟨c, p, u, v, hr, huV, hph, fun ⟨_, h⟩ => ?_, ?_⟩
  · rcases h with h | ⟨o, ho, h⟩
    · exact absurd h (by decide)
    · rw [huR] at ho; cases ho; exact absurd h (by decide)
  · exact hpub (by decide) _ (.root rfl)

end LeanObjectModelTests.MarkPrivate
