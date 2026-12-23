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
(`ResultPrivate`) alone (`ThunkForceShared.MarkPhase.of_result`): a
scalar or a shared result needs no marking, its graph shared by
`reach_shared`; an unshared one the call marks alone
(`ThunkForceShared.MarkPhase.of_private`, its `MarkSet` the sequential
walk's, `markRun_terminates_of`), `r` shared at the finish, and
`reach_shared` there. `lean_mark_mt`'s domain (`MarkMtPre`) is derived
too (`Discipline.markPre`): what the walk marks the call reaches, so it
is laid out, its encoding not an external object's.
`ThunkForceShared.ownRunPrivate` and
`ThunkForceShared.mixedRunApplyPrivate` take the result's privacy at the
outcome the application selects as its continuation (`ApplyDom`'s `P`),
with no marking premise. They and `ThunkForceShared.ownRun`,
`ThunkForceShared.mixedRunApply` (`OwnForceShared.lean`,
`OwnForceMixed.lean`; the marking given at every application end) are
instances of `ThunkForceShared.ownRunWith` and
`ThunkForceShared.mixedRunApplyWith`. With the discipline's
`threadLocal`, the result's `MarkSet` being none of `Q` suffices for the
privacy at the application's end (`ResultPrivate.of_threadLocal`):
`ThunkForceShared.ownRunDisjoint` and
`ThunkForceShared.mixedRunApplyDisjoint` take that alone as the
continuation, beside the `…Private` forms, kept.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **The result's marking, run alone, is a `ThunkForceShared.MarkPhase`**
(its marking disjunct, the other threads' runs before and after it
empty): from `u₀`, a state of the discipline, laid out, the call idle and
holding a reference to an unshared `r` in `lean_mark_mt`'s domain whose
`MarkSet` `M` is private (`OwnStep.markStart_of_private`'s premise), the
start (`OwnStep.markStart_of_private`), the call's iterations alone and
the finish (`GRun.markSolo`) reach `u₀` but for its view and bytes,
`M`'s counts written (`MarkWrites`), and its ledger, reset corrections
appended; the start's record of the call's is rooted at `r`. The run
from the start's state to the finish is also given alone, its other
threads' relation empty (`GRun.markSolo`'s). -/
theorem ThunkForceShared.MarkPhase.of_private {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState}
    {r : Nat} {o : Obj} {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf)
    (hidle : u₀.g.CallIdle) (ho : u₀.g.V.heap r = some o) (hsh : isUnshared o.1.rc = true)
    (hm : 0 < u₀.mine r) (hM : MarkSet isUnshared u₀.g.V.heap r M) (hpre : MarkMtPre r u₀.g.V)
    (hP : ∀ x ∈ M, ¬ Q x ∧ ¬ OtherAccessible hf u₀ x ∧ ¬ DelAccess u₀ x ∧ ¬ u₀.g.Reserved x ∧
      ¬ u₀.g.PendReach x) :
    ∃ (V : AllocView) (rd : ByteReader) (K : List InFlight),
      ThunkForceShared.MarkPhase A Ψ Q hf r u₀
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      (∃ (c₄ p₄ : Nat → Nat) (s₁ : RunState),
        GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (fun _ _ _ _ => False)
          c₄ p₄ (u₀.markStart hf r M) s₁ ∧
        OwnStep A Ψ Q hf (fun _ => 0) (fun _ => 0) s₁
          { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } }) ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd ∧ ∀ e ∈ K, ∃ a d, e = .reset a d := by
  obtain ⟨c₄, p₄, s₁, V, rd, K, hrun, hfin, hW, hK⟩ :=
    GRun.markSolo (Ψ := Ψ) hd hl hidle ho (by omega) hM fun x hx => (hP x hx).1
  have hrun' := hrun.mono (env' := OtherStep A Ψ Q hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
  have hst := OwnStep.markStart_of_private (Ψ := Ψ) hd hl hidle ho hsh hm hM hpre hP
  refine ⟨V, rd, K, .inr ⟨_, _, _, _, c₄, p₄, _, _, _, _, u₀, u₀.markStart hf r M, s₁, _,
    .done u₀, hst, fun hi => ?_, hrun', hfin, hidle, .done _, fun rec hrec hb => ?_⟩,
    ⟨c₄, p₄, s₁, hrun, hfin⟩, hW, hK⟩
  · have := hi (u₀.markRecord hf r M) (by simp [RunState.markStart])
    simp [RunState.markRecord] at this
  · simp only [RunState.markStart, List.mem_append, List.mem_singleton] at hrec
    rcases hrec with h | h
    · rw [hidle rec h] at hb; cases hb
    · subst h; rfl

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
theorem DisciplineP.reach_shared {Pw Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {r : Nat}
    (hd : DisciplineP Q Pw hf u) (hidle : u.g.CallIdle) (hm : 0 < u.mine r + hf r)
    (hr : ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :
    ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ u.g.Marked x ∧ x ∉ u.g.D := by
  have hnm : ∀ x, CallAccessible hf u x → ¬ u.g.Marked x ∧ x ∉ u.g.D := fun x hx =>
    ⟨fun hmk => (hd.markedHidden x hmk).1 (fun ⟨rec, hrec, hb, _⟩ => by
      rw [hidle rec hrec] at hb; cases hb) hx,
      (hx.visible.live hd.inv.1 fun q => by have := hd.markHeld_le q; omega).2⟩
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

/-- `DisciplineP.reach_shared` at `P = ⊥` (the name kept). -/
theorem Discipline.reach_shared {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {r : Nat}
    (hd : Discipline Q hf u) (hidle : u.g.CallIdle) (hm : 0 < u.mine r + hf r)
    (hr : ∃ o, u.g.V.heap r = some o ∧ isUnshared o.1.rc = false) :
    ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ u.g.Marked x ∧ x ∉ u.g.D :=
  DisciplineP.reach_shared (Pw := fun _ => False) hd hidle hm hr

/-- **`ThunkForceShared.winnerRun_marked` with its result's word and its
publication derived** (FORCE-WORD-BOUND): the canonical form, without
the premise that a scalar result is below `addrSpace` (the call's
marking starts at the result, `hroot`, a live object at the
application's end, `OwnStepM.markMtCall_start`, whose address the
layout puts below the profile's top) and without the premise `hpub`
that what the result reaches is shared at the end: the marking's root
is unshared at its start, so in its `MarkSet`, which the marking leaves
at a shared count (`MarkMtCall.Ret`), and the call holds it, so
everything it reaches is shared (`Discipline.reach_shared`).
`ThunkForceShared.winnerRun_marked` is its compatibility form, with its
proof in `OwnForceShared.lean`. -/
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
  have hpub : 0 < argRefs [r] r → ∀ x, OwnedReach u.g.V.heap u.g.L (fun _ => True) (· = r) x →
      ∃ ox, u.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false := by
    intro hpos x hx
    have hs : ¬ IsScalar r := fun hs => by simp [argRefs, hs] at hpos
    have hs1 := OwnStepM.thunkClaimShared (Ψ := Ψ) (A := A) (Qm := Q) σ hd hl hft ht hc hsh hw1 hz1 hidle
    obtain ⟨-, hd₁, -, -⟩ := hs1.discipline_mut hQ₀ hM hd
    have hd₀ := (hApp.call hd₁).1
    have hdu := ((hApp.append (.own hst ((hrun.mono (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h)).append
      (.own hfin (.done _))))).call hd₁).1
    -- the marking's root is the result, unshared at its start and in its `MarkSet`
    obtain ⟨w, M, ⟨rec, hrec, hby, hw, -⟩, hRet⟩ :=
      MarkMtCall.realize_ret hd₀ hidle₀ hst hb₀ hrun hfin hui
    have e : w = r := hw ▸ hroot rec hrec hby
    rw [e] at hRet
    obtain ⟨w', M', ⟨rec', hc', hw', -⟩, o, ho, hou⟩ := hst.markMtCall_start hd₀.inv hidle₀ hb₀
    have hr' := List.mem_filter.mp (by rw [hc']; exact List.mem_singleton_self rec')
    have e' : w' = r := hw' ▸ hroot rec' hr'.1 hr'.2
    rw [e'] at ho
    have hmem : r ∈ M := hRet.1.root _ ho hou
    -- marked, so shared at the end, and the call holds it
    have hur := hRet.2.1 r hmem
    simp only [LeanHeap.markRc, hmem, ↓reduceIte, ho, Option.map_some] at hur
    have hm : 0 < u.mine r + hf r := by
      have := hum r
      simp only [resultRefs, hs, not_false_eq_true, true_and, ↓reduceIte] at this
      omega
    obtain ⟨ox, hox, hsx, -⟩ := hdu.reach_shared hui hm ⟨_, hur, isUnshared_markMtRc hou⟩ x hx
    exact ⟨ox, hox, hsx⟩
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

/-- **`lean_mark_mt`'s domain at an object the call holds** (and
`lean_mark_persistent`'s, any count test `P`): in a laid-out state of
the discipline, from an object `r` the call or its caller's frame holds
a reference to, `r` is allocated, and every object of a `MarkSet` of it
the call reaches (`MarkReach.callAccessible`), so it is visible and off
the deletion list (`CallAccessible.visible`, `CallAccessible.live_of`),
so laid out (`RunState.Laid`), its encoding not an external object's
(`ObjAt.not_external`). -/
theorem Discipline.markPre {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {P : Int → Bool}
    {r : Nat} (hd : Discipline Q hf u) (hl : u.Laid A hf) (hm : 0 < u.mine r + hf r) :
    MarkPre P r u.g.V := by
  refine ⟨.inr (CallAccessible.live_of hd (OwnedReach.root (.inl hm) : CallAccessible hf u r)).1,
    fun M hM c hc o ho sz fs => ?_⟩
  have hca := MarkReach.callAccessible hd hm (hM.sound c hc)
  exact (hl.1.objAt ho fun h => h.elim (hca.live_of hd).2 fun hn => hn hca.visible).not_external sz fs

/-- **The result's marking, derived from its privacy**: from `u₀`, a
laid-out state of the discipline, the call idle and holding the result
`r` when it is an object (`hm`), `r` private there (`ResultPrivate`),
some marking phase
(`MarkPhase`) reaches a state `v` holding what `u₀` holds, where
everything `r` reaches by owning edges is shared (what the store's
publication asks, `hpub`). A tagged scalar needs no marking and
publishes nothing; a shared object needs none (`MarkPhase`'s first
case), its graph shared (`Discipline.reach_shared`); an unshared one
the call marks alone (`MarkPhase.of_private`): its `MarkSet` exists (the
sequential walk terminates from it, `markRun_terminates_of`, and its end
is a `MarkSet`, `MarkRun.complete`), is private by `ResultPrivate`'s third
case, is in `lean_mark_mt`'s domain (`Discipline.markPre`), and contains `r`, whose count the finish writes shared
(`isUnshared_markMtRc`), so `reach_shared` applies at the finish, in
the discipline (`MarkPhase.run`, `GRun.call`). -/
theorem ThunkForceShared.MarkPhase.of_result {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState}
    {r : Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : ¬ IsScalar r → 0 < u₀.mine r) (hP : ResultPrivate Q hf r u₀) :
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
  have hpre' : MarkMtPre r u₀.g.V := hd.markPre hl (by omega)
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

/-- **`ThunkForceShared.ownRunPrivate` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForceShared.ownRunPrivate` is its compatibility
form. -/
theorem ThunkForceShared.ownRunPrivateW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  ThunkForceShared.ownRunWithW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD
    fun _ hd₀ hl₀ _ hui huV hurd hmu hP =>
      let ⟨v, hph, _, hpub⟩ := ThunkForceShared.MarkPhase.of_result (Ψ := Ψ) hd₀ hl₀ hui
        (fun hs => by rw [hmu r]; simp [resultRefs, hs]) (hP rfl huV hurd)
      ⟨v, hph, hpub⟩

/-- **The winner's forcing of a shared thunk, from the closure's
application, the marking derived**: `ThunkForceShared.ownRun` with no
marking premise (`ThunkForceShared.ownRunWith`). The claim exchanges the
closure out (`rd₁`); the application `lean_apply_1(c, lean_box(0))`
returns `r` at `V₂`, `rd₂` (`happ`, in its domain `hAD`, the thunk
protected: `ApplyAux.nestRun`, as `ThunkForce.ownRun` runs it), whose
continuation is the result's privacy (`ResultPrivate`) at the outcome
`happ` selects (the result `r` at `V₂`, `rd₂`; at any other return of
the closure's contract it asks nothing: the guard is needed, asking it
at every outcome being false for a code with a non-private outcome,
`ApplyDom.unguarded_false`, `OutcomeGuard.lean`); then the result's marking
(`MarkPhase`) from there, derived (`ThunkForceShared.MarkPhase.of_result`:
none for a scalar or a shared result, the call's own marking run alone
for an unshared one, `lean_mark_mt`'s domain derived,
`Discipline.markPre`), keeping what the call holds, the result's graph
shared at its end (`Discipline.reach_shared`, from the discipline's
shared closure). The store writes the result's word (`writeBytes`). The
run ends with the call holding what it held, the thunk forced to `r`, in
a laid-out state of the discipline with well-formed tokens, and is a
forcing's winner outcome (`Outcome`). -/
theorem ThunkForceShared.ownRunPrivate {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  have _ := hsc
  ThunkForceShared.ownRunPrivateW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD

/-- **`ThunkForceShared.mixedRunApplyPrivate` with its result's word
derived** (FORCE-WORD-BOUND): the canonical form, without the premise
that a scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and
the layout give it); `ThunkForceShared.mixedRunApplyPrivate` is its
compatibility form. -/
theorem ThunkForceShared.mixedRunApplyPrivateW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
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
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 v₁ c [box 0]) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ :=
  ThunkForceShared.mixedRunApplyWithW σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hmv₁ happ
    hAD fun _ hd₀ hl₀ _ hui huV hurd hmu hP =>
      let ⟨v, hph, _, hpub⟩ := ThunkForceShared.MarkPhase.of_result (Ψ := Ψ) hd₀ hl₀ hui
        (fun hs => by rw [hmu r]; simp [resultRefs, hs]) (hP rfl huV hurd)
      ⟨v, hph, hpub⟩

/-- **The mixed path with the closure's application by its contract, the
marking derived**: `ThunkForceShared.mixedRunApply` with no marking
premise (`ThunkForceShared.mixedRunApplyWith`), the application's
continuation the result's privacy (`ResultPrivate`) at the outcome
`happ` selects (the result `r` at `V₂`, `rd₂`; the guard is needed, as
`ownRunPrivate`'s: `ApplyDom.unguarded_false` at a reachable walk finish,
`OutcomeGuardMixed.lean`), the result's marking
derived from it (`ThunkForceShared.MarkPhase.of_result`), as
`ThunkForceShared.ownRunPrivate` takes it. The application is wholly
after the walk, from `v₁`'s view (not the runtime's order, as
`mixedRunApply`'s docstring says), and the callee is whatever object is
at `c` at `v₁`. -/
theorem ThunkForceShared.mixedRunApplyPrivate {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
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
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ → ResultPrivate Q hf w u)
      2 v₁ c [box 0]) (hsc : IsScalar r → r < addrSpace) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ :=
  have _ := hsc
  ThunkForceShared.mixedRunApplyPrivateW σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hmv₁ happ
    hAD

/-- **An unguarded privacy continuation is refuted by one non-private
outcome** (GUARD2-TEST, not trusted): if the application of `f` to `args`
from `σ` (a state of the discipline, laid out, with well-formed tokens,
idle, holding the call's arguments) has an outcome `(r, V₂, rd₂)` at whose
every disciplined idle end `ResultPrivate` fails, then `ApplyDom` with the
continuation `ResultPrivate Q hf`, asked at every outcome, is false: by
`ApplyAux.nestRun` at that outcome. `ThunkForceShared.ownRunPrivate` and
`ThunkForceShared.mixedRunApplyPrivate` ask `ResultPrivate` only at the
outcome their `happ` selects (`w = r → u.g.V = V₂ → u.g.rd = rd₂ → …`);
`ApplyDom.unguarded_false_of_field` gives the premise from a field of `Q`
in the result's `MarkSet`, and `OutcomeGuard.lean`,
`OutcomeGuardMixed.lean` instances at which the guarded domain holds. -/
theorem ApplyDom.unguarded_false {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} {fuel : Nat} {σ : RunState} {f : Nat} {args : List Nat} {r : Nat}
    {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (r, V₂, rd₂)))
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hargs : ∀ q, argRefs (f :: args) q ≤ σ.mine q)
    (hnp : ∀ u : RunState, Discipline Q hf u → u.g.CallIdle → u.g.V = V₂ → u.g.rd = rd₂ →
      (∀ q, u.mine q + argRefs (f :: args) q = σ.mine q + resultRefs r q) →
      ¬ ResultPrivate Q hf r u) :
    ¬ ApplyDom A Ψ Q Q hf S E (ResultPrivate Q hf) fuel σ f args := fun hAD => by
  obtain ⟨_, _, u, hrun, huV, hurd, hum, -, hui, hP⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') fuel σ happ hAD hd hl ht
      hidle hargs
  exact hnp u (GRun.call (GRun.of_above hrun) hd).1 hui huV hurd hum hP

/-- **A field of `Q` refutes the unguarded continuation**
(`ApplyDom.unguarded_false`'s premise derived, not trusted): if the
application has an outcome `y`, an object unshared at the outcome's view
`V₂` with a field `q` of `Q`, itself unshared at `V₂`, then `ApplyDom`
with `ResultPrivate Q hf` asked at every outcome is false. At the end the
call holds `y` (`ApplyAux.nestRun`'s count equation), so `y`'s `MarkSet`
exists (the sequential walk's end, `markRun_terminates_of`,
`MarkRun.complete`, as `ThunkForceShared.MarkPhase.of_result` builds
it), contains `y` and so `q`, and `ResultPrivate`'s third case fails at
`q`. Nothing is asked of who held `y` before the application (a
caller's frame's object a code declares a global, in the instances): that
the code may retain it is a condition of the code's contract
(`LiftStepOK`'s global roots), independent of the continuation. -/
theorem ApplyDom.unguarded_false_of_field {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} {fuel : Nat} {σ : RunState} {f : Nat} {args : List Nat} {y q : Nat}
    {V₂ : AllocView} {rd₂ : ByteReader} {oy oq : Obj}
    (happ : ApplyAux S E fuel f args σ.g.V σ.g.rd (.ok (y, V₂, rd₂)))
    (hd : Discipline Q hf σ) (hl : σ.Laid A hf) (ht : σ.g.TokensOK) (hidle : σ.g.CallIdle)
    (hargs : ∀ q, argRefs (f :: args) q ≤ σ.mine q) (hys : ¬ IsScalar y)
    (hy : V₂.heap y = some oy) (hyu : isUnshared oy.1.rc = true) (hq : q ∈ oy.2.refs)
    (hqo : V₂.heap q = some oq) (hqu : isUnshared oq.1.rc = true) (hQ : Q q) :
    ¬ ApplyDom A Ψ Q Q hf S E (ResultPrivate Q hf) fuel σ f args := by
  refine ApplyDom.unguarded_false happ hd hl ht hidle hargs fun u hdu _ huV _ hum hP => ?_
  have hmy : 0 < u.mine y := by
    have h1 := hum y
    have h2 := hargs y
    have h3 : resultRefs y y = 1 := by simp [resultRefs, hys]
    omega
  have huy : u.g.V.heap y = some oy := by rw [huV]; exact hy
  have huq : u.g.V.heap q = some oq := by rw [huV]; exact hqo
  have hw : IsScalar y → u.g.V.heap y = none := fun h => absurd h hys
  obtain ⟨S', hS, -⟩ := hdu.inv.1
  obtain ⟨tE, hrE, heE⟩ := markRun_terminates_of (P := isUnshared) (f := markMtRc)
    (fun _ h => isUnshared_markMtRc h) hS (.inr (by simp [LeanHeap.Live, huy])) hw
    fun c hc o' ho' b hb => (((MarkReach.callAccessible hdu (by omega) hc).child hdu ho' hb).live_of hdu).1
  have hM := (MarkRun.complete (fun _ h => isUnshared_markMtRc h) hw hrE heE).1
  rcases hP with h | ⟨o', ho', hu'⟩ | h
  · exact hys h
  · rw [huy] at ho'; cases ho'; rw [hyu] at hu'; cases hu'
  · exact (h _ hM q (hM.closed y (hM.root oy huy hyu) oy huy q hq oq huq hqu)).1 hQ

/-- **The result's privacy, from the discipline**: at a state of the
discipline with the call idle and the call or its caller holding the
result `r` when it is an object (`hm`), its `MarkSet` being none of `Q`
suffices for `ResultPrivate` (a sufficient condition, not an equivalence:
an address `ResultPrivate`'s scalar case admits may still have a
`MarkSet` meeting `Q` on a heap that is not laid out). Each object of the `MarkSet` the call reaches
(`MarkReach.callAccessible`) and is unshared and allocated (`MarkReach`),
so the discipline's `threadLocal` puts it beyond every other reference of
the threads (`Accessible`: so not `OtherAccessible`,
`OtherAccessible.accessible`, nor reached from an operation in flight,
`GState.PendReach.accessible`) and every deletion (`DelAccess`); and an
idle call reserves nothing, while what another thread's marking reserves
is not `Visible` (`DisciplineP.reserved`), which what the call reaches is
(`CallAccessible.visible`). -/
theorem ResultPrivate.of_threadLocal {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {r : Nat}
    (hd : Discipline Q hf u) (hidle : u.g.CallIdle) (hm : ¬ IsScalar r → 0 < u.mine r + hf r)
    (hQ : ∀ M, MarkSet isUnshared u.g.V.heap r M → ∀ x ∈ M, ¬ Q x) : ResultPrivate Q hf r u := by
  by_cases hs : IsScalar r
  · exact .inl hs
  refine .inr (.inr fun M hM x hx => ?_)
  have hmr := hM.sound x hx
  have hca := MarkReach.callAccessible hd (hm hs) hmr
  obtain ⟨o, ho, hu⟩ : ∃ o, u.g.V.heap x = some o ∧ isUnshared o.1.rc = true := by
    cases hmr with
    | root ho hp => exact ⟨_, ho, hp⟩
    | child _ _ _ hb hp => exact ⟨_, hb, hp⟩
  have htl := hd.threadLocal x o hca ho hu
  exact ⟨hQ M hM x hx, fun h => htl.1 h.accessible, htl.2,
    fun hr => (hd.reserved x hr).1 (hidle.not_callReserved x) hca.visible,
    fun hp => htl.1 (hp.accessible hd.pendWF hd.committed)⟩

/-- **`ThunkForceShared.ownRunDisjoint` with its result's word derived**
(FORCE-WORD-BOUND): the canonical form, without the premise that a
scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and the
layout give it); `ThunkForceShared.ownRunDisjoint` is its compatibility
form. -/
theorem ThunkForceShared.ownRunDisjointW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0]) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  ThunkForceShared.ownRunWithW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD
    fun _ hd₀ hl₀ _ hui huV hurd hmu hP =>
      let ⟨v, hph, _, hpub⟩ := ThunkForceShared.MarkPhase.of_result (Ψ := Ψ) hd₀ hl₀ hui
        (fun hs => by rw [hmu r]; simp [resultRefs, hs])
        (ResultPrivate.of_threadLocal hd₀ hui
          (fun hs => Nat.lt_of_lt_of_le (by rw [hmu r]; simp [resultRefs, hs]) (Nat.le_add_right _ _))
          (hP rfl huV hurd))
      ⟨v, hph, hpub⟩

/-- **The winner's forcing of a shared thunk, the result's continuation
its `MarkSet`'s disjointness from `Q`**: `ThunkForceShared.ownRunPrivate`
with the application's continuation asking only that the result's
`MarkSet` be none of `Q` at the outcome `happ` selects; the rest of
`ResultPrivate` is the discipline's at the application's end
(`ResultPrivate.of_threadLocal`). -/
theorem ThunkForceShared.ownRunDisjoint {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
    {E : RuntimeEnv A} (σ : RunState) {t : Nat}
    {hdr : ObjHdr} {size c : Nat} {rd₁ : ByteReader} (hd : Discipline Q hf σ) (hl : σ.Laid A hf)
    (htk : σ.g.TokensOK) (hidle : σ.g.CallIdle) (hQt : Q t) (hft : 1 ≤ hf t)
    (ht : σ.g.V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc : c ≠ 0)
    (hsh : isUnshared hdr.rc = false)
    (hw1 : WritesOnly σ.g.rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0)
    {r : Nat} {V₂ : AllocView} {rd₂ : ByteReader}
    (happ : Apply1 S E c (box 0) (σ.g.V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)))
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 (σ.thunkClaim t hdr size c rd₁) c [box 0])
    (hsc : IsScalar r → r < addrSpace) :
    ∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A Ψ (fun a => Q a ∧ a ≠ t) Q hf) (OtherStep A Ψ Q hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A Ψ Q hf S E t r σ u :=
  have _ := hsc
  ThunkForceShared.ownRunDisjointW σ hd hl htk hidle hQt hft ht hc hsh hw1 hz1 happ hAD

/-- **`ThunkForceShared.mixedRunApplyDisjoint` with its result's word
derived** (FORCE-WORD-BOUND): the canonical form, without the premise
that a scalar result is below `addrSpace` (`ApplyAux.nestRunWord` and
the layout give it); `ThunkForceShared.mixedRunApplyDisjoint` is its
compatibility form. -/
theorem ThunkForceShared.mixedRunApplyDisjointW {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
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
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 v₁ c [box 0]) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ :=
  ThunkForceShared.mixedRunApplyWithW σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hmv₁ happ
    hAD fun _ hd₀ hl₀ _ hui huV hurd hmu hP =>
      let ⟨v, hph, _, hpub⟩ := ThunkForceShared.MarkPhase.of_result (Ψ := Ψ) hd₀ hl₀ hui
        (fun hs => by rw [hmu r]; simp [resultRefs, hs])
        (ResultPrivate.of_threadLocal hd₀ hui
          (fun hs => Nat.lt_of_lt_of_le (by rw [hmu r]; simp [resultRefs, hs]) (Nat.le_add_right _ _))
          (hP rfl huV hurd))
      ⟨v, hph, hpub⟩

/-- **The mixed path with the closure's application by its contract, the
result's continuation its `MarkSet`'s disjointness from `Q`**:
`ThunkForceShared.mixedRunApplyPrivate` with the application's
continuation asking only that the result's `MarkSet` be none of `Q`
(`ResultPrivate.of_threadLocal`). -/
theorem ThunkForceShared.mixedRunApplyDisjoint {Q : Nat → Prop} {hf : Nat → Nat} {S : CodeSpecs}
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
    (hAD : ApplyDom A Ψ Q Q hf S E
      (fun w u => w = r → u.g.V = V₂ → u.g.rd = rd₂ →
        ∀ M, MarkSet isUnshared u.g.V.heap w M → ∀ x ∈ M, ¬ Q x)
      2 v₁ c [box 0]) (hsc : IsScalar r → r < addrSpace) :
    ∃ (c p : Nat → Nat) (u₀ u : RunState),
      GRun (OwnStep A Ψ (fun a => Q a ∧ a ≠ t) hf) (OtherStep A Ψ (fun a => Q a ∧ a ≠ t) hf) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap t = some (hdr₂, .sealed .thunk size [r, 0])) ∧
      Discipline Q hf u ∧ u.Laid A hf ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A Ψ Q hf t r σ v₁ u₀ u ∧ u₀.g.V = V₂ ∧ u₀.g.rd = rd₂ :=
  have _ := hsc
  ThunkForceShared.mixedRunApplyDisjointW σ hd hl htk hidle hQt hft ht hc hpos hw1 hz1 hsw hmv₁ happ
    hAD

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `Discipline.markPre` under the dot name of `DisciplineP`, at `P = ⊥`. -/
theorem DisciplineP.markPre : type_of% @Discipline.markPre := @Discipline.markPre


end LeanObjectModel
