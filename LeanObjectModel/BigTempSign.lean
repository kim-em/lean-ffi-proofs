/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTempLive

/-!
# The sign of a big-number call's temporary residue (milestone 5)

At the call's boundary the temporaries' residue (`BigTempLive.boundary`,
`TempRun.boundary`) is the surplus of skipped drops over skipped
increments, or the reverse. Here its sign: at a closed log
(`tempExcess = 0`) the skipped increments are at most the skipped drops,
so the residue is `d - i` `skippedDrop`s, the increments leaked to the
sticky-drop band, and no `skippedInc`.

That needs the counts' history, which a state does not record:
- `SkipsOrdered a log`, the history premise (trusted, docs/TRUST.md):
  each increment records at most one skip, and every drop after a
  skipped increment skips. A count frozen at a skipped increment that
  stays frozen gives it. A frozen argument marked persistent between a
  skipped increment and its drop breaks it: the drop finds `0`, writes
  nothing and records nothing, and the skipped increment is left over
  (`d < i`). So the premise is needed, and it is what rules that history
  out;
- `tempLogSkips_sign`: under it, at a closed `TempWord` log, `i ≤ d`
  (before the first skipped increment none; from it on every drop
  skips, and the drops after it are at least the increments after it);
- `BigTempLive.boundary_sign`: at a state of the window, the invariant
  holds with the temporaries' entries exactly when with `d - i`
  `skippedDrop`s in their place.

In the whole-primitive model the premise holds of every labelled run
for a protected argument, so it is not assumed there
(`TempRun.history`, `SkipsOrdered.of_frozen`, `TempRun.boundary_sign`):
a protected frozen count stays in the never-freed band, at or below
`LEAN_RC_STICKY_DROP` (`OwnStep.frozenBound`, `OtherStep.frozenBound`:
no step marks a protected object, `EnvStepP.mark` and a split marking's
steps, `EnvStepP.walk`, requiring their marked objects outside `Q`, every
other step moves its count by `MtMove`, which does not raise it there,
or commits a release, at most `threadBound` of them in flight, the band's
width above `LEAN_RC_STICKY`, `GState.FrozenBound`), a drop there skips
(`decRef_band`), and a temporary increment that skips finds a frozen
count (at a positive count the protected object is single-threaded, and
no `OwnStep` writes it, `OwnStep.stQ`; `FrozenStays`, `IncSkipsFrozen`). The persistent-marking history above
is excluded only for a protected argument: `TempRun` admits an
unprotected one, which another thread may mark (`EnvStepP.mark` and
`EnvStepP.walk` ask only their marked objects outside `Q`), and `TempRun.history` is stated
for a protected one. Apart from it, the atomic model's split check and
commit (`RCEnvStep`) can move a count out of the frozen band (a drop
checked before the count froze commits after); that is no `TempRun`.
-/

@[expose] public section

namespace LeanObjectModel

variable {Ψ : RetPolicy}

/-- **The history premise of the residue's sign** (trusted,
docs/TRUST.md), on a log of temporary steps on `a`, each with its logged
count (for `TempRun` the count the step found; for `TempRunS`'s adapter,
`TempEv.toLog`, a representative count of a retain's effect): each
increment records at most one skip (at most one
`skippedInc`: `incSkipped rc 1 ≤ 1`, true of every count in range), and
every drop after a skipped increment skips (records its `skippedDrop`).
A count frozen at a skipped increment that stays frozen gives it; a
frozen argument marked persistent between a skipped increment and its
drop (whose drop then finds `0` and writes nothing, recording nothing)
breaks it. -/
def SkipsOrdered (a : Nat) (log : List (Bool × Int)) : Prop :=
  (∀ e ∈ log, e.1 = true → incSkipped e.2 1 ≤ 1) ∧
  ∀ l₁ l₂, log = l₁ ++ l₂ → InFlight.skippedInc a ∈ tempLogSkips a l₁ →
    ∀ e ∈ l₂, e.1 = false → InFlight.skippedDrop a ∈ tempEntry a e.2 false

/-- After a temporary step that finds a frozen count, every later one finds
a count in the never-freed band (`NeverFreedBand`: frozen, or raised into
the sticky-drop band by a release checked before the count froze,
`RelMove`), where a drop skips (a step of `TempRun.history`, which gives
`SkipsOrdered`). -/
def FrozenStays (log : List (Bool × Int)) : Prop :=
  ∀ l₁ l₂, log = l₁ ++ l₂ → (∃ e ∈ l₁, rcKind e.2 = .mtFrozen) → ∀ e ∈ l₂, NeverFreedBand e.2

/-- Every temporary increment that records a skip finds a frozen count
(a step of `TempRun.history`). -/
def IncSkipsFrozen (log : List (Bool × Int)) : Prop :=
  ∀ e ∈ log, e.1 = true → incSkipped e.2 1 ≠ 0 → rcKind e.2 = .mtFrozen

theorem incSkipped_frozen_of_nonpos {rc : Int} (h0 : rc ≤ 0) (h : incSkipped rc 1 ≠ 0) :
    rcKind rc = .mtFrozen := by
  have hT : Layout.rcSticky = -2 ^ 31 + 0x10000000 := rfl
  have hS : Layout.rcStuckSt = -2 ^ 31 + 0x10000 := rfl
  by_cases e0 : rc = 0
  · subst e0; exact absurd (by simp [incSkipped, rawCount]) h
  by_cases h1 : Layout.rcSticky < rc
  · exact absurd (incSkipped_unstuck (by omega) h1) h
  by_cases h2 : Layout.rcStuckSt < rc
  · exact rcKind_frozen_iff.mpr ⟨h2, by omega⟩
  · have : rawCount rc = none := by
      simp only [rawCount, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ 0 < rc by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (rc < 0 ∧ Layout.rcStuckSt < rc) by omega))]
    exact absurd (by simp [incSkipped, this]) h

theorem incSkipped_frozen_of_range {rc : Int} (hr : RcRange rc) (h : incSkipped rc 1 ≠ 0) :
    rcKind rc = .mtFrozen := by
  by_cases h0 : rc ≤ 0
  · exact incSkipped_frozen_of_nonpos h0 h
  · exfalso; apply h
    obtain ⟨hn, hs⟩ := rawCount_incRefN hr 1
    have hm : rawCount rc = some rc.toNat := by simp [rawCount, show 0 < rc by omega]
    unfold incSkipped
    rw [hm]
    cases e : rawCount (incRefN rc 1) with
    | none => rfl
    | some m' =>
      simp only
      have hI : incRefN rc 1 = wrap32 (rc + 1) := by
        simp [incRefN, Layout.rcIncMax, show 0 < rc by omega]
      have hr' := hr
      simp only [RcRange, Layout.intMin, Layout.intMax] at hr'
      by_cases hmax : rc + 1 ≤ 2 ^ 31 - 1
      · have : incRefN rc 1 = rc + 1 := by
          rw [hI]; unfold wrap32; omega
        rw [this] at e
        simp [rawCount, show 0 < rc + 1 by omega] at e
        omega
      · have : incRefN rc 1 = -2 ^ 31 := by rw [hI]; unfold wrap32; omega
        rw [this] at e; simp [rawCount, Layout.rcStuckSt, Layout.rcIncMax, Layout.intMin] at e

theorem SkipsOrdered.of_append {a : Nat} {l l' : List (Bool × Int)} (h : SkipsOrdered a (l ++ l')) :
    SkipsOrdered a l :=
  ⟨fun e he => h.1 e (List.mem_append_left _ he), fun l₁ l₂ e hs x hx =>
    h.2 l₁ (l₂ ++ l') (by rw [e, List.append_assoc]) hs x (List.mem_append_left _ hx)⟩

theorem count_skippedDrop_tempEntry_inc (a : Nat) (rc : Int) :
    (tempEntry a rc true).count (.skippedDrop a) = 0 := by
  rw [tempEntry_inc]
  exact List.count_eq_zero.mpr fun hm => by cases List.eq_of_mem_replicate hm

theorem count_skippedInc_tempEntry_dec (a : Nat) (rc : Int) :
    (tempEntry a rc false).count (.skippedInc a) = 0 :=
  List.count_eq_zero.mpr fun hm => by have := tempEntry_mem hm; simp at this

theorem count_skippedDrop_tempEntry_dec {a : Nat} {rc : Int}
    (h : InFlight.skippedDrop a ∈ tempEntry a rc false) :
    (tempEntry a rc false).count (.skippedDrop a) = 1 := by
  unfold tempEntry at h ⊢
  simp only [Bool.false_eq_true, ite_false] at h ⊢
  split
  · simp
  · simp_all

/-- **The residue's sign, on a log**: under `SkipsOrdered`, the skipped
increments are none until the first, and from it on at most the skipped
drops plus the open temporaries. -/
theorem tempLogSkips_sign_aux (a : Nat) (log : List (Bool × Int)) (hw : TempWord (log.map Prod.fst))
    (hS : SkipsOrdered a log) :
    (InFlight.skippedInc a ∉ tempLogSkips a log → (tempLogSkips a log).count (.skippedInc a) = 0) ∧
    (InFlight.skippedInc a ∈ tempLogSkips a log →
      ((tempLogSkips a log).count (.skippedInc a) : Int) ≤
        (tempLogSkips a log).count (.skippedDrop a) + tempExcess (log.map Prod.fst)) := by
  obtain ⟨r, rfl⟩ : ∃ r, log = r.reverse := ⟨log.reverse, by simp⟩
  induction r with
  | nil => exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | cons x r ih =>
    rw [List.reverse_cons] at hw hS ⊢
    generalize r.reverse = log at hw hS ih ⊢
    rw [List.map_append] at hw
    obtain ⟨ih₁, ih₂⟩ := ih hw.of_append hS.of_append
    have hw₀ := hw.of_append.excess_nonneg
    have hw₁ := hw.excess_nonneg
    obtain ⟨b, rc⟩ := x
    have hmem : InFlight.skippedInc a ∈ tempLogSkips a (log ++ [(b, rc)]) ↔
        InFlight.skippedInc a ∈ tempLogSkips a log ∨ InFlight.skippedInc a ∈ tempEntry a rc b := by
      rw [tempLogSkips_append, tempLogSkips_singleton, List.mem_append]
    rw [hmem, tempLogSkips_append, tempLogSkips_singleton, List.count_append, List.count_append,
      List.map_append, tempExcess_append]
    rw [tempExcess_append] at hw₁
    have hex : tempExcess ([(b, rc)].map Prod.fst) = if b then 1 else -1 := by cases b <;> rfl
    rw [hex] at hw₁ ⊢
    have h0 : ∀ {n : Nat}, InFlight.skippedInc a ∉ tempLogSkips a log → n ≤ 1 →
        (n : Int) ≤ 0 + tempExcess (log.map Prod.fst) + 1 := fun _ h => by omega
    cases b
    · rw [count_skippedInc_tempEntry_dec]
      have hne : InFlight.skippedInc a ∉ tempEntry a rc false := fun hm => by
        have := tempEntry_mem hm; simp at this
      by_cases hl : InFlight.skippedInc a ∈ tempLogSkips a log
      · have hs := hS.2 log [(false, rc)] rfl hl (false, rc) (List.mem_singleton_self _) rfl
        rw [count_skippedDrop_tempEntry_dec hs]
        have := ih₂ hl
        exact ⟨fun h => absurd (.inl hl) h, fun _ => by simp at this ⊢; omega⟩
      · exact ⟨fun _ => by rw [ih₁ hl], fun h => by rcases h with h | h <;> contradiction⟩
    · rw [count_skippedDrop_tempEntry_inc]
      have hle : incSkipped rc 1 ≤ 1 :=
        hS.1 (true, rc) (List.mem_append_right _ (List.mem_singleton_self _)) rfl
      have hc : (tempEntry a rc true).count (.skippedInc a) = incSkipped rc 1 := by
        rw [tempEntry_inc]; simp
      rw [hc]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · have : InFlight.skippedInc a ∉ tempEntry a rc true := fun hm => h (.inr hm)
        have hz : incSkipped rc 1 = 0 := by
          rw [← hc]; exact List.count_eq_zero.mpr this
        rw [ih₁ fun hm => h (.inl hm), hz]
      · by_cases hl : InFlight.skippedInc a ∈ tempLogSkips a log
        · have := ih₂ hl; simp at this ⊢; omega
        · rw [ih₁ hl]; simp; omega

/-- **The residue's sign**: at the call's boundary (`tempExcess = 0`),
under the history premise (`SkipsOrdered`), the skipped increments are
at most the skipped drops: the residue is `d - i` `skippedDrop`s, the
leaked increments. -/
theorem tempLogSkips_sign (a : Nat) {log : List (Bool × Int)} (hw : TempWord (log.map Prod.fst))
    (h0 : tempExcess (log.map Prod.fst) = 0) (hS : SkipsOrdered a log) :
    (tempLogSkips a log).count (.skippedInc a) ≤ (tempLogSkips a log).count (.skippedDrop a) := by
  obtain ⟨h₁, h₂⟩ := tempLogSkips_sign_aux a log hw hS
  by_cases hl : InFlight.skippedInc a ∈ tempLogSkips a log
  · have := h₂ hl; omega
  · rw [h₁ hl]; exact Nat.zero_le _

/-- A temporary drop in the never-freed band records one skip. -/
theorem tempEntry_band (a : Nat) {rc : Int} (h : NeverFreedBand rc) :
    tempEntry a rc false = [.skippedDrop a] := by
  have hr : (rawCount rc).isSome := by
    have : Layout.rcStickyDrop < 0 := by decide
    rw [rawCount_neg (by have := h.2; omega) h.1]; rfl
  simp only [tempEntry, Bool.false_eq_true, ite_false, (ite_eq_left_of_eq_true _ _ (eq_true (And.intro hr (decRef_band h))))]

/-- A frozen count kept in the never-freed band and skipped increments at
frozen counts give the history premise. -/
theorem SkipsOrdered.of_frozen {a : Nat} {log : List (Bool × Int)} (hF : FrozenStays log)
    (hI : IncSkipsFrozen log) : SkipsOrdered a log := by
  refine ⟨fun e he hb => ?_, fun l₁ l₂ e hs x hx hb => ?_⟩
  · by_cases hz : incSkipped e.2 1 = 0
    · omega
    · rw [incSkipped_frozen (hI e he hb hz)]; exact Nat.le_refl 1
  · obtain ⟨y, hy, hyi⟩ : ∃ y ∈ l₁, InFlight.skippedInc a ∈ tempEntry a y.2 y.1 := by
      unfold tempLogSkips at hs
      obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hs
      exact ⟨y, hy, hm⟩
    have hyb : y.1 = true := by
      cases hb' : y.1
      · rw [hb'] at hyi; have := tempEntry_mem hyi; simp at this
      · rfl
    have hyz : incSkipped y.2 1 ≠ 0 := by
      rw [hyb, tempEntry_inc] at hyi
      intro h0; rw [h0] at hyi; cases hyi
    have hyf := hI y (by rw [e]; exact List.mem_append_left _ hy) hyb hyz
    have hxf := hF l₁ l₂ e ⟨y, hy, hyf⟩ x hx
    rw [tempEntry_band a hxf]; simp

/-! ## The history premises along a labelled run -/

theorem FrozenStays.snoc {log : List (Bool × Int)} {x : Bool × Int} (h : FrozenStays log)
    (hx : (∃ e ∈ log, rcKind e.2 = .mtFrozen) → NeverFreedBand x.2) : FrozenStays (log ++ [x]) := by
  intro l₁ l₂ e hf y hy
  rcases List.eq_nil_or_concat l₂ with rfl | ⟨L, b, rfl⟩
  · cases hy
  · rw [List.concat_eq_append] at e hy
    rw [← List.append_assoc] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
    cases e₂
    have hfl : ∃ e ∈ log, rcKind e.2 = .mtFrozen := by
      obtain ⟨z, hz, hfz⟩ := hf
      exact ⟨z, by rw [e₁]; exact List.mem_append_left _ hz, hfz⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact h l₁ L e₁ hf y hy
    · rw [List.mem_singleton.mp hy]; exact hx hfl

theorem IncSkipsFrozen.snoc {log : List (Bool × Int)} {x : Bool × Int} (h : IncSkipsFrozen log)
    (hx : x.1 = true → incSkipped x.2 1 ≠ 0 → rcKind x.2 = .mtFrozen) : IncSkipsFrozen (log ++ [x]) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · rw [List.mem_singleton.mp he]; exact hx

theorem incRefN_one_ne_of_pos {rc : Int} (h : 0 < rc) : incRefN rc 1 ≠ rc := by
  have hI : incRefN rc 1 = wrap32 (rc + 1) := by simp [incRefN, Layout.rcIncMax, h]
  rw [hI]; unfold wrap32; omega

theorem OwnStep.stQ {A : AddrProfile} {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Ψ Q hf c p s s') :
    ∀ x o, Q x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x := by
  cases h with
  | prim _ hst => exact hst
  | alloc _ _ _ _ _ _ _ hst => exact hst
  | update hu => exact fun x _ hx _ _ => hu.heap_ne fun e => hu.notQ (e ▸ hx)
  | @thunk t _ _ _ _ _ _ notQ _ _ _ view =>
    intro x _ hx _ _
    have hne : x ≠ t := fun e => notQ (by rw [← e]; exact hx)
    rw [view]; simp [LeanHeap.set, hne]
  | @refx t _ _ hrefx =>
    obtain ⟨_, _, _, notQ, _, _, _, view, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _⟩ := hrefx
    intro x _ hx _ _
    have hne : x ≠ t := fun e => notQ (by rw [← e]; exact hx)
    rw [view]; simp [LeanHeap.set, hne]
  | walk hw =>
    intro x _ hx _ _
    obtain ⟨N, hW⟩ := hw.writes
    exact hW.heap_eq fun hxN => (hW.2.1 x hxN).1 hx

theorem decRef_frozen {rc : Int} (h : rcKind rc = .mtFrozen) : decRef rc = some rc := by
  have hd := tempStep_frozen h false
  simpa only [tempStep, Option.bind_some, Bool.false_eq_true, ite_false] using hd

/-- Drops compose: `k + m` drops are `k`, then `m` from the count they
leave. -/
theorem decN_add (rc : Int) (k m : Nat) : decN rc (k + m) = (decN rc k).bind fun r => decN r m := by
  induction m with
  | zero => cases decN rc k <;> rfl
  | succ m ih =>
    rw [← Nat.add_assoc, decN, ih]
    cases decN rc k <;> simp [decN]

theorem decLog_succ (rc : Int) (k : Nat) :
    decLog rc (k + 1) = decLog rc k ++ [(false, (decN rc k).getD 0)] := by
  simp [decLog, List.range_succ]

theorem IncSkipsFrozen.append_decLog {log : List (Bool × Int)} (h : IncSkipsFrozen log)
    (rc : Int) (k : Nat) : IncSkipsFrozen (log ++ decLog rc k) := by
  intro e he hb
  rcases List.mem_append.mp he with he | he
  · exact h e he hb
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he; cases hb

/-- A drop's entry at a frozen count is the count the drops started
from: drops leave a frozen count only where they found it
(`decN_frozen_back`). -/
theorem decLog_frozen_back {rc : Int} {k : Nat} {e : Bool × Int} (he : e ∈ decLog rc k)
    (hf : rcKind e.2 = .mtFrozen) : rcKind rc = .mtFrozen := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  cases hj : decN rc j with
  | none => simp only [hj, Option.getD_none] at hf; simp [rcKind] at hf
  | some r =>
    simp only [hj, Option.getD_some] at hf
    rw [decN_frozen_back hj hf]; exact hf

/-- **A holder's drop keeps the never-freed band**: its drops of the
argument each find the count the one before left, and in the band a drop
writes nothing (`decN_band`); a frozen count its drops find is the one
they started from (`decLog_frozen_back`). -/
theorem FrozenStays.append_decLog {log : List (Bool × Int)} (h : FrozenStays log) {rc : Int}
    (hz : (∃ e ∈ log, rcKind e.2 = .mtFrozen) → NeverFreedBand rc) (k : Nat) :
    FrozenStays (log ++ decLog rc k) := by
  have hz' : (∃ e ∈ log ++ decLog rc k, rcKind e.2 = .mtFrozen) → NeverFreedBand rc := fun ⟨e, he, hfe⟩ =>
    (List.mem_append.mp he).elim (fun he => hz ⟨e, he, hfe⟩)
      fun he => .of_frozen (decLog_frozen_back he hfe)
  induction k with
  | zero => simpa [decLog] using h
  | succ k ih =>
    have hz₁ : (∃ e ∈ log ++ decLog rc k, rcKind e.2 = .mtFrozen) → NeverFreedBand rc :=
      fun ⟨e, he, hfe⟩ => hz' ⟨e, by rw [decLog_succ, ← List.append_assoc]; exact List.mem_append_left _ he, hfe⟩
    rw [decLog_succ, ← List.append_assoc]
    refine (ih hz₁).snoc fun hl => ?_
    have hb := hz₁ hl
    simp only [decN_band hb, Option.getD_some]; exact hb

/-- **Along a labelled run, from a state of the ownership discipline,
for a protected argument, the history premises hold**: after a frozen
count every count found is in the never-freed band (`OwnStep.frozenBound`,
`OtherStep.frozenBound`: every step moves a protected count by `MtMove`,
which does not raise it there, or commits one of at most `threadBound`
releases in flight, and no step marks a protected object, `EnvStepP.mark`,
`EnvStepP.walk`; a holder's drop writes nothing there, `decN_band`), and a
temporary increment that skips finds a frozen count (at a positive count,
the protected object is single-threaded and no `OwnStep` writes it). -/
theorem TempRun.history {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {a : Nat}
    {s₀ s : RunState} {S₀ S : List Nat} {n₀ n : Nat} {log : List (Bool × Int)}
    (h : TempRun A Ψ Q hf a s₀ S₀ n₀ log S n s) (hd : Discipline Q hf s₀)
    (hS₀ : S₀.Nodup ∧ ∀ q ∈ S₀, Holder s₀ q ∧ q ≠ a) (hQ : Q a) :
    FrozenStays log ∧ IncSkipsFrozen log ∧
      ((∃ e ∈ log, rcKind e.2 = .mtFrozen) → s.g.FrozenBound a) := by
  -- the count a step finds after a frozen one is in the band
  have band : ∀ {g : GState} {o : Obj}, g.V.heap a = some o → g.FrozenBound a →
      NeverFreedBand o.1.rc := fun ho hb => by
    obtain ⟨o₁, h₁, hb₁⟩ := hb.band; rw [ho] at h₁; cases h₁; exact hb₁
  induction h with
  | done =>
    refine ⟨fun l₁ l₂ e hx => ?_, (fun _ h => nomatch h), fun ⟨_, h, _⟩ => nomatch h⟩
    obtain ⟨x, hx, -⟩ := hx
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp e.symm
    cases hx
  | @inc log S n s s' c p o hr hs _ _ ho hH _ ih =>
    obtain ⟨hF, hI, hz⟩ := ih
    have hds := (hr.inv hd hS₀).1
    have hfo : (∃ e ∈ log, rcKind e.2 = .mtFrozen) → NeverFreedBand o.1.rc := fun hl =>
      band ho (hz hl)
    refine ⟨hF.snoc hfo, hI.snoc fun _ hsk => ?_, fun hl => ?_⟩
    · by_cases h0 : o.1.rc ≤ 0
      · exact incSkipped_frozen_of_nonpos h0 hsk
      · exfalso
        have e := hs.stQ a o hQ ho (by omega)
        rw [hH] at e
        simp only [LeanHeap.setRc, ↓reduceIte, ho, Option.map_some, Option.some.injEq] at e
        exact incRefN_one_ne_of_pos (by omega) (congrArg (fun o' : Obj => o'.1.rc) e)
    · refine hs.frozenBound hds hQ ?_
      by_cases hl' : ∃ e ∈ log, rcKind e.2 = .mtFrozen
      · exact hz hl'
      · obtain ⟨e, he, hfe⟩ := hl
        rcases List.mem_append.mp he with he | he
        · exact absurd ⟨e, he, hfe⟩ hl'
        · rw [List.mem_singleton.mp he] at hfe; exact .of_frozen hds.pendWF ho hfe
  | @dec log S n s s' c p o hr hs _ _ ho _ _ ih =>
    obtain ⟨hF, hI, hz⟩ := ih
    have hds := (hr.inv hd hS₀).1
    have hfo : (∃ e ∈ log, rcKind e.2 = .mtFrozen) → NeverFreedBand o.1.rc := fun hl =>
      band ho (hz hl)
    refine ⟨hF.snoc hfo, hI.snoc (fun h => nomatch h), fun hl => ?_⟩
    refine hs.frozenBound hds hQ ?_
    by_cases hl' : ∃ e ∈ log, rcKind e.2 = .mtFrozen
    · exact hz hl'
    · obtain ⟨e, he, hfe⟩ := hl
      rcases List.mem_append.mp he with he | he
      · exact absurd ⟨e, he, hfe⟩ hl'
      · rw [List.mem_singleton.mp he] at hfe; exact .of_frozen hds.pendWF ho hfe
  | own hr hs _ _ ih =>
    obtain ⟨hF, hI, hz⟩ := ih
    exact ⟨hF, hI, fun hl => hs.frozenBound (hr.inv hd hS₀).1 hQ (hz hl)⟩
  | env hr hs ih =>
    obtain ⟨hF, hI, hz⟩ := ih
    exact ⟨hF, hI, fun hl => hs.frozenBound (hr.inv hd hS₀).1 hQ (hz hl)⟩
  | store hr hs _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨hF, hI, hz⟩ := ih
    exact ⟨hF, hI, fun hl => hs.frozenBound (hr.inv hd hS₀).1 hQ (hz hl)⟩
  | retire hr hs _ _ _ _ _ _ ih =>
    obtain ⟨hF, hI, hz⟩ := ih
    exact ⟨hF, hI, fun hl => hs.frozenBound (hr.inv hd hS₀).1 hQ (hz hl)⟩
  | @dropStored log S n q s s' c p o oa hr hs _ _ _ _ _ _ _ hoa _ _ ih =>
    obtain ⟨hF, hI, hz⟩ := ih
    have hds := (hr.inv hd hS₀).1
    have hzo : (∃ e ∈ log, rcKind e.2 = .mtFrozen) → NeverFreedBand oa.1.rc := fun hl =>
      band hoa (hz hl)
    refine ⟨hF.append_decLog hzo _, hI.append_decLog _ _, fun hl => ?_⟩
    refine hs.frozenBound hds hQ ?_
    by_cases hl' : ∃ e ∈ log, rcKind e.2 = .mtFrozen
    · exact hz hl'
    · obtain ⟨e, he, hfe⟩ := hl
      rcases List.mem_append.mp he with he | he
      · exact absurd ⟨e, he, hfe⟩ hl'
      · exact .of_frozen hds.pendWF hoa (decLog_frozen_back he hfe)

/-- **At the boundary of a labelled run the residue is the leaked
increments**: with every temporary closed (`tempExcess = 0`), from a
state of the ownership discipline, for a protected argument, the
skipped increments are at most the skipped drops, so the residue is
`d - i` `skippedDrop`s and no `skippedInc`. No premise on the history:
the run supplies it (`TempRun.history`, `SkipsOrdered.of_frozen`). -/
theorem TempRun.boundary_sign {A : AddrProfile} {Q : Nat → Prop} {hf : Nat → Nat} {a : Nat}
    {s₀ s : RunState} {S : List Nat} {n : Nat} {log : List (Bool × Int)}
    (h : TempRun A Ψ Q hf a s₀ [] 0 log S n s)
    (hd : Discipline Q hf s₀) (hQ : Q a) (hw : TempWord (log.map Prod.fst))
    (h0 : tempExcess (log.map Prod.fst) = 0) :
    SkipsOrdered a log ∧
    (tempLogSkips a log).count (.skippedInc a) ≤ (tempLogSkips a log).count (.skippedDrop a) ∧
    ∃ L₀, s.g.L.Perm (L₀ ++ tempLogSkips a log) ∧
      let i := (tempLogSkips a log).count (.skippedInc a)
      let d := (tempLogSkips a log).count (.skippedDrop a)
      (s.g.Inv ↔ GlobalInv s.g.V s.g.held (L₀ ++ List.replicate (d - i) (.skippedDrop a)) s.g.D) ∧
      ledgerAt (List.replicate (d - i) (InFlight.skippedDrop a)) a = (d : Int) - i := by
  obtain ⟨hF, hI, -⟩ := h.history hd ⟨List.nodup_nil, nofun⟩ hQ
  have hSO : SkipsOrdered a log := SkipsOrdered.of_frozen hF hI
  have hle := tempLogSkips_sign a hw h0 hSO
  refine ⟨hSO, hle, ?_⟩
  obtain ⟨L₀, hL, hInv, -, -, hR⟩ := h.boundary hd hQ hw
  refine ⟨L₀, hL, ?_⟩
  simp only at hInv hR ⊢
  rw [Nat.min_eq_left hle, Nat.sub_self, List.replicate_zero, List.nil_append] at hInv hR
  exact ⟨hInv, hR⟩

/-- **The residue's sign at the state level**: a state of a `BigTempLive`
window at the call's boundary (`tempExcess = 0`), under the history
premise `SkipsOrdered` (which a labelled run supplies,
`TempRun.boundary_sign`), has as residue `d - i` `skippedDrop`s: the
invariant holds with the temporaries' entries exactly when with those in
their place. -/
theorem BigTempLive.boundary_sign {a : Nat} {win : List (RunState × List (Bool × Int))}
    {stored : RunState × List (Bool × Int) → List Nat} (hq : BigTempLive a win stored)
    {p : RunState × List (Bool × Int)} (hp : p ∈ win) (hmine : p.1.mine a ≤ p.1.g.held a)
    (h0 : tempExcess (p.2.map Prod.fst) = 0) (hS : SkipsOrdered a p.2) :
    (tempLogSkips a p.2).count (.skippedInc a) ≤ (tempLogSkips a p.2).count (.skippedDrop a) ∧
    ∃ L₀, p.1.g.L.Perm (L₀ ++ tempLogSkips a p.2) ∧
      let i := (tempLogSkips a p.2).count (.skippedInc a)
      let d := (tempLogSkips a p.2).count (.skippedDrop a)
      (p.1.g.Inv ↔
        GlobalInv p.1.g.V p.1.g.held (L₀ ++ List.replicate (d - i) (.skippedDrop a)) p.1.g.D) := by
  have hle := tempLogSkips_sign a (hq p hp).2.2.1 h0 hS
  refine ⟨hle, ?_⟩
  obtain ⟨L₀, hL, hInv, -⟩ := hq.boundary hp hmine
  refine ⟨L₀, hL, ?_⟩
  simp only at hInv ⊢
  rw [Nat.min_eq_left hle, Nat.sub_self, List.replicate_zero, List.nil_append] at hInv
  exact hInv

end LeanObjectModel
