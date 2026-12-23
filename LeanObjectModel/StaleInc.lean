/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DropGlobal

/-!
# An increment whose relaxed test read a stale count (RELAXRF, OPSPLIT 2)

`lean_inc_ref` and `lean_inc_ref_n` test the count with a relaxed load
(`lean_is_unstuck_mt`, lean.h) and then add with `fetch_sub`. Under the
`m_rc` premise's relaxed accesses (PLAN.md decision 32 b) the test may
read a count older than the one the add lands on. The modelled whole
increments (`IncRefN`, and an array copy's element increments) read the
current count. A stale test differs from them in two ways, each one
increment of one object:

- **A stale pass** (`IncAdjust.pass`): the test read a count above the
  frozen band, and the add lands on a count that froze since. The
  modelled increment skipped (a `skippedInc` entry, no write); the
  runtime writes `rc - 1` and records nothing. The adjustment replaces
  the skip by the write, at a count below 0 whose decrement stays
  above `LEAN_RC_STUCK_ST` (the stale-pass headroom premise, `EnvStale`:
  `Headroom` does not charge these passes, so this guard is a premise on
  the workload).
- **A stale skip** (`IncAdjust.skip`): the test read a frozen count that
  a release has since raised. The modelled increment wrote; the runtime
  writes nothing and records a `skippedInc`. The adjustment undoes the
  write (one up, to at most the count before the step) and records the
  skip, at a count its releases in flight (`pr`) leave at
  `LEAN_RC_STICKY_DROP` or below (`GState.LedgerWF.bound`'s).

`IncAdjusts` is a sequence of them after a modelled step, relative to the
state before it (`H₀`, `L₀`): a pass replaces a skip the step recorded,
and a skip undoes a write the step made. Each is one reference: a batch
`lean_inc_ref_n(o, n)` of at most `LEAN_RC_INC_MAX`, which the runtime
decides whole at one test, is `n` of them (a huge one's chunks each
decided at their own test), and a sequence may also mix passes and skips within one
batch, a run the runtime does not make (a sound over-approximation of
other threads' steps, which only widens the rely). Each keeps the count less its
`skippedInc` entries (`IncAdjusts.rc_sub_count`), so the global invariant
(`IncAdjusts.globalCount`). These shapes are shared: another thread's
whole increments (`EnvStale`, `PendStep.resolve`) use them now, and the
call's own increments (OPSPLIT 3) can.

The definitions are trusted (docs/TRUST.md); the lemmas are proved.
-/

@[expose] public section

namespace LeanObjectModel

/-- **One increment's stale relaxed test** (trusted, docs/TRUST.md), after a
modelled step from a heap `H₀` and ledger `L₀`, with `pr` the releases in
flight and `D` the deletion list: see the module docstring. -/
inductive IncAdjust (A : AddrProfile) (H₀ : LeanHeap) (L₀ : List InFlight) (pr : Nat → Nat)
    (D : List Nat) : AllocView → ByteReader → List InFlight → AllocView → ByteReader →
    List InFlight → Prop
  | pass {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight} {c : Nat} {o : Obj} :
      c ∉ D → V.heap c = some o → o.1.rc < 0 → Layout.rcStuckSt < o.1.rc - 1 →
      CountWordAt A V rd c → V.CountApart c →
      L₀.count (.skippedInc c) < L.count (.skippedInc c) → L.Perm (L' ++ [.skippedInc c]) →
      RcUpdate (fun rc => rc - 1) c V rd V' rd' →
      IncAdjust A H₀ L₀ pr D V rd L V' rd' L'
  | skip {V V' : AllocView} {rd rd' : ByteReader} {L : List InFlight} {c : Nat} {o o₀ : Obj} :
      c ∉ D → V.heap c = some o → H₀ c = some o₀ → Layout.rcStuckSt < o.1.rc →
      o.1.rc + 1 ≤ o₀.1.rc → o.1.rc + 1 < 0 → o.1.rc + 1 + pr c ≤ Layout.rcStickyDrop →
      CountWordAt A V rd c → V.CountApart c →
      RcUpdate (fun rc => rc + 1) c V rd V' rd' →
      IncAdjust A H₀ L₀ pr D V rd L V' rd' (L ++ [.skippedInc c])

/-- **A sequence of stale tests** after a modelled step (trusted,
docs/TRUST.md): none, or one more (`IncAdjust`). -/
inductive IncAdjusts (A : AddrProfile) (H₀ : LeanHeap) (L₀ : List InFlight) (pr : Nat → Nat)
    (D : List Nat) : AllocView → ByteReader → List InFlight → AllocView → ByteReader →
    List InFlight → Prop
  | refl {V : AllocView} {rd : ByteReader} {L : List InFlight} : IncAdjusts A H₀ L₀ pr D V rd L V rd L
  | tail {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader} {L L₁ L' : List InFlight} :
      IncAdjusts A H₀ L₀ pr D V rd L V₁ rd₁ L₁ → IncAdjust A H₀ L₀ pr D V₁ rd₁ L₁ V' rd' L' →
      IncAdjusts A H₀ L₀ pr D V rd L V' rd' L'

variable {A : AddrProfile} {H₀ : LeanHeap} {L₀ : List InFlight} {pr : Nat → Nat} {D : List Nat}

namespace IncAdjust

variable {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}

/-- The object an adjustment changes, its count moved by one, nothing else. -/
theorem view (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') :
    ∃ c o d, c ∉ D ∧ V.heap c = some o ∧ (d = -1 ∨ d = 1) ∧
      V' = { V with heap := V.heap.setRc c (o.1.rc + d) } ∧ WritesOnly rd rd' c 4 ∧
      BytesAt rd' c (rcBytes (o.1.rc + d)) := by
  cases h with
  | pass hcD ho _ _ _ _ _ _ hu =>
    obtain ⟨o', ho', hV, hw, hb⟩ := hu
    rw [ho] at ho'; cases ho'
    exact ⟨_, _, -1, hcD, ho, .inl rfl, by rw [hV]; rfl, hw, by simpa [Int.sub_eq_add_neg] using hb⟩
  | skip hcD ho _ _ _ _ _ _ _ hu =>
    obtain ⟨o', ho', hV, hw, hb⟩ := hu
    rw [ho] at ho'; cases ho'
    exact ⟨_, _, 1, hcD, ho, .inr rfl, hV, hw, hb⟩

/-- An adjustment keeps every other ledger entry. -/
theorem count_other (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') {y : InFlight}
    (hy : ∀ a, y ≠ .skippedInc a) : L'.count y = L.count y := by
  cases h with
  | pass _ _ _ _ _ _ _ hp _ =>
    rw [hp.count_eq, List.count_append]
    simp [Ne.symm (hy _)]
  | skip =>
    rw [List.count_append]
    simp [Ne.symm (hy _)]

/-- An adjustment keeps which addresses hold objects. -/
theorem none_iff (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) :
    V'.heap x = none ↔ V.heap x = none := by
  obtain ⟨c, o, d, -, hc, -, hV, -⟩ := h.view
  rw [hV]
  by_cases e : x = c
  · subst e; simp [LeanHeap.setRc, hc]
  · simp [LeanHeap.setRc, e]

/-- An adjustment's ledger: a pass drops one skip of its object, a skip
records one. -/
theorem ledger (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') :
    ∃ c o, V.heap c = some o ∧
      ((V' = { V with heap := V.heap.setRc c (o.1.rc - 1) } ∧ L.Perm (L' ++ [.skippedInc c])) ∨
        (V' = { V with heap := V.heap.setRc c (o.1.rc + 1) } ∧ L' = L ++ [.skippedInc c])) := by
  cases h with
  | pass _ ho _ _ _ _ _ hp hu =>
    obtain ⟨o', ho', hV, -, -⟩ := hu
    rw [ho] at ho'; cases ho'
    exact ⟨_, _, ho, .inl ⟨hV, hp⟩⟩
  | skip _ ho _ _ _ _ _ _ _ hu =>
    obtain ⟨o', ho', hV, -, -⟩ := hu
    rw [ho] at ho'; cases ho'
    exact ⟨_, _, ho, .inr ⟨hV, rfl⟩⟩

/-- An adjustment keeps the count less its skipped increments. -/
theorem rc_sub_count (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) {o o' : Obj}
    (ho : V.heap x = some o) (ho' : V'.heap x = some o') :
    o'.1.rc - (L'.count (.skippedInc x) : Int) = o.1.rc - (L.count (.skippedInc x) : Int) := by
  obtain ⟨c, oc, hc, ⟨hV, hp⟩ | ⟨hV, hL⟩⟩ := h.ledger
  · rw [hV] at ho'
    rw [hp.count_eq, List.count_append]
    by_cases e : x = c
    · subst e
      rw [ho] at hc; cases hc
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
      subst ho'
      simp; omega
    · simp only [LeanHeap.setRc, e, ite_false, ho, Option.some.injEq] at ho'
      subst ho'
      simp [Ne.symm e]
  · rw [hV] at ho'
    rw [hL, List.count_append]
    by_cases e : x = c
    · subst e
      rw [ho] at hc; cases hc
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
      subst ho'
      simp; omega
    · simp only [LeanHeap.setRc, e, ite_false, ho, Option.some.injEq] at ho'
      subst ho'
      simp [Ne.symm e]

end IncAdjust

namespace IncAdjusts

variable {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}

/-- Adjustments keep the allocator's view but the counts. -/
theorem blocks (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') :
    V'.blocks = V.blocks ∧ V'.pending = V.pending := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ h₁ ih =>
    obtain ⟨_, _, _, -, -, -, hV, -⟩ := h₁.view
    rw [hV]; exact ih

theorem none_iff (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) :
    V'.heap x = none ↔ V.heap x = none := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ h₁ ih => exact (h₁.none_iff x).trans ih

/-- Adjustments keep every ledger entry but the skipped increments. -/
theorem count_other (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') {y : InFlight}
    (hy : ∀ a, y ≠ .skippedInc a) : L'.count y = L.count y := by
  induction h with
  | refl => rfl
  | tail _ h₁ ih => rw [h₁.count_other hy, ih]

/-- **Adjustments keep the count less its skipped increments**: a pass
writes one down and drops a skip, a skip writes one up and records one. -/
theorem rc_sub_count (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) {o o' : Obj}
    (ho : V.heap x = some o) (ho' : V'.heap x = some o') :
    o'.1.rc - (L'.count (.skippedInc x) : Int) = o.1.rc - (L.count (.skippedInc x) : Int) := by
  induction h generalizing o' with
  | refl => rw [ho] at ho'; cases ho'; rfl
  | tail _ _ _ =>
    rename_i V₁ _ _ _ _ _ _ _ _ h₁ ih
    cases e : V₁.heap x with
    | none => rw [(h₁.none_iff x).mpr e] at ho'; cases ho'
    | some o₁ => rw [h₁.rc_sub_count x e ho', ih e]

end IncAdjusts

/-- **A stale skip keeps the global invariant**: the count one up and a
skipped increment recorded. -/
theorem _root_.LeanObjectModel.GlobalCount.staleSkip {H : LeanHeap} {held : Nat → Nat}
    {L : List InFlight} {D : List Nat} (h : GlobalCount H held L D) {c : Nat} {o : Obj}
    (ho : H c = some o) (hcD : c ∉ D) (hs : Layout.rcStuckSt < o.1.rc) (hn : o.1.rc + 1 < 0) :
    GlobalCount (H.setRc c (o.1.rc + 1)) held (L ++ [.skippedInc c]) D := by
  have hne : ∀ x, x ≠ c → ledgerAt (L ++ [.skippedInc c]) x = ledgerAt L x :=
    fun x hx => by rw [ledgerAt_append]; simp [ledgerAt, InFlight.target, Ne.symm hx]
  refine h.setRc ho _ (fun x hx => ⟨rfl, hne x hx⟩) (fun _ m' hm' => ?_) (fun x hx hU => ?_)
    (fun src x => ?_)
  · rw [rawCount_neg (by omega) (by omega)] at hm'
    refine ⟨(-o.1.rc).toNat, rawCount_neg (by omega) hs, ?_⟩
    simp only [Option.some.injEq] at hm'
    subst hm'
    rw [ledgerAt_append]
    simp [ledgerAt, InFlight.target, InFlight.weight]; omega
  · have hxc : x ≠ c := fun e => by
      subst e; rcases hx with hx | hx
      · exact hcD hx
      · rw [hx] at ho; cases ho
    exact hU.append_ne (fun y hy => by simp at hy; subst hy; simp [InFlight.target, Ne.symm hxc]) rfl
  · rw [List.count_append]; simp

/-- **A stale pass keeps the global invariant**: a skipped increment
replaced by the write one down. -/
theorem _root_.LeanObjectModel.GlobalCount.stalePass {H : LeanHeap} {held : Nat → Nat}
    {L : List InFlight} {D : List Nat} {c : Nat} (h : GlobalCount H held (L ++ [.skippedInc c]) D) {o : Obj}
    (ho : H c = some o) (hn : o.1.rc < 0) (hs : Layout.rcStuckSt < o.1.rc - 1) :
    GlobalCount (H.setRc c (o.1.rc - 1)) held L D := by
  have h1 : GlobalCount H held (.skippedInc c :: L) D := h.perm (List.perm_append_singleton _ _)
  have h2 : GlobalCount H held (.incPending c :: L) D := h1.swapEntry rfl rfl rfl rfl
  have h3 : GlobalCount H held (L ++ List.replicate 1 (.incPending c)) D :=
    h2.perm (List.perm_append_singleton _ _).symm
  exact h3.commitInc_mt ho hn (by simpa using hs) (by decide)

namespace IncAdjust

variable {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}

theorem globalCount (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') {held : Nat → Nat}
    (hG : GlobalCount V.heap held L D) : GlobalCount V'.heap held L' D := by
  cases h with
  | pass _ ho hn hs _ _ _ hp hu =>
    obtain ⟨o', ho', hV, -, -⟩ := hu
    rw [ho] at ho'; cases ho'
    rw [hV]; exact (hG.perm hp).stalePass ho hn hs
  | skip hcD ho _ hs _ hn _ _ _ hu =>
    obtain ⟨o', ho', hV, -, -⟩ := hu
    rw [ho] at ho'; cases ho'
    rw [hV]; exact hG.staleSkip ho hcD hs hn

/-- An adjustment's whole shape, its object named. -/
theorem shape (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') :
    ∃ c o, c ∉ D ∧ V.heap c = some o ∧
      ((V' = { V with heap := V.heap.setRc c (o.1.rc - 1) } ∧ L.Perm (L' ++ [.skippedInc c]) ∧
          o.1.rc < 0 ∧ Layout.rcStuckSt < o.1.rc - 1 ∧
          L₀.count (.skippedInc c) < L.count (.skippedInc c) ∧
          WritesOnly rd rd' c 4 ∧ BytesAt rd' c (rcBytes (o.1.rc - 1))) ∨
        (V' = { V with heap := V.heap.setRc c (o.1.rc + 1) } ∧ L' = L ++ [.skippedInc c] ∧
          Layout.rcStuckSt < o.1.rc ∧ o.1.rc + 1 < 0 ∧ o.1.rc + 1 + pr c ≤ Layout.rcStickyDrop ∧
          (∃ o₀, H₀ c = some o₀ ∧ o.1.rc + 1 ≤ o₀.1.rc) ∧
          WritesOnly rd rd' c 4 ∧ BytesAt rd' c (rcBytes (o.1.rc + 1)))) := by
  cases h with
  | pass hcD ho hn hs _ _ hlt hp hu =>
    obtain ⟨o', ho', hV, hw, hb⟩ := hu
    rw [ho] at ho'; cases ho'
    exact ⟨_, _, hcD, ho, .inl ⟨hV, hp, hn, hs, hlt, hw, hb⟩⟩
  | skip hcD ho h0 hs hle hn hb _ _ hu =>
    obtain ⟨o', ho', hV, hw, hb'⟩ := hu
    rw [ho] at ho'; cases ho'
    exact ⟨_, _, hcD, ho, .inr ⟨hV, rfl, hs, hn, hb, ⟨_, h0, hle⟩, hw, hb'⟩⟩

/-- An adjusted count stays multi-threaded above `LEAN_RC_STUCK_ST`, below
the count before the adjustment or before the step. -/
theorem rc_bound (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) {o o' : Obj}
    (ho : V.heap x = some o) (ho' : V'.heap x = some o') :
    o' = o ∨ (x ∉ D ∧ o'.1.rc < 0 ∧ Layout.rcStuckSt < o'.1.rc ∧
      (o'.1.rc < o.1.rc ∨ ∃ o₀, H₀ x = some o₀ ∧ o'.1.rc ≤ o₀.1.rc)) := by
  obtain ⟨c, oc, hcD, hc, ⟨hV, -, hn, hs, -⟩ | ⟨hV, -, hs, hn, -, ⟨o₀, h0, hle⟩, -⟩⟩ := h.shape <;>
  · rw [hV] at ho'
    by_cases e : x = c
    · subst e
      rw [ho] at hc; cases hc
      simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
      subst ho'
      first
        | exact .inr ⟨hcD, by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
        | exact .inr ⟨hcD, by dsimp only; omega, by dsimp only; omega, .inr ⟨_, h0, by dsimp only; omega⟩⟩
    · simp only [LeanHeap.setRc, e, ite_false, ho, Option.some.injEq] at ho'
      exact .inl ho'.symm

theorem some_of (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') {x : Nat} {o' : Obj}
    (ho' : V'.heap x = some o') : ∃ o, V.heap x = some o := by
  cases e : V.heap x with
  | some o => exact ⟨o, rfl⟩
  | none => rw [(h.none_iff x).mpr e] at ho'; cases ho'

/-- The skips an adjustment records are of counts its releases in flight
leave at `LEAN_RC_STICKY_DROP` or below, and a pass keeps that. -/
theorem skips (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') (a : Nat) {o' : Obj}
    (ho' : V'.heap a = some o') :
    (L.count (.skippedInc a) < L'.count (.skippedInc a) → o'.1.rc + pr a ≤ Layout.rcStickyDrop) ∧
      ∀ o, V.heap a = some o → o.1.rc + pr a ≤ Layout.rcStickyDrop → o'.1.rc + pr a ≤ Layout.rcStickyDrop := by
  obtain ⟨c, oc, -, hc, ⟨hV, hp, -⟩ | ⟨hV, hL, -, -, hb, -⟩⟩ := h.shape
  · rw [hV] at ho'
    refine ⟨fun hlt => ?_, fun o ho hb => ?_⟩
    · rw [hp.count_eq, List.count_append] at hlt
      by_cases e : a = c
      · subst e; simp at hlt; omega
      · simp [Ne.symm e] at hlt
    · by_cases e : a = c
      · subst e
        rw [ho] at hc; cases hc
        simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
        subst ho'; dsimp only; omega
      · simp only [LeanHeap.setRc, e, ite_false, ho, Option.some.injEq] at ho'
        subst ho'; exact hb
  · rw [hV] at ho'
    subst hL
    by_cases e : a = c
    · subst e
      simp only [LeanHeap.setRc, ite_true, hc, Option.map_some, Option.some.injEq] at ho'
      subst ho'
      exact ⟨fun _ => by dsimp only; omega, fun _ _ _ => by dsimp only; omega⟩
    · simp only [LeanHeap.setRc, e, ite_false] at ho'
      refine ⟨fun hlt => ?_, fun o ho hb => ?_⟩
      · rw [List.count_append] at hlt; simp [Ne.symm e] at hlt
      · rw [ho] at ho'; cases ho'; exact hb

end IncAdjust

namespace IncAdjusts

variable {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}

theorem globalCount (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') {held : Nat → Nat}
    (hG : GlobalCount V.heap held L D) : GlobalCount V'.heap held L' D := by
  induction h with
  | refl => exact hG
  | tail _ h₁ ih => exact h₁.globalCount (ih hG)

/-- **An adjusted count stays multi-threaded above `LEAN_RC_STUCK_ST`**, at
or below the count before the adjustments or before the step. -/
theorem rc_bound (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) {o o' : Obj}
    (ho : V.heap x = some o) (ho' : V'.heap x = some o') :
    o' = o ∨ (x ∉ D ∧ o'.1.rc < 0 ∧ Layout.rcStuckSt < o'.1.rc ∧
      (o'.1.rc < o.1.rc ∨ ∃ o₀, H₀ x = some o₀ ∧ o'.1.rc ≤ o₀.1.rc)) := by
  induction h generalizing o' with
  | refl => rw [ho] at ho'; cases ho'; exact .inl rfl
  | tail _ _ _ =>
    rename_i V₁ _ _ _ _ _ _ _ _ h₁ ih
    cases e : V₁.heap x with
    | none => rw [(h₁.none_iff x).mpr e] at ho'; cases ho'
    | some o₁ =>
      rcases h₁.rc_bound x e ho' with rfl | ⟨hxD, hn, hs, hb⟩
      · exact ih e
      · refine .inr ⟨hxD, hn, hs, ?_⟩
        rcases ih e with rfl | ⟨-, -, -, hb₁⟩
        · exact hb
        · rcases hb with hb | hb
          · rcases hb₁ with hb₁ | hb₁
            · exact .inl (by omega)
            · obtain ⟨o₀, h0, h0'⟩ := hb₁; exact .inr ⟨o₀, h0, by omega⟩
          · exact .inr hb

/-- **The skips adjustments record are bounded**: an object with more
skipped increments after them is at a count its releases in flight leave
at `LEAN_RC_STICKY_DROP` or below. -/
theorem skips (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') (a : Nat) :
    ∀ {o' : Obj}, V'.heap a = some o' → L.count (.skippedInc a) < L'.count (.skippedInc a) →
      o'.1.rc + pr a ≤ Layout.rcStickyDrop := by
  induction h with
  | refl => intro _ _ hlt; omega
  | tail _ _ _ =>
    rename_i V₁ _ _ _ _ L₀' L₁ _ _ h₁ ih
    intro o' ho' hlt
    cases e : V₁.heap a with
    | none => rw [(h₁.none_iff a).mpr e] at ho'; cases ho'
    | some o₁ =>
      by_cases hl : L₀'.count (.skippedInc a) < L₁.count (.skippedInc a)
      · exact (h₁.skips a ho').2 o₁ e (ih e hl)
      · exact (h₁.skips a ho').1 (by omega)

end IncAdjusts

theorem _root_.LeanObjectModel.LeanHeap.setRc_setRc_self (H : LeanHeap) (a : Nat) (r r' : Int) :
    (H.setRc a r).setRc a r' = H.setRc a r' := by
  funext b
  by_cases e : b = a
  · subst e; cases h : H b <;> simp [LeanHeap.setRc, h]
  · simp [LeanHeap.setRc, e]

namespace IncAdjusts

variable {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader} {L₁ L' : List InFlight}

/-- **Adjustments after a count update of one object** touch that object
alone: the whole is a count update of it (`RcUpdate`, to the count `r'`),
the count less its skips kept, and the count, when adjusted, multi-threaded
above `LEAN_RC_STUCK_ST` and below the updated count or the count before. -/
theorem single {f : Int → Int} {a : Nat} (hu : RcUpdate f a V rd V₁ rd₁)
    (hL : ∀ x, x ≠ a → L₁.count (.skippedInc x) = L₀.count (.skippedInc x))
    (h : IncAdjusts A V.heap L₀ pr D V₁ rd₁ L₁ V' rd' L') :
    ∃ o r', V.heap a = some o ∧ RcUpdate (fun _ => r') a V rd V' rd' ∧
      (r' = f o.1.rc ∨ (a ∉ D ∧ r' < 0 ∧ Layout.rcStuckSt < r' ∧ (r' < f o.1.rc ∨ r' ≤ o.1.rc))) ∧
      r' - (L'.count (.skippedInc a) : Int) = f o.1.rc - (L₁.count (.skippedInc a) : Int) ∧
      (∀ x, x ≠ a → L'.count (.skippedInc x) = L₁.count (.skippedInc x)) := by
  obtain ⟨o, ho, hV₁, hw₁, hb₁⟩ := hu
  have hneq : ∀ x, x ≠ a → V₁.heap x = V.heap x := fun x e => by
    rw [hV₁]; simp [LeanHeap.setRc, e]
  -- the invariant: the view a count update of `a` from `V`
  have key : ∃ r', V' = { V with heap := V.heap.setRc a r' } ∧ WritesOnly rd rd' a 4 ∧
      BytesAt rd' a (rcBytes r') ∧ ∀ x, x ≠ a → L'.count (.skippedInc x) = L₁.count (.skippedInc x) := by
    induction h with
    | refl => exact ⟨_, hV₁, hw₁, hb₁, fun _ _ => rfl⟩
    | tail _ h₂ ih =>
      obtain ⟨r, hV, hw, hb, hc⟩ := ih hL hw₁ hb₁
      obtain ⟨c, oc, -, hc', hcase⟩ := h₂.shape
      have hca : c = a := by
        refine Classical.byContradiction fun e => ?_
        rw [hV] at hc'
        simp only [LeanHeap.setRc, e, ite_false] at hc'
        rcases hcase with ⟨-, -, -, -, hlt, -⟩ | ⟨-, -, -, -, -, ⟨o₀, h0, hle⟩, -⟩
        · rw [hc c e, hL c e] at hlt; omega
        · rw [hc'] at h0; cases h0; omega
      subst hca
      rcases hcase with ⟨hV', hp, -, -, -, hw', hb'⟩ | ⟨hV', hL', -, -, -, -, hw', hb'⟩
      · refine ⟨_, by rw [hV', hV, LeanHeap.setRc_setRc_self], fun x hx => ?_, hb', fun x hx => ?_⟩
        · rw [hw' x hx, hw x hx]
        · rw [← hc x hx, hp.count_eq, List.count_append]; simp [Ne.symm hx]
      · refine ⟨_, by rw [hV', hV, LeanHeap.setRc_setRc_self], fun x hx => ?_, hb', fun x hx => ?_⟩
        · rw [hw' x hx, hw x hx]
        · rw [← hc x hx, hL', List.count_append]; simp [Ne.symm hx]
  obtain ⟨r', hV', hw', hb', hc'⟩ := key
  have ho' : V'.heap a = some ({ o.1 with rc := r' }, o.2) := by
    rw [hV']; simp [LeanHeap.setRc, ho]
  have ho₁ : V₁.heap a = some ({ o.1 with rc := f o.1.rc }, o.2) := by
    rw [hV₁]; simp [LeanHeap.setRc, ho]
  refine ⟨o, r', ho, ⟨o, ho, hV', hw', hb'⟩, ?_, h.rc_sub_count a ho₁ ho', hc'⟩
  rcases h.rc_bound a ho₁ ho' with e | ⟨hD, hn, hs, hb⟩
  · left; have := congrArg (fun o : Obj => o.1.rc) e; simpa using this
  · right
    refine ⟨hD, hn, hs, ?_⟩
    rcases hb with hb | ⟨o₀, h0, hle⟩
    · exact .inl hb
    · rw [ho] at h0; cases h0; exact .inr hle

end IncAdjusts

namespace IncAdjusts

variable {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}

/-- **A count that is not multi-threaded above `LEAN_RC_STUCK_ST` is not
adjusted**: a persistent, single-threaded or stuck count stays. -/
theorem fixed (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) {o o' : Obj}
    (ho : V.heap x = some o) (hf : 0 ≤ o.1.rc ∨ o.1.rc ≤ Layout.rcStuckSt)
    (ho' : V'.heap x = some o') : o' = o := by
  induction h generalizing o' with
  | refl => rw [ho] at ho'; cases ho'; rfl
  | tail _ _ _ =>
    rename_i V₁ _ _ _ _ _ _ _ _ h₁ ih
    obtain ⟨o₁, e⟩ := h₁.some_of ho'
    have := ih e
    subst this
    obtain ⟨c, oc, -, hc, hcase⟩ := h₁.shape
    by_cases ex : x = c
    · subst ex; rw [e] at hc; cases hc
      rcases hcase with ⟨-, -, hn', hs', -⟩ | ⟨-, -, hs', hn', -⟩ <;> omega
    · rcases hcase with ⟨hV, -⟩ | ⟨hV, -⟩ <;>
      · rw [hV] at ho'; simp [LeanHeap.setRc, ex, e] at ho'; exact ho'.symm

end IncAdjusts

namespace IncAdjusts

variable {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}

/-- Adjustments drop no skip recorded before the step: a pass replaces only
one the step recorded. -/
theorem count_ge (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') (x : Nat)
    (h0 : L₀.count (.skippedInc x) ≤ L.count (.skippedInc x)) :
    L₀.count (.skippedInc x) ≤ L'.count (.skippedInc x) := by
  induction h with
  | refl => exact h0
  | tail _ h₁ ih =>
    have ih := ih h0
    obtain ⟨c, oc, -, -, ⟨-, hp, -, -, hlt, -⟩ | ⟨-, hL, -⟩⟩ := h₁.shape
    · rw [hp.count_eq, List.count_append] at hlt ih
      by_cases e : x = c
      · subst e; simp at hlt ih ⊢; omega
      · simp [Ne.symm e] at ih ⊢; omega
    · rw [hL, List.count_append]; omega

end IncAdjusts

/-- An adjustment changes a count alone. -/
theorem IncAdjust.body {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}
    (h : IncAdjust A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) {o o' : Obj}
    (ho : V.heap x = some o) (ho' : V'.heap x = some o') : ∃ r, o' = ({ o.1 with rc := r }, o.2) := by
  obtain ⟨c, oc, d, -, hc, -, hV, -⟩ := h.view
  rw [hV] at ho'
  by_cases e : x = c
  · subst e; rw [ho] at hc; cases hc
    simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at ho'
    exact ⟨_, ho'.symm⟩
  · simp only [LeanHeap.setRc, e, ite_false, ho, Option.some.injEq] at ho'
    subst ho'; exact ⟨o.1.rc, rfl⟩

namespace IncAdjusts

variable {V V' : AllocView} {rd rd' : ByteReader} {L L' : List InFlight}

theorem some_of (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') {x : Nat} {o' : Obj}
    (ho' : V'.heap x = some o') : ∃ o, V.heap x = some o := by
  cases e : V.heap x with
  | some o => exact ⟨o, rfl⟩
  | none => rw [(h.none_iff x).mpr e] at ho'; cases ho'

/-- Adjustments change counts alone. -/
theorem body (h : IncAdjusts A H₀ L₀ pr D V rd L V' rd' L') (x : Nat) {o o' : Obj}
    (ho : V.heap x = some o) (ho' : V'.heap x = some o') : ∃ r, o' = ({ o.1 with rc := r }, o.2) := by
  induction h generalizing o' with
  | refl => rw [ho] at ho'; cases ho'; exact ⟨o.1.rc, rfl⟩
  | tail _ _ _ =>
    rename_i V₁ _ _ _ _ _ _ _ _ h₁ ih
    obtain ⟨o₁, e⟩ := h₁.some_of ho'
    obtain ⟨r₁, rfl⟩ := ih e
    obtain ⟨r, rfl⟩ := h₁.body x e ho'
    exact ⟨r, rfl⟩

end IncAdjusts

end LeanObjectModel

