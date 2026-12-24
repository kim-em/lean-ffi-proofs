/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Tests for `ActorWitness` (OPSPLIT 3, OP3-6a)

One lifetime `o`, its count at `LEAN_RC_STICKY + 1`, and two actors `a`
and `b`, each of whose tests read that count (`source = 0`):
- **`base`**, the bound tight: `a` lands first, writing `LEAN_RC_STICKY`
  (the crossing, which opens the frozen episode from modification 1), and
  `b`'s stale landing then writes `LEAN_RC_STICKY - 1` into it. Both laws
  hold (`base_coherent`, `base_oneOpen`); each actor lands once in the
  episode (`base_tight`), and the theorem says that is its most
  (`base_atMostOne`).
- **`noCoherent`**: `base` with a second checked add of `a`, tested after
  its first landing but reading the count from before it, landing
  `LEAN_RC_STICKY - 2` in the same episode. One open check per actor
  holds (`noCoherent_oneOpen`); coherence fails (`noCoherent_not`); `a`
  lands twice in the episode (`noCoherent_two`).
- **`twoOpen`**: `base` with a second checked add of `a`, tested before
  its first and landing after it, both of `a`'s tests reading
  `LEAN_RC_STICKY + 1`. Coherence holds (`twoOpen_coherent`); one open
  check per actor fails (`twoOpen_not`); `a` lands twice in the episode
  (`twoOpen_two`).

So the bound depends on both laws: each of the last two witnesses keeps
one and breaks the other, and each breaks the bound.
-/

namespace LeanObjectModelTests.ActorWitness

open LeanObjectModel LeanObjectModel.ActorWitness

def a : ActorId := ⟨0, 0⟩
def b : ActorId := ⟨1, 0⟩
def o : Lifetime := ⟨0x40, 0⟩

def S : Int := Layout.rcSticky

theorem unstuck_S1 : isUnstuckMt (S + 1) = true := by decide
theorem frozen_S : Frozen S := ⟨by decide, by decide⟩
theorem frozen_S1 : Frozen (S - 1) := ⟨by decide, by decide⟩
theorem frozen_S2 : Frozen (S - 2) := ⟨by decide, by decide⟩
theorem not_frozen_S1 : ¬ Frozen (S + 1) := fun h => absurd h.2 (by decide)
theorem wrap_S1 : S = wrap32 (S + 1 - (1 : Nat)) := by decide
theorem wrap_S : S - 1 = wrap32 (S - (1 : Nat)) := by decide
theorem wrap_S' : S - 2 = wrap32 (S - 1 - (1 : Nat)) := by decide

/-! ## The bound tight -/

def baseMo : List Modification :=
  [⟨S + 1, none⟩, ⟨S, some (a, 2)⟩, ⟨S - 1, some (b, 2)⟩]

def ca : CheckedAdd := ⟨a, o, 1, 1, 0, some (2, 1)⟩
def cb : CheckedAdd := ⟨b, o, 1, 1, 0, some (2, 2)⟩

def base : C11Witness :=
  { mo := fun _ => baseMo
    checks := [ca, cb] }

theorem base_mo (p : Lifetime) : base.mo p = baseMo := rfl

theorem base_coherent : Coherent base := by
  intro c hc
  simp only [base, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  all_goals refine ⟨by decide, by decide, ⟨_, by rw [base_mo]; rfl, unstuck_S1⟩, ?_, ?_⟩
  · intro k w p hk hw hp
    rw [base_mo] at hk
    rcases k with _ | _ | _ | k <;> simp [baseMo] at hk <;> subst hk <;>
      simp [ca, a, b] at hw hp ⊢ <;> omega
  · intro p k h
    simp only [ca, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, by decide, _, _, by rw [base_mo]; rfl, by rw [base_mo]; rfl, rfl, wrap_S1⟩
  · intro k w p hk hw hp
    rw [base_mo] at hk
    rcases k with _ | _ | _ | k <;> simp [baseMo] at hk <;> subst hk <;>
      simp [cb, a, b] at hw hp ⊢ <;> omega
  · intro p k h
    simp only [cb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, by decide, _, _, by rw [base_mo]; rfl, by rw [base_mo]; rfl, rfl, wrap_S⟩

/-- A list with at most one element passing a test has a filter of length
at most one. -/
theorem filter_pair_le {α : Type} {f : α → Bool} {x y : α} (h : ¬ (f x = true ∧ f y = true)) :
    ([x, y].filter f).length ≤ 1 := by
  simp only [List.filter_cons, List.filter_nil]
  cases hx : f x <;> cases hy : f y <;> simp_all

theorem base_oneOpen : oneOpenCheck base := by
  intro x p
  apply filter_pair_le
  rintro ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1 h2
  exact absurd (h1.1.trans h2.1.symm) (by decide)

/-- A list of three, no two passing a test: its filter has at most one. -/
theorem filter_triple_le {α : Type} {f : α → Bool} {x y z : α} (hxy : ¬ (f x = true ∧ f y = true))
    (hxz : ¬ (f x = true ∧ f z = true)) (hyz : ¬ (f y = true ∧ f z = true)) :
    ([x, y, z].filter f).length ≤ 1 := by
  simp only [List.filter_cons, List.filter_nil]
  cases hx : f x <;> cases hy : f y <;> cases hz : f z <;> simp_all

/-- The episode from modification 1: modification 0 is not frozen, 1 and 2
are. -/
theorem base_ep (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) : InEpisode base o 1 k := by
  refine ⟨hk1, .inr ?_, ?_⟩
  · rintro ⟨w, hw, hf⟩
    rw [base_mo] at hw
    simp [baseMo] at hw
    subst hw
    exact not_frozen_S1 hf
  · intro j hj1 hj2
    rw [frozenAt, base_mo]
    rcases j with _ | _ | _ | j
    · omega
    · exact ⟨_, rfl, frozen_S⟩
    · exact ⟨_, rfl, frozen_S1⟩
    · omega

/-- **The bound is met**: each actor lands once in the episode from
modification 1, `a` by the crossing, `b` stale. -/
theorem base_tight :
    base.checks[0]? = some ca ∧ ca.actor = a ∧ ca.land = some (2, 1) ∧ Charges base o 1 1 ∧
    base.checks[1]? = some cb ∧ cb.actor = b ∧ cb.land = some (2, 2) ∧ Charges base o 1 2 :=
  ⟨rfl, rfl, rfl, .inl (base_ep 1 (by decide) (by decide)), rfl, rfl, rfl,
    .inl (base_ep 2 (by decide) (by decide))⟩

/-- **And it is the most**: any two of `a`'s landings charging the episode
are one. -/
theorem base_atMostOne {i j p q k l : Nat} {x y : CheckedAdd}
    (hi : base.checks[i]? = some x) (hj : base.checks[j]? = some y)
    (ha : x.actor = y.actor) (ht : x.target = y.target)
    (hx : x.land = some (p, k)) (hy : y.land = some (q, l))
    (hk : Charges base x.target 1 k) (hl : Charges base y.target 1 l) : i = j :=
  atMostOneLandingPerEpisode base_coherent base_oneOpen hi hj ha ht hx hy hk hl

/-! ## Coherence dropped -/

def ca₂ : CheckedAdd := ⟨a, o, 1, 3, 0, some (4, 3)⟩

def noCoherentMo : List Modification := baseMo ++ [⟨S - 2, some (a, 4)⟩]

def noCoherent : C11Witness :=
  { mo := fun _ => noCoherentMo
    checks := [ca, cb, ca₂] }

theorem noCoherent_mo (p : Lifetime) : noCoherent.mo p = noCoherentMo := rfl

theorem noCoherent_not : ¬ Coherent noCoherent := by
  intro h
  have := (h ca₂ (by simp [noCoherent])).2.2.2.1 1 ⟨S, some (a, 2)⟩ 2
    (by rw [noCoherent_mo]; rfl) rfl (by decide)
  simp [ca₂] at this

theorem noCoherent_oneOpen : oneOpenCheck noCoherent := by
  intro x p
  apply filter_triple_le
  · rintro ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1 h2
    exact absurd (h1.1.trans h2.1.symm) (by decide)
  · rintro ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1 h2
    exact absurd (Nat.le_trans h2.2.1 (h1.2.2 2 1 rfl)) (by decide)
  · rintro ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1 h2
    exact absurd (h1.1.trans h2.1.symm) (by decide)

theorem noCoherent_ep (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 3) : InEpisode noCoherent o 1 k := by
  refine ⟨hk1, .inr ?_, ?_⟩
  · rintro ⟨w, hw, hf⟩
    rw [noCoherent_mo] at hw
    simp [noCoherentMo, baseMo] at hw
    subst hw
    exact not_frozen_S1 hf
  · intro j hj1 hj2
    rw [frozenAt, noCoherent_mo]
    rcases j with _ | _ | _ | _ | j
    · omega
    · exact ⟨_, rfl, frozen_S⟩
    · exact ⟨_, rfl, frozen_S1⟩
    · exact ⟨_, rfl, frozen_S2⟩
    · omega

/-- **Two landings of `a` in the episode**, at modifications 1 and 3. -/
theorem noCoherent_two :
    noCoherent.checks[0]? = some ca ∧ noCoherent.checks[2]? = some ca₂ ∧
    ca.actor = ca₂.actor ∧ ca.target = ca₂.target ∧
    ca.land = some (2, 1) ∧ ca₂.land = some (4, 3) ∧
    Charges noCoherent o 1 1 ∧ Charges noCoherent o 1 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl (noCoherent_ep 1 (by decide) (by decide)),
    .inl (noCoherent_ep 3 (by decide) (by decide))⟩

/-! ## One open check per actor dropped -/

/-- `a`'s second checked add, tested at program position 0, before its
first (at 1), and landing at 3, after its first (at 2): both tests read
`LEAN_RC_STICKY + 1`. -/
def ca₀ : CheckedAdd := ⟨a, o, 1, 0, 0, some (3, 3)⟩

def twoOpenMo : List Modification := baseMo ++ [⟨S - 2, some (a, 3)⟩]

def twoOpen : C11Witness :=
  { mo := fun _ => twoOpenMo
    checks := [ca, cb, ca₀] }

theorem twoOpen_mo (p : Lifetime) : twoOpen.mo p = twoOpenMo := rfl

theorem twoOpen_coherent : Coherent twoOpen := by
  intro c hc
  simp only [twoOpen, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals refine ⟨by decide, by decide, ⟨_, by rw [twoOpen_mo]; rfl, unstuck_S1⟩, ?_, ?_⟩
  · intro k w p hk hw hp
    rw [twoOpen_mo] at hk
    rcases k with _ | _ | _ | _ | k <;> simp [twoOpenMo, baseMo] at hk <;> subst hk <;>
      simp [ca, a, b] at hw hp ⊢ <;> omega
  · intro p k h
    simp only [ca, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, by decide, _, _, by rw [twoOpen_mo]; rfl, by rw [twoOpen_mo]; rfl, rfl, wrap_S1⟩
  · intro k w p hk hw hp
    rw [twoOpen_mo] at hk
    rcases k with _ | _ | _ | _ | k <;> simp [twoOpenMo, baseMo] at hk <;> subst hk <;>
      simp [cb, a, b] at hw hp ⊢ <;> omega
  · intro p k h
    simp only [cb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, by decide, _, _, by rw [twoOpen_mo]; rfl, by rw [twoOpen_mo]; rfl, rfl, wrap_S⟩
  · intro k w p hk hw hp
    rw [twoOpen_mo] at hk
    rcases k with _ | _ | _ | _ | k <;> simp [twoOpenMo, baseMo] at hk <;> subst hk <;>
      simp [ca₀, a, b] at hw hp ⊢ <;> omega
  · intro p k h
    simp only [ca₀, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, by decide, _, _, by rw [twoOpen_mo]; rfl, by rw [twoOpen_mo]; rfl, rfl, wrap_S'⟩

open Classical in
/-- **The regression**: at program position 1 both of `a`'s checked adds
are open. -/
theorem twoOpen_not : ¬ oneOpenCheck twoOpen := by
  intro h
  have h2 := two_le_length_filter (l := twoOpen.checks) (i := 0) (j := 2)
    (f := fun c => decide (c.actor = a ∧ c.check ≤ 1 ∧ ∀ q k, c.land = some (q, k) → 1 ≤ q))
    (by decide) rfl rfl
    (decide_eq_true ⟨rfl, by decide, fun q k h => by simp [ca] at h; omega⟩)
    (decide_eq_true ⟨rfl, by decide, fun q k h => by simp [ca₀] at h; omega⟩)
  have := h a 1
  omega

theorem twoOpen_ep (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 3) : InEpisode twoOpen o 1 k := by
  refine ⟨hk1, .inr ?_, ?_⟩
  · rintro ⟨w, hw, hf⟩
    rw [twoOpen_mo] at hw
    simp [twoOpenMo, baseMo] at hw
    subst hw
    exact not_frozen_S1 hf
  · intro j hj1 hj2
    rw [frozenAt, twoOpen_mo]
    rcases j with _ | _ | _ | _ | j
    · omega
    · exact ⟨_, rfl, frozen_S⟩
    · exact ⟨_, rfl, frozen_S1⟩
    · exact ⟨_, rfl, frozen_S2⟩
    · omega

/-- **Two landings of `a` in the episode**, at modifications 1 and 3. -/
theorem twoOpen_two :
    twoOpen.checks[0]? = some ca ∧ twoOpen.checks[2]? = some ca₀ ∧
    ca.actor = ca₀.actor ∧ ca.target = ca₀.target ∧
    ca.land = some (2, 1) ∧ ca₀.land = some (3, 3) ∧
    Charges twoOpen o 1 1 ∧ Charges twoOpen o 1 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl (twoOpen_ep 1 (by decide) (by decide)),
    .inl (twoOpen_ep 3 (by decide) (by decide))⟩

end LeanObjectModelTests.ActorWitness
