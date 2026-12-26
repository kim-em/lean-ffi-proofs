/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RC

/-!
# The actor witness: a checked add's stale landings per episode (OPSPLIT 3, OP3-6a)

A per-location C11 witness of the checked increments on `m_rc`
(`lean_inc_ref_n`'s thread-shared arm, lean.h:733-739, and the runtime's
checked adds through it), and its theorem: an actor (a thread
incarnation) lands at most one checked add in each frozen episode of a
count (`atMostOneLandingPerEpisode`).

The witness has no global order. It records, for each count lifetime,
its modifications in modification order (`C11Witness.mo`, each with the
actor and program position of the write when it is one of a checked
add's), and the passed checked adds (`CheckedAdd`): the actor, the
lifetime, the amount, the check's program position, the modification
its test read (`source`, an index in that lifetime's order) and, when it
landed, its RMW's program position and modification index. It is a
partial witness: its laws constrain the recorded checks only, and see a
prior write of the actor's only when the modification names it (its
`writer`); nothing here shows the records cover every read or every
write of a run. Two laws:
- **`Coherent`**: C11 coherence on one location, the fragment the
  theorem needs (N1570 §5.1.2.4, §7.17.3, on the relaxed `m_rc` of
  docs/TRUST.md's atomic-count row): the test read a count above
  `LEAN_RC_STICKY` (`isUnstuckMt`: it passed); it read no modification
  older than one its own actor wrote earlier in program order
  (write-read coherence); its RMW comes after its check, reads the
  modification just before its own (an RMW reads the last value in
  modification order) and is the actor's, after the test's source
  (read-write coherence), its result the wrapped subtraction of its
  amount.
- **`oneOpenCheck`**: no actor has two passed checked adds open at once
  (lean.h:722-740: the test and the RMW of one `lean_inc_ref_n` run with
  no other code of that thread between; `incRefN`, RC.lean; docs/TRUST.md's
  headroom row, one checked add in flight per thread).

An **episode** of a lifetime is a maximal run of frozen modifications
(`Frozen`: at or below `LEAN_RC_STICKY`, above `LEAN_RC_STUCK_ST`); a
landing **charges** the episode it writes into, or the one just before
it when it is the modification that leaves it (`Charges`).

The theorem is proved from the two laws (it is not a field): a second
passed check of the actor follows its first landing in program order
(`oneOpenCheck`), so reads at or after it (`Coherent`), and before its
own landing; both landings charging one episode, that read is of a frozen
count and cannot have passed.

The bound is per incarnation: C11 bounds neither how many thread
incarnations read one stale count nor how many land in one episode, and
the episode budget (`EpisodeBudget`, `EpisodeReplay.lean`) stays a premise
on the workload.

`ActorId`, `Lifetime`, `Shared`, `Frozen`, `Modification`, `CheckedAdd`,
`C11Witness`, `Coherent`, `oneOpenCheck`, `frozenAt`, `InEpisode` and
`Charges` are trusted (docs/TRUST.md); the theorems are proved.
-/

@[expose] public section

namespace LeanObjectModel
namespace ActorWitness

/-- **A thread incarnation** (trusted, docs/TRUST.md; OP3-6a): a thread
ID and which of the threads to have had it this is. A thread ID reused
after its thread ends is another incarnation. -/
structure ActorId where
  tid : Nat
  incarnation : Nat
  deriving DecidableEq

/-- **A count lifetime** (trusted, docs/TRUST.md; OP3-6a): an object's
address and which allocation there it is. Storage reused is another
lifetime. -/
structure Lifetime where
  addr : Nat
  birth : Nat
  deriving DecidableEq

/-- **A thread-shared count** (trusted, docs/TRUST.md; OP3-6a): negative,
above `LEAN_RC_STUCK_ST`. -/
def Shared (r : Int) : Prop :=
  Layout.rcStuckSt < r ∧ r < 0

/-- **A frozen count** (trusted, docs/TRUST.md; OP3-6a): at or below
`LEAN_RC_STICKY`, above `LEAN_RC_STUCK_ST`: a checked add's test fails
there. -/
def Frozen (r : Int) : Prop :=
  Layout.rcStuckSt < r ∧ r ≤ Layout.rcSticky

/-- **A modification of a count** (trusted, docs/TRUST.md; OP3-6a): the
value written and, when it is a checked add's RMW, its actor and program
position. -/
structure Modification where
  rc : Int
  writer : Option (ActorId × Nat)

/-- **A passed checked add** (trusted, docs/TRUST.md; OP3-6a): its actor,
lifetime and amount; its test's program position (`check`) and the
index, in the lifetime's modification order, of the modification it read
(`source`); and, when it landed, its RMW's program position and
modification index. -/
structure CheckedAdd where
  actor : ActorId
  target : Lifetime
  amount : Nat
  check : Nat
  source : Nat
  land : Option (Nat × Nat)

/-- **The per-location witness** (trusted, docs/TRUST.md; OP3-6a): each
lifetime's modifications in modification order, and the passed checked
adds. -/
structure C11Witness where
  mo : Lifetime → List Modification
  checks : List CheckedAdd

/-- **Coherence on one location** (trusted, docs/TRUST.md; OP3-6a): the
module docstring's first law. -/
def Coherent (h : C11Witness) : Prop :=
  ∀ c ∈ h.checks,
    0 < c.amount ∧ c.amount ≤ Layout.rcIncMax ∧
    (∃ w, (h.mo c.target)[c.source]? = some w ∧ isUnstuckMt w.rc = true) ∧
    (∀ k w p, (h.mo c.target)[k]? = some w →
      w.writer = some (c.actor, p) → p < c.check → k ≤ c.source) ∧
    ∀ p k, c.land = some (p, k) →
      c.check < p ∧ c.source < k ∧
      ∃ before after, (h.mo c.target)[k - 1]? = some before ∧
        (h.mo c.target)[k]? = some after ∧ after.writer = some (c.actor, p) ∧
        after.rc = wrap32 (before.rc - (c.amount : Int))

open Classical in
/-- **One open checked add per actor** (trusted, docs/TRUST.md; OP3-6a):
at each program position of each actor, at most one of its passed
checked adds has its test at or before it and its landing, if any, at
or after it (lean.h:722-740; `incRefN`, RC.lean). -/
noncomputable def oneOpenCheck (h : C11Witness) : Prop :=
  ∀ a p, (h.checks.filter fun c => decide
    (c.actor = a ∧ c.check ≤ p ∧
      ∀ q k, c.land = some (q, k) → p ≤ q)).length ≤ 1

/-- **The `k`th modification of a lifetime is frozen** (trusted,
docs/TRUST.md; OP3-6a). -/
def frozenAt (h : C11Witness) (o : Lifetime) (k : Nat) : Prop :=
  ∃ w, (h.mo o)[k]? = some w ∧ Frozen w.rc

/-- **The episode from `e` reaches `k`** (trusted, docs/TRUST.md;
OP3-6a): the modifications `e` to `k` are frozen and the one before `e`,
if any, is not. -/
def InEpisode (h : C11Witness) (o : Lifetime) (e k : Nat) : Prop :=
  e ≤ k ∧ (e = 0 ∨ ¬ frozenAt h o (e - 1)) ∧
  ∀ j, e ≤ j → j ≤ k → frozenAt h o j

/-- **The modification `k` charges the episode from `e`** (trusted,
docs/TRUST.md; OP3-6a): it is in it, or it is the one leaving it (a
modification of the lifetime, the one after the episode's last). -/
def Charges (h : C11Witness) (o : Lifetime) (e k : Nat) : Prop :=
  InEpisode h o e k ∨ (0 < k ∧ k < (h.mo o).length ∧ InEpisode h o e (k - 1))

/-! ## The theorem -/

theorem Charges.le {h : C11Witness} {o : Lifetime} {e k : Nat} (hc : Charges h o e k) : e ≤ k := by
  rcases hc with hc | ⟨_, _, hc⟩
  · exact hc.1
  · exact Nat.le_trans hc.1 (Nat.sub_le _ _)

/-- Every modification of the episode before one charging it is frozen. -/
theorem Charges.frozen {h : C11Witness} {o : Lifetime} {e l : Nat} (hc : Charges h o e l)
    {j : Nat} (hej : e ≤ j) (hjl : j < l) : frozenAt h o j := by
  rcases hc with hc | ⟨_, _, hc⟩
  · exact hc.2.2 j hej (Nat.le_of_lt hjl)
  · exact hc.2.2 j hej (by omega)

theorem not_frozen_of_unstuck {r : Int} (h : isUnstuckMt r = true) : ¬ Frozen r := by
  simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hf
  exact absurd hf.2 (Int.not_le.mpr h.2)

/-- Two distinct positions of a list satisfying a test: its filter has
two elements. -/
theorem two_le_length_filter {α : Type} {f : α → Bool} :
    ∀ {l : List α} {i j : Nat} {x y : α}, i ≠ j → l[i]? = some x → l[j]? = some y →
      f x = true → f y = true → 2 ≤ (l.filter f).length
  | [], _, _, _, _, _, hi, _, _, _ => by simp at hi
  | z :: l, 0, 0, _, _, hij, _, _, _, _ => absurd rfl hij
  | z :: l, 0, j + 1, x, y, _, hi, hj, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
    subst hi
    have hm : y ∈ l.filter f := List.mem_filter.mpr ⟨List.mem_of_getElem? hj, hy⟩
    have := List.length_pos_of_mem hm
    simp only [List.filter_cons, hx, ite_true, List.length_cons]
    omega
  | z :: l, i + 1, 0, x, y, _, hi, hj, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
    subst hj
    have hm : x ∈ l.filter f := List.mem_filter.mpr ⟨List.mem_of_getElem? hi, hx⟩
    have := List.length_pos_of_mem hm
    simp only [List.filter_cons, hy, ite_true, List.length_cons]
    omega
  | z :: l, i + 1, j + 1, x, y, hij, hi, hj, hx, hy => by
    simp only [List.getElem?_cons_succ] at hi hj
    have := two_le_length_filter (l := l) (fun e => hij (by rw [e])) hi hj hx hy
    simp only [List.filter_cons]
    split
    · simp only [List.length_cons]; omega
    · exact this

open Classical in
/-- The case of `atMostOneLandingPerEpisode` where `x`'s test comes no
later than `y`'s. -/
theorem atMostOne_of_le {h : C11Witness}
    (hc : Coherent h) (ho : oneOpenCheck h)
    {i j e p q k l : Nat} {x y : CheckedAdd}
    (hi : h.checks[i]? = some x) (hj : h.checks[j]? = some y)
    (ha : x.actor = y.actor) (ht : x.target = y.target)
    (hx : x.land = some (p, k)) (hy : y.land = some (q, l))
    (hk : Charges h x.target e k) (hl : Charges h y.target e l)
    (hle : x.check ≤ y.check) : i = j := by
  obtain ⟨-, -, ⟨w, hw, hwu⟩, hyr, hyl⟩ := hc y (List.mem_of_getElem? hj)
  obtain ⟨hxcp, -, -, after, -, hafter, hwr, -⟩ := (hc x (List.mem_of_getElem? hi)).2.2.2.2 p k hx
  obtain ⟨hycq, hysl, -⟩ := hyl q l hy
  by_cases hpq : y.check ≤ p
  · -- both open at `y.check`
    refine Classical.byContradiction fun hij => ?_
    have h2 := two_le_length_filter (f := fun c => decide
      (c.actor = y.actor ∧ c.check ≤ y.check ∧ ∀ q k, c.land = some (q, k) → y.check ≤ q))
      hij hi hj
      (by
        refine decide_eq_true ⟨ha, hle, fun q' k' h' => ?_⟩
        rw [hx] at h'
        cases h'
        exact hpq)
      (by
        refine decide_eq_true ⟨rfl, Nat.le_refl _, fun q' k' h' => ?_⟩
        rw [hy] at h'
        cases h'
        exact Nat.le_of_lt hycq)
    have := ho y.actor y.check
    omega
  · -- `x` landed before `y`'s test: `y` read at or after that landing, in the episode
    have hpy : p < y.check := Nat.lt_of_not_le hpq
    rw [ht] at hafter hk
    have hks : k ≤ y.source := hyr k after p hafter (by rw [hwr, ha]) hpy
    obtain ⟨w', hw', hfz⟩ := hl.frozen (Nat.le_trans hk.le hks) hysl
    rw [hw] at hw'
    cases hw'
    exact absurd hfz (not_frozen_of_unstuck hwu)

/-- **At most one landing per actor per episode**: two passed checked adds
of one actor on one lifetime whose landings charge the same episode are
one (`Coherent` and `oneOpenCheck`, the module docstring). -/
theorem atMostOneLandingPerEpisode {h : C11Witness}
    (hc : Coherent h) (ho : oneOpenCheck h)
    {i j e p q k l : Nat} {x y : CheckedAdd}
    (hi : h.checks[i]? = some x) (hj : h.checks[j]? = some y)
    (ha : x.actor = y.actor) (ht : x.target = y.target)
    (hx : x.land = some (p, k)) (hy : y.land = some (q, l))
    (hk : Charges h x.target e k) (hl : Charges h y.target e l) :
    i = j := by
  rcases Nat.le_total x.check y.check with hle | hle
  · exact atMostOne_of_le hc ho hi hj ha ht hx hy hk hl hle
  · exact (atMostOne_of_le hc ho hj hi ha.symm ht.symm hy hx hl hk hle).symm

end ActorWitness
end LeanObjectModel
