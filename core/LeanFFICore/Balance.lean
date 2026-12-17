/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.RC

/-!
# Balancing references

Lemmas for proving `RCBalanced` with `consumed` and `produced`
references, and the `rc_balance` tactic that applies them.

- The count primitives move a count as `CountStep` says: `decN` by
  minus the number of drops, `incIter` by plus the number of increments,
  and `CountStep` composes (`CountStep.trans`).
- `edgesFrom` splits over lists, and depends only on the references of
  the objects it counts.
- `rcBalanced_of_reshape` is the local form of `RCBalanced`: when a call
  frees the objects `F`, creates the objects `N`, and keeps every other
  object's tag, `m_other` and references, the global edge counts reduce
  to the edges from `F` and from `N`, and, under `RCSoundMT`, a freed
  object needs only its count to be at most its references from `F`
  plus the consumed ones. `rc_balance` applies it and closes the
  remaining arithmetic.
-/

@[expose] public section

namespace LeanFFI

/-! ## Counts -/

theorem rcKind_st_iff {rc : Int} {n : Nat} : rcKind rc = .st n ↔ 0 < rc ∧ (n : Int) = rc := by
  unfold rcKind
  repeat' split
  all_goals simp_all <;> omega

theorem rcKind_mt_iff {rc : Int} {n : Nat} :
    rcKind rc = .mt n ↔ rc < 0 ∧ Layout.rcStickyDrop < rc ∧ (n : Int) = -rc := by
  unfold rcKind
  repeat' split
  all_goals simp_all <;> omega

theorem rcKind_logical_iff {rc : Int} {n : Nat} :
    (rcKind rc).logical = some n ↔ (0 < rc ∧ (n : Int) = rc) ∨
      (rc < 0 ∧ Layout.rcStickyDrop < rc ∧ (n : Int) = -rc) := by
  unfold rcKind
  repeat' split
  all_goals simp_all [RcKind.logical] <;> omega

/-- The 32-bit range of `m_rc`. -/
def RcRange (rc : Int) : Prop := Layout.intMin ≤ rc ∧ rc ≤ Layout.intMax

set_option linter.unusedSimpArgs false in
/-- The six kinds of count, by the value of `m_rc`. -/
theorem rcKind_cases (rc : Int) :
    (0 < rc ∧ rcKind rc = .st rc.toNat) ∨ (rc = 0 ∧ rcKind rc = .persistent) ∨
    (rc < 0 ∧ Layout.rcStickyDrop < rc ∧ rcKind rc = .mt (-rc).toNat) ∨
    (Layout.rcSticky < rc ∧ rc ≤ Layout.rcStickyDrop ∧ rcKind rc = .mtStickyDrop) ∨
    (Layout.rcStuckSt < rc ∧ rc ≤ Layout.rcSticky ∧ rcKind rc = .mtFrozen) ∨
    (rc ≤ Layout.rcStuckSt ∧ rcKind rc = .stuckSt) := by
  have k := (rfl : rcKind rc = rcKind rc)
  conv at k => rhs; unfold rcKind
  have c1 : Layout.rcStuckSt < Layout.rcSticky := by decide
  have c2 : Layout.rcSticky < Layout.rcStickyDrop := by decide
  have c3 : Layout.rcStickyDrop < 0 := by decide
  by_cases h1 : 0 < rc
  · simp only [h1, ite_true] at k; exact .inl ⟨h1, k⟩
  by_cases h2 : rc = 0
  · simp only [h1, h2, ite_true, ite_false] at k; exact .inr (.inl ⟨h2, by subst h2; exact k⟩)
  by_cases h3 : Layout.rcStickyDrop < rc
  · simp only [h1, h2, h3, ite_true, ite_false] at k; exact .inr (.inr (.inl ⟨by omega, h3, k⟩))
  by_cases h4 : Layout.rcSticky < rc
  · simp only [h1, h2, h3, h4, ite_true, ite_false] at k
    exact .inr (.inr (.inr (.inl ⟨h4, by omega, k⟩)))
  by_cases h5 : Layout.rcStuckSt < rc
  · simp only [h1, h2, h3, h4, h5, ite_true, ite_false] at k
    exact .inr (.inr (.inr (.inr (.inl ⟨h5, by omega, k⟩))))
  · simp only [h1, h2, h3, h4, h5, ite_false] at k
    exact .inr (.inr (.inr (.inr (.inr ⟨by omega, k⟩))))

/-- Prove a `CountStep` between the kinds of two counts by cases on both. -/
local macro "count_step" rc:term "," rc':term : tactic =>
  `(tactic| (rcases rcKind_cases $rc with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
    rcases rcKind_cases $rc' with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ <;>
    simp only [e, e', CountStep, Layout.rcStickyDrop, Layout.rcSticky, Layout.rcStuckSt,
      Layout.intMin, Layout.rcIncMax] at * <;> omega))

theorem decN_st {rc : Int} (h : 0 < rc) (k : Nat) :
    decN rc k = if (k : Int) < rc then some (rc - k) else none := by
  induction k with
  | zero => simp [decN, h]
  | succ k ih =>
    rw [decN, ih]
    by_cases hk : (k : Int) < rc
    · simp only [hk, ite_true, Option.bind_some]
      by_cases h1 : (k : Int) + 1 < rc
      · rw [decRef_st (by omega)]; simp [h1]; omega
      · rw [show rc - k = 1 by omega, decRef_one]; simp; omega
    · simp only [hk, ite_false, Option.bind_none]; simp; omega

theorem decN_mt {rc : Int} (h0 : rc < 0) (h1 : Layout.rcStickyDrop < rc) (k : Nat) :
    decN rc k = if (k : Int) < -rc then some (rc + k) else none := by
  induction k with
  | zero => simp [decN]; omega
  | succ k ih =>
    rw [decN, ih]
    by_cases hk : (k : Int) < -rc
    · simp only [hk, ite_true, Option.bind_some]
      have h2 : ¬ 1 < rc + k := by omega
      have h3 : rc + k ≠ 0 := by omega
      have h4 : rc + k ≠ 1 := by omega
      have h5 : ¬(0 ≤ rc + k ∨ rc + k ≤ Layout.rcStickyDrop) := by omega
      unfold decRef decRefCold
      simp only [h2, h3, h4, h5, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hm : rc + k = -1
      · simp [hm]; omega
      · simp [hm]; omega
    · simp only [hk, ite_false, Option.bind_none]; simp; omega

theorem decN_never {rc : Int} (h : rc = 0 ∨ rc ≤ Layout.rcStickyDrop) (k : Nat) :
    decN rc k = some rc := by
  simp only [Layout.rcStickyDrop, Layout.intMin] at h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [decN, ih, Option.bind_some]
    unfold decRef decRefCold
    simp only [Layout.rcStickyDrop, Layout.intMin]
    repeat' split
    all_goals simp_all <;> omega

/-- `k` drops free an object exactly when its count is tracked and at
most `k`. -/
theorem decN_eq_none_iff {rc : Int} {k : Nat} :
    decN rc k = none ↔ ∃ n, (rcKind rc).logical = some n ∧ n ≤ k := by
  simp only [rcKind_logical_iff]
  by_cases h0 : 0 < rc
  · rw [decN_st h0]
    constructor
    · intro h; split at h
      · cases h
      · exact ⟨rc.toNat, .inl ⟨h0, by omega⟩, by omega⟩
    · rintro ⟨n, hn, hk⟩; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · by_cases hm : rc < 0 ∧ Layout.rcStickyDrop < rc
    · rw [decN_mt hm.1 hm.2]
      constructor
      · intro h; split at h
        · cases h
        · exact ⟨(-rc).toNat, .inr ⟨hm.1, hm.2, by omega⟩, by omega⟩
      · rintro ⟨n, hn, hk⟩; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    · rw [decN_never (by omega)]
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro n h; omega

/-- A count that survives `k` drops moved by `-k`. -/
theorem decN_countStep {rc rc' : Int} {k : Nat} (hr : RcRange rc) (h : decN rc k = some rc') :
    CountStep (rcKind rc) (rcKind rc') (-(k : Int)) ∧ RcRange rc' := by
  simp only [RcRange, Layout.intMin, Layout.intMax] at *
  by_cases h0 : 0 < rc
  · rw [decN_st h0] at h; split at h
    · cases h
      rw [rcKind_st (by omega), rcKind_st (by omega)]
      exact ⟨by simp only [CountStep]; omega, by omega⟩
    · cases h
  · by_cases hm : rc < 0 ∧ Layout.rcStickyDrop < rc
    · rw [decN_mt hm.1 hm.2] at h; split at h
      · cases h
        have hk1 := rcKind_mt_iff (rc := rc) (n := (-rc).toNat)
        have hk2 := rcKind_mt_iff (rc := rc + k) (n := (-(rc + k)).toNat)
        simp only [Layout.rcStickyDrop, Layout.intMin] at hm hk1 hk2
        rw [hk1.mpr ⟨hm.1, hm.2, by omega⟩, hk2.mpr ⟨by omega, by omega, by omega⟩]
        exact ⟨by simp only [CountStep]; omega, by omega⟩
      · cases h
    · rw [decN_never (by omega)] at h; cases h
      refine ⟨?_, hr⟩
      count_step rc, rc

/-- `CountStep` composes. -/
theorem CountStep.trans {k k' k'' : RcKind} {d d' : Int} (h : CountStep k k' d)
    (h' : CountStep k' k'' d') : CountStep k k'' (d + d') := by
  cases k <;> cases k' <;> cases k'' <;> simp_all [CountStep] <;> omega

/-- One `lean_inc_ref` moves a count by one. -/
theorem incRefN_one_countStep {rc : Int} (hr : RcRange rc) :
    CountStep (rcKind rc) (rcKind (incRefN rc 1)) 1 ∧ RcRange (incRefN rc 1) := by
  refine ⟨?_, incRefN_range' hr⟩
  have hv : incRefN rc 1 = if 0 < rc then wrap32 (rc + 1)
      else if rc < 0 ∧ Layout.rcSticky < rc then rc - 1 else rc := by
    unfold incRefN isUnstuckMt
    have h1 : ¬ (1 > Layout.rcIncMax) := by decide
    simp only [h1, ite_false]
    by_cases h0 : 0 < rc
    · simp [h0]
    · by_cases hu : rc < 0 ∧ Layout.rcSticky < rc
      · simp only [RcRange, Layout.intMin, Layout.intMax] at hr
        simp [h0, hu, wrap32]; simp only [Layout.rcSticky, Layout.intMin] at hu; omega
      · have : ¬ (rc < 0 ∧ Layout.rcSticky < rc) := hu
        simp only [h0, ite_false] at *
        simp only [Bool.and_eq_true, decide_eq_true_eq, hu, ite_false]
  have hw : ∀ x : Int, Layout.intMin ≤ x → x ≤ Layout.intMax → wrap32 x = x := fun x h1 h2 => by
    simp only [wrap32, Layout.intMin, Layout.intMax] at *; omega
  have hmax : wrap32 (Layout.intMax + 1) = Layout.intMin := by decide
  simp only [RcRange] at hr
  rw [hv]
  by_cases h0 : 0 < rc
  · simp only [h0, ite_true]
    by_cases hm : rc = Layout.intMax
    · subst hm; rw [hmax]; count_step Layout.intMax, Layout.intMin
    · rw [hw _ (by omega) (by simp only [Layout.intMax] at *; omega)]; count_step rc, rc + 1
  · simp only [h0, ite_false]
    split
    · count_step rc, rc - 1
    · count_step rc, rc
where
  incRefN_range' {rc : Int} (hr : RcRange rc) : RcRange (incRefN rc 1) := by
    simp only [RcRange, Layout.intMin, Layout.intMax] at *
    unfold incRefN isUnstuckMt wrap32
    simp only [Layout.rcIncMax, Layout.rcSticky, Layout.intMin]
    repeat' split
    all_goals omega

/-- `m` increments move a count by `m`. -/
theorem incIter_countStep {rc : Int} (hr : RcRange rc) (m : Nat) :
    CountStep (rcKind rc) (rcKind (incIter rc m)) m ∧ RcRange (incIter rc m) := by
  induction m with
  | zero => exact ⟨by cases h : rcKind rc <;> simp [CountStep, incIter, h], hr⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := incRefN_one_countStep ih.2
    exact ⟨by have := ih.1.trans h1; simpa [incIter] using this, h2⟩

/-! ## Edges -/

theorem edgesFrom_nil (H : LeanHeap) (a : Nat) : edgesFrom H [] a = 0 := rfl

theorem edgesFrom_append (H : LeanHeap) (A B : List Nat) (a : Nat) :
    edgesFrom H (A ++ B) a = edgesFrom H A a + edgesFrom H B a := by
  simp [edgesFrom]

theorem edgesFrom_perm {H : LeanHeap} {A B : List Nat} (h : A.Perm B) (a : Nat) :
    edgesFrom H A a = edgesFrom H B a := by
  unfold edgesFrom; exact (h.map _).sum_nat

/-- The count depends only on the references of the objects counted. -/
theorem edgesFrom_congr {H H' : LeanHeap} {A : List Nat}
    (h : ∀ b ∈ A, ((H b).map fun o => o.2.refs) = ((H' b).map fun o => o.2.refs)) (a : Nat) :
    edgesFrom H A a = edgesFrom H' A a := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [edgesFrom_cons, edgesFrom_cons, ih fun c hc => h c (by simp [hc])]
    have hb := h b (by simp)
    cases h1 : H b <;> cases h2 : H' b <;> simp_all

/-- A positive count has a referring object. -/
theorem edgesFrom_pos {H : LeanHeap} {L : List Nat} {a : Nat} (h : 0 < edgesFrom H L a) :
    ∃ b ∈ L, ∃ o, H b = some o ∧ a ∈ o.2.refs := by
  induction L with
  | nil => simp [edgesFrom] at h
  | cons b L ih =>
    rw [edgesFrom_cons] at h
    cases hb : H b with
    | none => simp [hb] at h; obtain ⟨c, hc, o, ho, ha⟩ := ih h; exact ⟨c, by simp [hc], o, ho, ha⟩
    | some o =>
      by_cases hc : 0 < o.2.refs.count a
      · exact ⟨b, by simp, o, hb, List.count_pos_iff.mp hc⟩
      · simp [hb] at h
        obtain ⟨c, hc', o', ho', ha⟩ := ih (by omega)
        exact ⟨c, by simp [hc'], o', ho', ha⟩

/-- Addresses with no object count nothing. -/
theorem edgesFrom_filter_live (H : LeanHeap) (S : List Nat) (a : Nat) :
    edgesFrom H (S.filter fun b => (H b).isSome) a = edgesFrom H S a := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    cases hb : H b with
    | none => simp [hb, edgesFrom_cons, ← ih]
    | some o => simp [hb, edgesFrom_cons, ← ih]

/-- In a closed heap nothing refers to an address with no object. -/
theorem edgesFrom_eq_zero_of_closed {H : LeanHeap} (hcl : H.Closed) {a : Nat} (ha : H a = none)
    (S : List Nat) : edgesFrom H S a = 0 := by
  rcases Nat.eq_zero_or_pos (edgesFrom H S a) with h | h
  · exact h
  · obtain ⟨b, -, o, hb, hr⟩ := edgesFrom_pos h
    have := hcl b o hb a hr
    simp [LeanHeap.Live, ha] at this

/-! ## The local form of `RCBalanced` -/

/-- `H'` comes from `H` by freeing the objects at `F` and creating
objects at `N`: every other address keeps its object's tag, `m_other`
and references, or stays empty. Counts, scalar payloads and the other
header fields may change. -/
structure Reshape (H H' : LeanHeap) (F N : List Nat) : Prop where
  freedNodup : F.Nodup
  newNodup : N.Nodup
  freedLive : ∀ c ∈ F, (H c).isSome
  freed : ∀ c ∈ F, H' c = none
  newFresh : ∀ c ∈ N, H c = none
  newLive : ∀ c ∈ N, (H' c).isSome
  keep : ∀ c, c ∉ F → c ∉ N →
    ((H c).map fun o => (o.1.tag, o.1.other, o.2.refs)) =
      ((H' c).map fun o => (o.1.tag, o.1.other, o.2.refs))

/-- `RCBalanced` from local facts. When `H'` reshapes `H` (`Reshape`), a
surviving count moves by the edges from the new objects, minus those
from the freed ones, minus consumed, plus produced; a freed object's
tracked count is at most its edges from the freed objects and its
consumed references, which the caller held (`consumed ≤ ext`, so
`RCSoundMT` makes the count exact and shows that nothing else refers to
it); and a new object is single-threaded with its edges from the new
objects and its produced references as its count. -/
theorem rcBalanced_of_reshape {H H' : LeanHeap} {ext consumed produced : Nat → Nat}
    {F N : List Nat} (hS : RCSoundMT H ext) (hcl : H.Closed) (hR : Reshape H H' F N)
    (hsurv : ∀ c o o', H c = some o → H' c = some o' →
      CountStep (rcKind o.1.rc) (rcKind o'.1.rc)
        ((edgesFrom H' N c : Int) - edgesFrom H F c - consumed c + produced c))
    (hfree : ∀ c ∈ F, ∃ o n, H c = some o ∧ (rcKind o.1.rc).logical = some n ∧
      n ≤ edgesFrom H F c + consumed c ∧ consumed c ≤ ext c ∧ DeletionClosure H consumed c ∧
      edgesFrom H' N c = 0 ∧ produced c = 0)
    (hnew : ∀ c ∈ N, ∃ o', H' c = some o' ∧
      rcKind o'.1.rc = .st (edgesFrom H' N c + produced c) ∧ consumed c = 0) :
    RCBalanced H H' consumed produced := by
  obtain ⟨S, hSup, hbound⟩ := hS
  let R := S.filter fun b => (H b).isSome && !decide (b ∈ F)
  have hRlive : ∀ c ∈ R, (H c).isSome ∧ c ∉ F := fun c hc => by
    simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact hc.2
  have hRnodup : R.Nodup := hSup.1.filter _
  -- the support of `H` splits into the survivors and the freed objects
  have hperm : (S.filter fun b => (H b).isSome).Perm (R ++ F) := by
    refine (List.perm_ext_iff_of_nodup (hSup.1.filter _) ?_).mpr fun x => ?_
    · refine List.nodup_append.mpr ⟨hRnodup, hR.freedNodup, fun x hx y hy hxy => ?_⟩
      subst hxy; exact (hRlive x hx).2 hy
    · simp only [List.mem_filter, List.mem_append, R, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨hx, hl⟩; by_cases hf : x ∈ F
        · exact .inr hf
        · exact .inl ⟨hx, hl, hf⟩
      · rintro (⟨hx, hl, -⟩ | hf)
        · exact ⟨hx, hl⟩
        · exact ⟨hSup.2 x (hR.freedLive x hf), hR.freedLive x hf⟩
  have hE : ∀ a, edgesFrom H S a = edgesFrom H R a + edgesFrom H F a := fun a => by
    rw [← edgesFrom_filter_live, edgesFrom_perm hperm, edgesFrom_append]
  have hRN : ∀ c ∈ R, c ∉ N := fun c hc hn => by
    have := (hRlive c hc).1; rw [hR.newFresh c hn] at this; cases this
  have hkeepR : ∀ c ∈ R, ((H c).map fun o => o.2.refs) = ((H' c).map fun o => o.2.refs) :=
    fun c hc => by
      have hk := hR.keep c (hRlive c hc).2 (hRN c hc)
      cases h1 : H c <;> cases h2 : H' c <;> simp_all
  have hE' : ∀ a, edgesFrom H' (R ++ N) a = edgesFrom H R a + edgesFrom H' N a := fun a => by
    rw [edgesFrom_append, edgesFrom_congr hkeepR]
  have hSup' : Support H' (R ++ N) := by
    refine ⟨List.nodup_append.mpr ⟨hRnodup, hR.newNodup, fun x hx y hy hxy => ?_⟩, fun c hc => ?_⟩
    · subst hxy; exact hRN x hx hy
    · by_cases hn : c ∈ N
      · exact List.mem_append_right _ hn
      · by_cases hf : c ∈ F
        · rw [hR.freed c hf] at hc; cases hc
        · have hk := hR.keep c hf hn
          refine List.mem_append_left _ ?_
          simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          cases h1 : H c <;> cases h2 : H' c <;> simp_all
          exact hSup.2 c (by simp [h1])
  -- an address that is live before and after is neither freed nor new
  have hboth : ∀ c o o', H c = some o → H' c = some o' → c ∉ F ∧ c ∉ N := fun c o o' h h' =>
    ⟨fun hf => (by rw [hR.freed c hf] at h'; cases h'),
      fun hn => (by rw [hR.newFresh c hn] at h; cases h)⟩
  refine ⟨S, R ++ N, hSup, hSup', fun a o o' h h' => ?_, fun a o h h' => ?_, fun a o' h h' => ?_⟩
  · obtain ⟨hf, hn⟩ := hboth a o o' h h'
    have hk := hR.keep a hf hn
    rw [h, h'] at hk
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    refine ⟨hk.1.symm, hk.2.1.symm, ?_⟩
    have := hsurv a o o' h h'
    rw [hE', hE]
    have e : ((edgesFrom H R a + edgesFrom H' N a : Nat) : Int) - ((edgesFrom H R a +
        edgesFrom H F a : Nat) : Int) - consumed a + produced a =
        (edgesFrom H' N a : Int) - edgesFrom H F a - consumed a + produced a := by omega
    rw [e]; exact this
  · have hf : a ∈ F := by
      by_cases hf : a ∈ F
      · exact hf
      · by_cases hn : a ∈ N
        · rw [hR.newFresh a hn] at h; cases h
        · have hk := hR.keep a hf hn; rw [h, h'] at hk; cases hk
    obtain ⟨o₀, n, h₀, hn, hle, hce, hdc, hN0, hp0⟩ := hfree a hf
    rw [h] at h₀; cases h₀
    have hb := hbound a o n h hn
    rw [hE] at hb
    have hR0 : edgesFrom H R a = 0 := by omega
    refine ⟨hdc, ?_, ?_, hp0⟩
    · rw [hn, hE, hR0]; congr 1; omega
    · rw [hE', hR0, hN0]
  · have hn : a ∈ N := by
      by_cases hn : a ∈ N
      · exact hn
      · by_cases hf : a ∈ F
        · rw [hR.freed a hf] at h'; cases h'
        · have hk := hR.keep a hf hn; rw [h, h'] at hk; cases hk
    obtain ⟨o₁, h₁, hk, hc0⟩ := hnew a hn
    rw [h'] at h₁; cases h₁
    refine ⟨?_, hc0⟩
    rw [hk, hE', edgesFrom_eq_zero_of_closed hcl h R, Nat.zero_add]

end LeanFFI
