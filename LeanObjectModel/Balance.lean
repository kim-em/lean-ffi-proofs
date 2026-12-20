/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RC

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

namespace LeanObjectModel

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

/-! ## Composing balanced steps -/

/-- More consumed references only enlarge the deletion closure. -/
theorem DeletionClosure.mono {H : LeanHeap} {c c' : Nat → Nat} (hle : ∀ x, c x ≤ c' x) {a : Nat}
    (h : DeletionClosure H c a) : DeletionClosure H c' a := by
  induction h with
  | root h => exact .root (Nat.lt_of_lt_of_le h (hle _))
  | child _ hb hr ih => exact .child ih hb hr

/-- A reshape with nothing freed or new keeps every count of references. -/
theorem Reshape.edges_eq {H H' : LeanHeap} (hR : Reshape H H' [] []) {S S' : List Nat}
    (hS : Support H S) (hS' : Support H' S') (x : Nat) : edgesFrom H' S' x = edgesFrom H S x := by
  have hlive : ∀ c, (H c).isSome ↔ (H' c).isSome := fun c => by
    have := hR.keep c (by simp) (by simp)
    cases h1 : H c <;> cases h2 : H' c <;> simp_all
  have hS'' : Support H' S := ⟨hS.1, fun c hc => hS.2 c ((hlive c).mpr hc)⟩
  rw [edgesFrom_support hS' hS'']
  refine (edgesFrom_congr (fun c _ => ?_) x).symm
  have := hR.keep c (by simp) (by simp)
  cases h1 : H c <;> cases h2 : H' c <;> simp_all

/-- Composing a balanced step with one that only moves counts (and
payloads): the consumed and produced references add up. The second step
must not consume or produce a reference to an object the first freed,
must not consume one to an object the first created, and must leave such
an object single-threaded. -/
theorem RCBalanced.trans {H H₁ H₂ : LeanHeap} {c₁ p₁ c₂ p₂ : Nat → Nat}
    (h₁ : RCBalanced H H₁ c₁ p₁) (h₂ : RCBalanced H₁ H₂ c₂ p₂) (hR : Reshape H₁ H₂ [] [])
    (hdead : ∀ x, H₁ x = none → c₂ x = 0 ∧ p₂ x = 0)
    (hfresh : ∀ x o₂, H x = none → H₂ x = some o₂ → c₂ x = 0 ∧ ∃ n, rcKind o₂.1.rc = .st n) :
    RCBalanced H H₂ (fun x => c₁ x + c₂ x) (fun x => p₁ x + p₂ x) := by
  obtain ⟨S, S₁, hS, hS₁, s1, f1, n1⟩ := h₁
  obtain ⟨T₁, T₂, hT₁, hT₂, s2, -, -⟩ := h₂
  have hE₁ : ∀ x, edgesFrom H₁ T₁ x = edgesFrom H₁ S₁ x := edgesFrom_support hT₁ hS₁
  have hE₂ : ∀ x, edgesFrom H₂ T₂ x = edgesFrom H₁ S₁ x := fun x => hR.edges_eq hS₁ hT₂ x
  have hsome : ∀ x, (H₁ x).isSome ↔ (H₂ x).isSome := fun x => by
    have := hR.keep x (by simp) (by simp)
    cases h1 : H₁ x <;> cases h2 : H₂ x <;> simp_all
  refine ⟨S, T₂, hS, hT₂, fun a o o₂ ha ha₂ => ?_, fun a o ha ha₂ => ?_, fun a o₂ ha ha₂ => ?_⟩
  · obtain ⟨o₁, ha₁⟩ := Option.isSome_iff_exists.mp ((hsome a).mpr (by simp [ha₂]))
    obtain ⟨t1, o1, k1⟩ := s1 a o o₁ ha ha₁
    obtain ⟨t2, o2, k2⟩ := s2 a o₁ o₂ ha₁ ha₂
    refine ⟨t2.trans t1, o2.trans o1, ?_⟩
    have := k1.trans k2
    rw [hE₂]; rw [hE₁, hE₂] at this
    have e : ((edgesFrom H₁ S₁ a : Nat) : Int) - edgesFrom H S a - c₁ a + p₁ a +
        ((edgesFrom H₁ S₁ a : Int) - edgesFrom H₁ S₁ a - c₂ a + p₂ a) =
        (edgesFrom H₁ S₁ a : Int) - edgesFrom H S a - ((c₁ a + c₂ a : Nat) : Int) +
          ((p₁ a + p₂ a : Nat) : Int) := by push_cast; omega
    rw [← e]; exact this
  · have ha₁ : H₁ a = none := by
      cases h : H₁ a with
      | none => rfl
      | some _ => have := (hsome a).mp (by simp [h]); simp [ha₂] at this
    obtain ⟨hdc, hlog, h0, hp⟩ := f1 a o ha ha₁
    obtain ⟨hc2, hp2⟩ := hdead a ha₁
    refine ⟨hdc.mono fun x => Nat.le_add_right _ _, by simp only [hlog, hc2, Nat.add_zero],
      by rw [hE₂, h0], by simp only [hp, hp2]⟩
  · obtain ⟨o₁, ha₁⟩ := Option.isSome_iff_exists.mp ((hsome a).mpr (by simp [ha₂]))
    obtain ⟨hk, hc0⟩ := n1 a o₁ ha ha₁
    obtain ⟨-, -, k2⟩ := s2 a o₁ o₂ ha₁ ha₂
    obtain ⟨hc2, n, hn⟩ := hfresh a o₂ ha ha₂
    rw [hk, hn, hE₁, hE₂] at k2
    simp only [CountStep] at k2
    refine ⟨?_, by simp only [hc0, hc2]⟩
    rw [hn, hE₂]; congr 1; simp only; omega

/-! ## `rc_balance` -/

/-- The references one argument consumes: one to `a`. -/
def single (a : Nat) : Nat → Nat := fun c => if c = a then 1 else 0

@[simp] theorem single_self (a : Nat) : single a a = 1 := by simp [single]

theorem single_ne {a c : Nat} (h : c ≠ a) : single a c = 0 := by simp [single, h]

/-- A count move `CountStep` allows, in arithmetic on `m_rc`: a
single-threaded count moved exactly, a multi-threaded one (stored
negated) moved exactly within the band above `LEAN_RC_STICKY_DROP`, no
change at a count with no exact change to make (`d = 0`, persistent or
sticky), or a saturation: a multi-threaded or sticky-drop count into
the sticky-drop or frozen band, a frozen count within it, and a
single-threaded or stuck count to `LEAN_RC_STUCK_ST` or below. -/
def CountArith (rc rc' d : Int) : Prop :=
  (0 < rc ∧ 0 < rc' ∧ rc' = rc + d) ∨
  (rc < 0 ∧ Layout.rcStickyDrop < rc ∧ rc' < 0 ∧ Layout.rcStickyDrop < rc' ∧ rc' = rc - d) ∨
  (rc' = rc ∧ (d = 0 ∨ rc = 0 ∨ rc ≤ Layout.rcStickyDrop)) ∨
  (rc < 0 ∧ Layout.rcSticky < rc ∧ Layout.rcStuckSt < rc' ∧ rc' ≤ Layout.rcStickyDrop) ∨
  (Layout.rcStuckSt < rc ∧ rc ≤ Layout.rcSticky ∧ Layout.rcStuckSt < rc' ∧
    rc' ≤ Layout.rcSticky) ∨
  ((0 < rc ∨ rc ≤ Layout.rcStuckSt) ∧ rc' ≤ Layout.rcStuckSt)

theorem CountArith.countStep {rc rc' d : Int} (h : CountArith rc rc' d) :
    CountStep (rcKind rc) (rcKind rc') d := by
  unfold CountArith at h
  have c1 : Layout.rcStuckSt < Layout.rcSticky := by decide
  have c2 : Layout.rcSticky < Layout.rcStickyDrop := by decide
  have c3 : Layout.rcStickyDrop < 0 := by decide
  rcases rcKind_cases rc with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
  rcases rcKind_cases rc' with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ <;>
  rw [e, e'] <;> simp only [CountStep] <;> omega

/-- A tracked count of at most `m`, in arithmetic on `m_rc`. -/
def TrackedLe (rc : Int) (m : Nat) : Prop :=
  (0 < rc ∧ rc ≤ m) ∨ (rc < 0 ∧ Layout.rcStickyDrop < rc ∧ -rc ≤ m)

theorem TrackedLe.logical {rc : Int} {m : Nat} (h : TrackedLe rc m) :
    ∃ n, (rcKind rc).logical = some n ∧ n ≤ m := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨rc.toNat, rcKind_logical_iff.mpr (.inl ⟨h1, by omega⟩), by omega⟩
  · exact ⟨(-rc).toNat, rcKind_logical_iff.mpr (.inr ⟨h1, h2, by omega⟩), by omega⟩

/-- `rcBalanced_of_reshape` with its count conditions in arithmetic on
`m_rc`, the form `rc_balance` closes. -/
theorem rcBalanced_of_reshape_arith {H H' : LeanHeap} {ext consumed produced : Nat → Nat}
    {F N : List Nat} (hS : RCSoundMT H ext) (hcl : H.Closed) (hR : Reshape H H' F N)
    (hsurv : ∀ c o o', H c = some o → H' c = some o' →
      CountArith o.1.rc o'.1.rc
        ((edgesFrom H' N c : Int) - edgesFrom H F c - consumed c + produced c))
    (hfree : ∀ c ∈ F, ∃ o, H c = some o ∧ TrackedLe o.1.rc (edgesFrom H F c + consumed c) ∧
      consumed c ≤ ext c ∧ DeletionClosure H consumed c ∧ edgesFrom H' N c = 0 ∧ produced c = 0)
    (hnew : ∀ c ∈ N, ∃ o', H' c = some o' ∧
      o'.1.rc = ((edgesFrom H' N c + produced c : Nat) : Int) ∧ 0 < edgesFrom H' N c + produced c ∧
      consumed c = 0) :
    RCBalanced H H' consumed produced := by
  refine rcBalanced_of_reshape hS hcl hR (fun c o o' h h' => (hsurv c o o' h h').countStep)
    (fun c hc => ?_) (fun c hc => ?_)
  · obtain ⟨o, ho, hle, h1, h2, h3, h4⟩ := hfree c hc
    obtain ⟨n, hn, hle'⟩ := hle.logical
    exact ⟨o, n, ho, hn, hle', h1, h2, h3, h4⟩
  · obtain ⟨o', ho', hrc, hpos, h0⟩ := hnew c hc
    exact ⟨o', ho', by rw [hrc]; exact rcKind_st_iff.mpr ⟨by omega, rfl⟩, h0⟩

/-- A step that changes only payloads (scalar data, `m_cs_sz`) keeps a
balance: counts, tags, `m_other` and references are what `RCBalanced`
reads. -/
theorem RCBalanced.of_payload {H H₁ H₂ : LeanHeap} {c p : Nat → Nat} (h : RCBalanced H H₁ c p)
    (hsame : ∀ x, ((H₁ x).map fun o => (o.1.rc, o.1.tag, o.1.other, o.2.refs)) =
      ((H₂ x).map fun o => (o.1.rc, o.1.tag, o.1.other, o.2.refs))) :
    RCBalanced H H₂ c p := by
  obtain ⟨S, S', hS, hS', hsurv, hfree, hnew⟩ := h
  have hget : ∀ x o₂, H₂ x = some o₂ → ∃ o₁, H₁ x = some o₁ ∧ o₁.1.rc = o₂.1.rc ∧
      o₁.1.tag = o₂.1.tag ∧ o₁.1.other = o₂.1.other := fun x o₂ h2 => by
    have := hsame x; rw [h2] at this
    cases h1 : H₁ x with
    | none => rw [h1] at this; cases this
    | some o₁ =>
      rw [h1] at this; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact ⟨o₁, rfl, this.1, this.2.1, this.2.2.1⟩
  have hnone : ∀ x, H₂ x = none → H₁ x = none := fun x h2 => by
    have := hsame x; rw [h2] at this
    cases h1 : H₁ x with
    | none => rfl
    | some o₁ => rw [h1] at this; cases this
  have hE : ∀ a, edgesFrom H₂ S' a = edgesFrom H₁ S' a := fun a =>
    (edgesFrom_congr (fun b _ => by
      have := hsame b
      cases h1 : H₁ b <;> cases h2 : H₂ b <;> simp_all) a).symm
  refine ⟨S, S', hS, ⟨hS'.1, fun x hx => hS'.2 x ?_⟩, ?_, ?_, ?_⟩
  · cases h2 : H₂ x with
    | none => rw [h2] at hx; cases hx
    | some o₂ => obtain ⟨o₁, h1, -⟩ := hget x o₂ h2; simp [h1]
  · intro a o o₂ ha h2
    obtain ⟨o₁, h1, e1, e2, e3⟩ := hget a o₂ h2
    obtain ⟨t, ot, cs⟩ := hsurv a o o₁ ha h1
    rw [hE, ← e1]; exact ⟨e2 ▸ t, e3 ▸ ot, cs⟩
  · intro a o ha h2
    obtain ⟨d, l, e, p0⟩ := hfree a o ha (hnone a h2)
    exact ⟨d, l, by rw [hE]; exact e, p0⟩
  · intro a o₂ ha h2
    obtain ⟨o₁, h1, e1, -, -⟩ := hget a o₂ h2
    obtain ⟨k, c0⟩ := hnew a o₁ ha h1
    exact ⟨by rw [hE, ← e1]; exact k, c0⟩

end LeanObjectModel
