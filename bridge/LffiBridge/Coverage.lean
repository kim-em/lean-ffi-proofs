/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Statement

/-!
# Coverage of `LeanFnSpec.of`, for the scalar signatures

PLAN.md, *`LeanFnSpec.of f`* and milestone 1: binding needs a coverage
proof for the actual Lean signature (every ABI argument tuple a Lean
caller can pass satisfies the bound theorem's entry predicates); `Pre`
is `True` for types every ABI value of which represents a Lean value,
and other scalars (a `Bool`'s `uint8_t`, whose `2` represents nothing)
check their representation in the gate, so the gate must be able to
decide `Pre`.

`Statement.lean` has `of_covers` (arguments that represent Lean values
meet `pre`) and `abiShape_repr` (every value of the C type of a
full-domain type represents one). This file adds:
* `LeanTy.abiCheck`, `LeanTy.argsCheck`: the gate's check, a `Bool`;
  `of_pre_iff`: `(of sig f).toCSpec.pre e` holds exactly when
  `argsCheck sig.args e.args`, so `pre` is decidable (`instDecidablePre`);
* `abiCheck_of_shape`, `of_pre_of_shapes`: for a signature whose argument
  types are full-domain (`LeanTy.Full`: not `Bool`, and `USize` only on a
  64-bit platform), every argument tuple of the C types passes, so `pre`
  is `True` on the C-typed tuples: the gate checks only the symbol;
* `abiCheck_bool`, `of_pre_bool_two`: a `Bool` argument passes exactly
  when it is 0 or 1; a `uint8_t` 2 is refused;
* `res_covered` and `of_post_exists`: the result's instance represents
  every value, so on every admitted entry some result meets `post`
  (`of` is not contradictory).

`USize`: Lean's logic leaves `System.Platform.numBits` open (32 or 64),
so a 64-bit word represents a `USize` only below `USize.size`; on the
64-bit target, where `numBits = 64`, that is every word
(`abiCheck_usize_of_numBits`).
-/

namespace LeanFFI

open VerifiedCC.C (CallEntry)

namespace LeanTy

/-- **The gate's check of one argument**: the lvcc ABI value `a`
represents some value of `t` (`admits_iff`). -/
def abiCheck : LeanTy → VerifiedCC.C.AbiVal → Bool
  | .uint8, .mk w _ => w == 8
  | .uint16, .mk w _ => w == 16
  | .uint32, .mk w _ => w == 32
  | .uint64, .mk w _ => w == 64
  | .usize, .mk w v => w == 64 && decide (v.toNat < USize.size)
  | .bool, .mk w v => w == 8 && (v.toNat == 0 || v.toNat == 1)
  | .float, .sse w _ => w == 64
  | _, _ => false

/-- The ABI value `a` represents some value of `t`. -/
def Admits (t : LeanTy) (a : VerifiedCC.C.AbiVal) : Prop := ∃ x v, t.repr .empty x v ∧ a = v.toC

theorem admits_iff (t : LeanTy) (a : VerifiedCC.C.AbiVal) : t.Admits a ↔ t.abiCheck a = true := by
  constructor
  · rintro ⟨x, v, hr, rfl⟩
    cases t <;> simp only [repr, LeanRepr.repr] at hr
    case float => obtain ⟨b, -, rfl⟩ := hr; rfl
    all_goals subst hr
    case usize =>
      simp only [AbiVal.toC, abiCheck]
      simpa using x.toNat_lt_size
    case bool => cases x <;> rfl
    all_goals rfl
  · intro h
    cases t <;> rcases a with ⟨w, v⟩ | ⟨w, v⟩ | _ <;> simp [abiCheck] at h
    case mpr.uint8.mk => subst h; exact ⟨UInt8.ofBitVec v, _, rfl, rfl⟩
    case mpr.uint16.mk => subst h; exact ⟨UInt16.ofBitVec v, _, rfl, rfl⟩
    case mpr.uint32.mk => subst h; exact ⟨UInt32.ofBitVec v, _, rfl, rfl⟩
    case mpr.uint64.mk => subst h; exact ⟨UInt64.ofBitVec v, _, rfl, rfl⟩
    case mpr.usize.mk =>
      obtain ⟨rfl, hlt⟩ := h
      refine ⟨USize.ofNat v.toNat, _, rfl, ?_⟩
      simp only [AbiVal.toC, USize.toNat_ofNat_of_lt' hlt]
      congr 1
      exact BitVec.eq_of_toNat_eq (by simp)
    case mpr.bool.mk =>
      obtain ⟨rfl, h0 | h1⟩ := h
      · exact ⟨false, _, rfl, by congr 1; exact BitVec.eq_of_toNat_eq (by simp [h0])⟩
      · exact ⟨true, _, rfl, by congr 1; exact BitVec.eq_of_toNat_eq (by simp [h1])⟩
    case mpr.float.sse =>
      subst h
      exact ⟨Float.ofBits (UInt64.ofBitVec v), _, ⟨_, rfl, rfl⟩, rfl⟩

instance (t : LeanTy) (a : VerifiedCC.C.AbiVal) : Decidable (t.Admits a) :=
  decidable_of_iff _ (admits_iff t a).symm

/-- **The gate's check of an argument list**: one admitted value per
argument type. -/
def argsCheck : List LeanTy → List VerifiedCC.C.AbiVal → Bool
  | [], [] => true
  | t :: ts, a :: as => t.abiCheck a && argsCheck ts as
  | _, _ => false

theorem reprArgs_iff : (ts : List LeanTy) → (as : List VerifiedCC.C.AbiVal) →
    ((∃ vs xs, as = vs.map AbiVal.toC ∧ ReprArgs .empty ts xs vs) ↔ argsCheck ts as = true)
  | [], [] => ⟨fun _ => rfl, fun _ => ⟨[], (), rfl, trivial⟩⟩
  | [], a :: as => ⟨fun ⟨vs, _, h, hr⟩ => (by
      cases vs with
      | nil => cases h
      | cons => exact hr.elim), fun h => (by cases h)⟩
  | t :: ts, [] => ⟨fun ⟨vs, _, h, hr⟩ => (by
      cases vs with
      | nil => exact hr.elim
      | cons => cases h), fun h => (by cases h)⟩
  | t :: ts, a :: as => by
    simp only [argsCheck, Bool.and_eq_true, ← admits_iff, ← reprArgs_iff ts as]
    constructor
    · rintro ⟨_ | ⟨v, vs⟩, xs, h, hr⟩
      · exact hr.elim
      · simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨⟨xs.1, v, hr.1, h.1⟩, vs, xs.2, h.2, hr.2⟩
    · rintro ⟨⟨x, v, hr, ha⟩, vs, xs, h, hrs⟩
      exact ⟨v :: vs, (x, xs), by rw [ha, h]; rfl, hr, hrs⟩

/-! ### Full-domain types -/

/-- **A full-domain type**: every value of its C type represents one of
its values. Not `Bool` (a `uint8_t` other than 0 and 1 represents
nothing); `USize` only on a 64-bit platform. -/
def Full (t : LeanTy) : Prop := t ≠ .bool ∧ (t = .usize → System.Platform.numBits = 64)

/-- On the 64-bit platform every word is below `USize.size`. -/
theorem abiCheck_usize_of_numBits (h : System.Platform.numBits = 64) (v : BitVec 64) :
    abiCheck .usize (.mk 64 v) = true := by
  simp only [abiCheck, BEq.rfl, Bool.true_and, decide_eq_true_eq, USize.size, h]
  exact v.isLt

/-- **Every value of the C type of a full-domain type passes the gate.** -/
theorem abiCheck_of_shape {t : LeanTy} (ht : t.Full) {a : VerifiedCC.C.AbiVal} (h : LeanFnSpec.AbiShape t a) :
    t.abiCheck a = true := by
  cases t <;> obtain ⟨w, rfl⟩ := h
  case usize => exact abiCheck_usize_of_numBits (ht.2 rfl) w
  case bool => exact absurd rfl ht.1
  all_goals rfl

/-- **A `Bool` argument passes exactly when it is 0 or 1.** -/
theorem abiCheck_bool (v : BitVec 8) : abiCheck .bool (.mk 8 v) = true ↔ v = 0 ∨ v = 1 := by
  simp only [abiCheck, BEq.rfl, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact .inl (BitVec.eq_of_toNat_eq (by simp [h]))
    · exact .inr (BitVec.eq_of_toNat_eq (by simp [h]))
  · rintro (rfl | rfl) <;> simp

/-- The result's instance represents every value. -/
theorem repr_exists : (t : LeanTy) → (x : t.type) → ∃ v, t.repr .empty x v
  | .uint8, x => repr_exists_uint8 x
  | .uint16, x => repr_exists_uint16 x
  | .uint32, x => repr_exists_uint32 x
  | .uint64, x => repr_exists_uint64 x
  | .usize, x => repr_exists_usize x
  | .bool, x => repr_exists_bool x
  | .float, x => repr_exists_float x

/-- Two values of `t` whose representations have the same lvcc form are
equal: each milestone-1 representation is injective, and `toC` is
injective on the ABI values of one milestone-1 type. -/
theorem repr_toC_inj : (t : LeanTy) → {x y : t.type} → {v w : AbiVal} → t.repr .empty x v → t.repr .empty y w →
    v.toC = w.toC → x = y
  | .float, _, _, _, _, ⟨b, hb, hv⟩, ⟨b', hb', hw⟩, h => by
    subst hv hw
    simp only [AbiVal.toC, VerifiedCC.C.AbiVal.sse.injEq, true_and, heq_eq_eq] at h
    rw [← hb, ← hb', UInt64.toBitVec_inj.mp h]
  | .uint8, x, y, _, _, hv, hw, h => by
    simp only [repr, LeanRepr.repr] at hv hw; subst hv hw
    simp only [AbiVal.toC, VerifiedCC.C.AbiVal.mk.injEq, true_and, heq_eq_eq] at h
    exact UInt8.toBitVec_inj.mp h
  | .uint16, x, y, _, _, hv, hw, h => by
    simp only [repr, LeanRepr.repr] at hv hw; subst hv hw
    simp only [AbiVal.toC, VerifiedCC.C.AbiVal.mk.injEq, true_and, heq_eq_eq] at h
    exact UInt16.toBitVec_inj.mp h
  | .uint32, x, y, _, _, hv, hw, h => by
    simp only [repr, LeanRepr.repr] at hv hw; subst hv hw
    simp only [AbiVal.toC, VerifiedCC.C.AbiVal.mk.injEq, true_and, heq_eq_eq] at h
    exact UInt32.toBitVec_inj.mp h
  | .uint64, x, y, _, _, hv, hw, h => by
    simp only [repr, LeanRepr.repr] at hv hw; subst hv hw
    simp only [AbiVal.toC, VerifiedCC.C.AbiVal.mk.injEq, true_and, heq_eq_eq] at h
    exact UInt64.toBitVec_inj.mp h
  | .usize, x, y, _, _, hv, hw, h => by
    simp only [repr, LeanRepr.repr] at hv hw; subst hv hw
    simp only [AbiVal.toC, VerifiedCC.C.AbiVal.mk.injEq, true_and, heq_eq_eq] at h
    have h' := congrArg BitVec.toNat h
    simp at h'
    exact USize.toNat_inj.mp h'
  | .bool, x, y, _, _, hv, hw, h => by
    simp only [repr, LeanRepr.repr] at hv hw; subst hv hw
    cases x <;> cases y <;> first | rfl | (simp [AbiVal.toC] at h)

theorem reprArgs_toC_inj : {ts : List LeanTy} → {xs ys : Vals ts} → {vs ws : List AbiVal} →
    ReprArgs .empty ts xs vs → ReprArgs .empty ts ys ws → vs.map AbiVal.toC = ws.map AbiVal.toC → xs = ys
  | [], _, _, [], [], _, _, _ => rfl
  | t :: _, xs, ys, _ :: _, _ :: _, ⟨hx, hxs⟩, ⟨hy, hys⟩, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have h1 := repr_toC_inj t hx hy h.1
    have h2 := reprArgs_toC_inj hxs hys h.2
    cases xs; cases ys; simp only at h1 h2; rw [h1, h2]

end LeanTy

namespace LeanFnSpec

/-- **`Pre` is the gate's check** (PLAN.md, milestone 1: the gate checks
the symbol and `Pre`): the precondition of `of sig f` holds exactly when
each argument represents a value of its type (`LeanTy.argsCheck`). -/
theorem of_pre_iff {sig : LeanSig} {f : sig.Fn} {e : CallEntry} :
    (of sig f).toCSpec.pre e ↔ LeanTy.argsCheck sig.args e.args = true := by
  rw [of_pre, ← LeanTy.reprArgs_iff]
  exact ⟨fun ⟨vs, xs, h, hr, _⟩ => ⟨vs, xs, h, hr⟩, fun ⟨vs, xs, h, hr⟩ => ⟨vs, xs, h, hr, LeanTy.domArgs _ xs⟩⟩

/-- **The gate decides `Pre`.** -/
instance instDecidablePre (sig : LeanSig) (f : sig.Fn) (e : CallEntry) : Decidable ((of sig f).toCSpec.pre e) :=
  decidable_of_iff _ of_pre_iff.symm

/-- The arguments `as` have the C types of `ts`, one by one. -/
def ArgShapes : List LeanTy → List VerifiedCC.C.AbiVal → Prop
  | [], [] => True
  | t :: ts, a :: as => AbiShape t a ∧ ArgShapes ts as
  | _, _ => False

/-- **`Pre` is `True` on the C-typed tuples of a full-domain signature**
(PLAN.md, milestone 1): every argument tuple of the C types of a
signature whose argument types are all full-domain meets `pre`, so the
gate checks only the symbol. -/
theorem of_pre_of_shapes {sig : LeanSig} (f : sig.Fn) (hfull : ∀ t ∈ sig.args, t.Full) {e : CallEntry}
    (h : ArgShapes sig.args e.args) : (of sig f).toCSpec.pre e := by
  rw [of_pre_iff]
  generalize sig.args = ts at hfull h
  generalize e.args = as at h
  induction ts generalizing as with
  | nil => cases as with
    | nil => rfl
    | cons => exact h.elim
  | cons t ts ih => cases as with
    | nil => exact h.elim
    | cons a as =>
      simp only [LeanTy.argsCheck, Bool.and_eq_true]
      exact ⟨LeanTy.abiCheck_of_shape (hfull t (List.mem_cons_self ..)) h.1,
        ih (fun t' ht' => hfull t' (List.mem_cons_of_mem _ ht')) as h.2⟩

/-- **A `Bool` argument of 2 is refused**: `uint8_t` 2 represents no
`Bool`, so the gate must check it. -/
theorem of_pre_bool_two (f : LeanSig.Fn ⟨[.bool], .bool⟩) (e : CallEntry) (h : e.args = [.mk 8 2]) :
    ¬ (of ⟨[.bool], .bool⟩ f).toCSpec.pre e := by
  rw [of_pre_iff, h]
  decide

/-- **The result is covered**: on every entry that meets `pre`, some
result meets `post`, whatever the memory and trace after the return. -/
theorem of_post_exists {sig : LeanSig} {f : sig.Fn} {e : CallEntry} (h : (of sig f).toCSpec.pre e) :
    ∃ r, ∀ mf tr, (of sig f).toCSpec.post e r mf tr := by
  obtain ⟨vs₀, xs₀, he₀, hr₀, -⟩ := of_pre.mp h
  obtain ⟨v₀, hv₀⟩ := LeanTy.repr_exists sig.res (LeanTy.Fn.apply f xs₀)
  refine ⟨some v₀.toC, fun mf tr => of_post fun vs xs he hr _ => ⟨v₀, ?_, rfl⟩⟩
  rw [LeanTy.reprArgs_toC_inj hr hr₀ (he.symm.trans he₀)]
  exact hv₀

end LeanFnSpec

end LeanFFI
