/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.FreeFacts
public import LeanObjectModel.CopyFacts
public import LeanObjectModel.View

/-!
# Big numbers (milestone 5)

The runtime contracts of the big-number functions an extern reaches
through `lean.h`'s `Nat` and `Int` primitives (PLAN.md, the
big-number row of *Runtime contracts*), for the pinned runtime
(v4.38.0-rc1), and their facts.

In v4.38.0-rc1 a big number is a `ByteArray` holding its `BigNat`
(`IsBigNum`, `bigNatBytes`, `bigIntBytes`), and the primitives are Lean
code (`Init/Data/Nat/BigRuntime.lean`, exported under the primitives'
names with their arguments borrowed, `@&`; object.cpp:1428-1475 wraps
the rest). That the runtime's numbers are laid out this way is the
trusted premise of the representation (`NumRepr.Lawful` of
`tests/verif/Verif/Init/Data/Nat/BigRuntime.lean`, transcribed as
`IsNat`/`IsInt`), checked by the fixtures. It holds once `Init` is
initialized, as it is before any Lean program's code runs: the
primitives read `System.Platform.numBits`, a constant of `Init.Prelude`,
and before its initializer has run they box only the `Int`s of
magnitude below `2 ^ 30`, returning the others below `2 ^ 31` as big
objects (`fixtures/contracts.c` observed this). The contracts
assume an initialized `Init`.

A contract says which value a result represents and where it lives,
never how the digits are computed. A small result is boxed. A big one
is a fresh `ByteArray` (`NewBig`): its digits are built in a buffer of
`Big.zeros` (`ByteArray.replicate`, so `lean_alloc_sarray` through
`lean_alloc_object`: allocator-backed, `m_cs_sz = 0`, count 1, one-byte
elements), trimmed in place, so its capacity is at least its size. A
remainder may instead be the dividend itself (`SharedBig`): `natMod`
returns `a` when `b = 0`, and `divModBasecase` returns `(empty, a)` when
`a < b` (Init/Data/Nat/Big/Div.lean:204-212), so `lean_nat_big_mod`,
`lean_int_big_mod` and `lean_int_big_emod` may return their first
argument with its count incremented (an `Int` only when it is
non-negative: a negative one's sign byte is trimmed off, which copies).

A zero divisor is answered before anything is allocated
(Init/Data/Nat/BigRuntime.lean:265-269): `lean_nat_big_div` returns
`lean_box(0)` and `lean_nat_big_mod` its first argument with one
`lean_inc`, neither aborting (`NatBigDiv.zero`, `NatBigMod.zero`).

A big result's bytes are within `BigNat`'s bound, `Big.maxBytes = 2 ^ 60`
magnitude bytes and a sign byte (`IsBigNum`, `NewBig`); a larger one is
`Res.oom`, an abort.

On the way a call may allocate temporaries (the `BigNat` of a scalar
operand, `Big.ofUInt64`; the empty `BigNat`; the pair `divMod`
returns) and free them before it returns. Their blocks are fresh storage
apart from the view (`ScratchOnly`): the only caller-visible bytes a
call writes are its result's and the result's count. It also takes
temporary references to its big arguments and drops them; the domains
admit only counts these steps leave unchanged (`TempSafe`, see
*Temporary references*).

Every arithmetic function but a `Nat` division by zero may abort: out of memory in
`lean_alloc_object`, or `Res.oom` (`lean_bignum_panic_out_of_memory`,
object.cpp:1442-1444) when a size would exceed `BigNat`'s bound. The
`Nat` comparisons allocate nothing (object.cpp:1460-1475 answers a
scalar side in C, and two big sides compare in place) and never abort;
an `Int` comparison builds the `BigNat` of a scalar side, so it aborts
only when one side is a scalar. `lean_big_usize_to_nat` and
`lean_big_uint64_to_nat` box a small value without allocating;
`lean_big_int64_to_int` always builds a `BigNat` first.

The theorems: the domains are non-vacuous (`nat_dom`, `int_dom`), the
representations are functions of the heap (`IsNat.unique`,
`IsInt.unique`), and each contract's return keeps the view consistent,
produces only its result's reference, changes no other object, and
returns the representation of the mathematical value
(`BigResult.facts`, `NatResult.facts`, `natAdd_correct`,
`natDecEq_correct`, `natDecLt_correct`, `natDecLe_correct`,
`uint64ToNat_correct`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Representation facts -/

theorem IsBigNum.objPtr {H : LeanHeap} {w : Nat} {bs : List UInt8} (h : IsBigNum H w bs) :
    IsObjPtr w := h.1.1

/-- A word holds at most one byte sequence as a big number. -/
theorem IsBigNum.unique {H : LeanHeap} {w : Nat} {bs bs' : List UInt8} (h : IsBigNum H w bs)
    (h' : IsBigNum H w bs') : bs = bs' := by
  obtain ⟨⟨-, _, _, ho, -⟩, -⟩ := h
  obtain ⟨⟨-, _, _, ho', -⟩, -⟩ := h'
  rw [ho] at ho'
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.sarray.injEq] at ho'
  simpa using ho'.2.2

theorem digitCount_spec (n : Nat) : n < 2 ^ (64 * digitCount n) := by
  unfold digitCount
  split
  · rename_i h; subst h; decide
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

@[simp] theorem bigNatBytes_length (n : Nat) : (bigNatBytes n).length = 8 * digitCount n := by
  simp [bigNatBytes, Layout.bigDigitBytes]

theorem ofLeBytes_bigNatBytes (n : Nat) : ofLeBytes (bigNatBytes n) = n := by
  rw [bigNatBytes, ofLeBytes_leBytes, Nat.mod_eq_of_lt]
  have := digitCount_spec n
  simp only [Layout.bigDigitBytes]
  rwa [← Nat.mul_assoc]

theorem bigNatBytes_injective {m n : Nat} (h : bigNatBytes m = bigNatBytes n) : m = n := by
  rw [← ofLeBytes_bigNatBytes m, h, ofLeBytes_bigNatBytes]

theorem bigIntBytes_injective {i j : Int} (h : bigIntBytes i = bigIntBytes j) : i = j := by
  have hl := congrArg List.length h
  have key : ∀ k : Int, (k.natAbs = i.natAbs) → (k < 0 ↔ i < 0) → k = i := by
    intro k e s
    rcases Int.natAbs_eq_natAbs_iff.mp e with e | e
    · exact e
    · subst e; omega
  simp only [bigIntBytes] at h hl
  by_cases hi : i < 0 <;> by_cases hj : j < 0 <;>
    simp only [hi, hj, ite_true, ite_false, List.length_append, bigNatBytes_length,
      List.length_cons, List.length_nil, List.append_nil] at h hl
  · exact (key j (bigNatBytes_injective (List.append_cancel_right h)).symm
      ⟨fun _ => hi, fun _ => hj⟩).symm
  · omega
  · omega
  · exact (key j (bigNatBytes_injective h).symm ⟨fun h => absurd h hj, fun h => absurd h hi⟩).symm

/-- A `Nat`'s word is a tagged scalar exactly when the value is small. -/
theorem IsNat.isScalar_iff {H : LeanHeap} {w n : Nat} (h : IsNat H w n) :
    IsScalar w ↔ SmallNat n := by
  by_cases hs : SmallNat n
  · rw [IsNat.small hs] at h; subst h; exact ⟨fun _ => hs, fun _ => box_isScalar n⟩
  · rw [IsNat.big hs] at h
    exact ⟨fun hw => absurd hw h.objPtr.not_isScalar, fun h' => absurd h' hs⟩

/-- A word represents at most one `Nat` in a heap. -/
theorem IsNat.unique {H : LeanHeap} {w m n : Nat} (hm : IsNat H w m) (hn : IsNat H w n) : m = n := by
  have em := hm.isScalar_iff
  have en := hn.isScalar_iff
  by_cases hs : SmallNat m
  · have hs' : SmallNat n := en.mp (em.mpr hs)
    rw [IsNat.small hs] at hm; rw [IsNat.small hs'] at hn
    have h1 : m ≤ 2 ^ 63 - 1 := hs
    have h2 : n ≤ 2 ^ 63 - 1 := hs'
    exact box_injective (by omega) (by omega) (hm.symm.trans hn)
  · have hs' : ¬ SmallNat n := fun h => hs (em.mp (en.mpr h))
    rw [IsNat.big hs] at hm; rw [IsNat.big hs'] at hn
    exact bigNatBytes_injective (hm.unique hn)

theorem IsInt.isScalar_iff {H : LeanHeap} {w : Nat} {i : Int} (h : IsInt H w i) :
    IsScalar w ↔ SmallInt i := by
  unfold IsInt at h
  split at h
  · rename_i hs; subst h; exact ⟨fun _ => hs, fun _ => box_isScalar _⟩
  · rename_i hs; exact ⟨fun hw => absurd hw h.objPtr.not_isScalar, fun h' => absurd h' hs⟩

/-- A word represents at most one `Int` in a heap. -/
theorem IsInt.unique {H : LeanHeap} {w : Nat} {i j : Int} (hi : IsInt H w i) (hj : IsInt H w j) :
    i = j := by
  have ei := hi.isScalar_iff
  have ej := hj.isScalar_iff
  by_cases hs : SmallInt i
  · have hs' : SmallInt j := ej.mp (ei.mpr hs)
    simp only [IsInt, hs, hs', ite_true] at hi hj
    have e := box_injective (by omega) (by omega) (hi.symm.trans hj)
    simp only [SmallInt, Layout.minSmallInt, Layout.maxSmallInt] at hs hs'
    omega
  · have hs' : ¬ SmallInt j := fun h => hs (ei.mp (ej.mpr h))
    simp only [IsInt, hs, hs', ite_false] at hi hj
    exact bigIntBytes_injective (hi.unique hj)

/-- A big `Nat`'s magnitude is within `BigNat`'s bound, `Big.maxBytes`. -/
theorem IsNat.bytes_le {H : LeanHeap} {w n : Nat} (h : IsNat H w n) (hs : ¬ SmallNat n) :
    8 * digitCount n ≤ Layout.bigMaxBytes := by
  have := ((IsNat.big hs).mp h).2
  simp only [bigNatBytes_length, Layout.bigMaxBytes] at this ⊢; omega

/-- A big `Int`'s magnitude is within `BigNat`'s bound; only a negative
one's sign byte exceeds it. -/
theorem IsInt.bytes_le {H : LeanHeap} {w : Nat} {i : Int} (h : IsInt H w i) (hs : ¬ SmallInt i) :
    8 * digitCount i.natAbs ≤ Layout.bigMaxBytes := by
  simp only [IsInt, hs, ite_false] at h
  have := h.2
  simp only [bigIntBytes, List.length_append, bigNatBytes_length, Layout.bigMaxBytes] at this ⊢
  split at this <;> simp at this <;> omega

/-! ## Results -/

/-- The header of a big number the runtime builds: `m_rc = 1`,
`m_cs_sz = 0` (`lean_alloc_object`), `m_other` the element size 1 (with
the linearity mark of the array it may be copied from,
`lean_copy_sarray`), tag `LeanScalarArray`. -/
def bigHdr (other : Nat) : ObjHdr := ⟨1, objectCsSz, other, Layout.tagScalarArray⟩

/-- A big number object of capacity `cap` holding `bytes`. -/
def bigObj (other cap : Nat) (bytes : List UInt8) : Obj := (bigHdr other, .sarray cap bytes)

/-- The byte at `x` is in fresh storage apart from `V`: a temporary's
block, which the call allocated and freed. -/
def Scratch (E : RuntimeEnv A) (V : AllocView) (x : Nat) : Prop :=
  ∃ p n, E.Fresh p n ∧ V.Apart p n ∧ p ≤ x ∧ x < p + n

/-- `rd'` differs from `rd` only in scratch storage. -/
def ScratchOnly (E : RuntimeEnv A) (V : AllocView) (rd rd' : ByteReader) : Prop :=
  ∀ x, rd' x ≠ rd x → Scratch E V x

/-- A fresh big number holding `bytes` at `r`: a fresh block of the
allocator (`AllocView.FreshBlock`, as `lean_alloc_object` hands out),
filled with a `ByteArray` of one-byte elements and published as an
allocator-backed object at count 1; besides its bytes only scratch
storage changes. Its bytes are within `BigNat`'s bound (`BigNat.size_le`):
a larger result is `Res.oom`, an abort. -/
def NewBig (E : RuntimeEnv A) (bytes : List UInt8) (V : AllocView) (rd : ByteReader) (r : Nat)
    (V' : AllocView) (rd' : ByteReader) : Prop :=
  bytes.length ≤ Layout.bigMaxBytes + 1 ∧ ∃ other cap, other % Layout.linearMarkMask = 1 ∧
    V.FreshBlock E (bigObj other cap bytes).extent r ∧ ∃ rd₁, ScratchOnly E V rd rd₁ ∧
      WritesOnly rd₁ rd' r (bigObj other cap bytes).extent ∧ ObjAt A rd' r (bigObj other cap bytes) ∧
      V' = V.addObj r (bigObj other cap bytes)

/-- A result that is one of the arguments `share`, already holding
`bytes`, returned with one `lean_inc`. -/
def SharedBig (E : RuntimeEnv A) (bytes : List UInt8) (share : List Nat) (V : AllocView)
    (rd : ByteReader) (r : Nat) (V' : AllocView) (rd' : ByteReader) : Prop :=
  r ∈ share ∧ IsBigNum V.heap r bytes ∧ ∃ rd₁, ScratchOnly E V rd rd₁ ∧ IncEach [r] V rd₁ V' rd'

/-- A number result: the word `w` (its box) when `small`, changing
nothing visible but scratch storage, else a fresh big number holding
`bytes` or an argument of `share` that holds them; or an abort. -/
def BigResult (E : RuntimeEnv A) (small : Prop) [Decidable small] (w : Nat) (bytes : List UInt8)
    (share : List Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => True
  | .ok (r, V', rd') =>
    if small then r = w ∧ V' = V ∧ ScratchOnly E V rd rd'
    else NewBig E bytes V rd r V' rd' ∨ SharedBig E bytes share V rd r V' rd'

/-- A `Nat` result `n`, as `NumRepr.ofBigNat` (Init/Data/Nat/BigRuntime.lean:
155-160) returns it: `lean_box(n)` when small, else a big number; the
result may be one of `share`. -/
def NatResultFrom (share : List Nat) (E : RuntimeEnv A) (n : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop :=
  BigResult E (SmallNat n) (box n) (bigNatBytes n) share V rd

/-- A fresh `Nat` result. -/
abbrev NatResult (E : RuntimeEnv A) := NatResultFrom [] E

/-- An `Int` result `i`, as `NumRepr.ofIntMag` (Init/Data/Nat/BigRuntime.lean:
170-177) returns it: `lean_box((unsigned)i)` when small, else a big
number. -/
def IntResultFrom (share : List Nat) (E : RuntimeEnv A) (i : Int) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop :=
  BigResult E (SmallInt i) (box (i % 2 ^ 32).toNat) (bigIntBytes i) share V rd

/-- A fresh `Int` result. -/
abbrev IntResult (E : RuntimeEnv A) := IntResultFrom [] E

/-! ## Construction from machine integers -/

/-- A conversion's result that is boxed, with no allocation, when small:
an abort only when the result is big. -/
def NoAbortSmall (small : Prop) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  out = .abort → ¬ small

/-- `lean_big_uint64_to_nat(n)` (Init/Data/Nat/BigRuntime.lean:442-443,
`NumRepr.uint64ToNat`, 189-190): `lean_box(n)` when small, else the
`BigNat` `Big.ofUInt64 n`. -/
def BigUInt64ToNat (E : RuntimeEnv A) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  NoAbortSmall (SmallNat n.toNat) out ∧ NatResult E n.toNat V rd out

/-- `lean_big_usize_to_nat(n)` (Init/Data/Nat/BigRuntime.lean:439-440,
`NumRepr.usizeToNat`, 186-187). -/
def BigUSizeToNat (E : RuntimeEnv A) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  NoAbortSmall (SmallNat n.toNat) out ∧ NatResult E n.toNat V rd out

/-- `lean_uint64_to_nat(n)` (lean.h:1882-1887, inline): `lean_box(n)`
for a small `n`, with no call, else `lean_big_uint64_to_nat`. -/
def UInt64ToNat (E : RuntimeEnv A) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if SmallNat n.toNat then out = .ok (box n.toNat, V, rd) else BigUInt64ToNat E n V rd out

/-- `lean_usize_to_nat(n)` (lean.h:1873-1878, inline). -/
def USizeToNat (E : RuntimeEnv A) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if SmallNat n.toNat then out = .ok (box n.toNat, V, rd) else BigUSizeToNat E n V rd out

/-- `lean_big_int64_to_int(n)` (object.cpp:1512-1514, through
`lean_bignum_big_int64_to_int`, Init/Data/Nat/BigRuntime.lean:459-460,
`NumRepr.int64ToInt`, 216-218): the `BigNat` of the magnitude, then
`ofIntMag`. It allocates even for a small value, so it may abort on
any. -/
def BigInt64ToInt (E : RuntimeEnv A) (n : Int64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  IntResult E n.toInt V rd out

/-- `lean_int64_to_int(n)` (lean.h:2118-2123, inline). -/
def Int64ToInt (E : RuntimeEnv A) (n : Int64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if SmallInt n.toInt then out = .ok (box (n.toInt % 2 ^ 32).toNat, V, rd)
  else BigInt64ToInt E n V rd out

/-! ## Temporary references

The exports borrow their arguments, but their code passes a big
argument on to functions that take it owned: it takes a temporary
reference (`lean_inc`, `incRefN rc 1`) and drops it later (`lean_dec`,
`decRef`), possibly nested, so that an argument's count goes through a
sequence of steps whose increments never fall behind the drops (a
`TempWord`). `natMod`'s `divMod a b` for `a < b` keeps one of them as the
result's (`SharedBig`). Which steps each primitive takes is not
transcribed. In the sticky-drop band an increment applies but its drop
does not (`decRefCold` leaves a count at or below `LEAN_RC_STICKY_DROP`
alone), so such a count drifts down, one step per temporary reference;
a single-threaded count near `INT_MAX` would wrap. The domains of the
primitives therefore admit only arguments whose counts the steps leave
as they found them (`TempSafe`): persistent, stuck, or within `2 ^ 30`
of zero. There, any `TempWord` of depth at most `tempDepth` returns the
count (`tempRun_balanced`), or increments it once when it keeps one
reference (`tempRun_keep`). That each primitive's temporary references
to an argument form a `TempWord` is the trusted premise, and its
evidence is an audit of the rc1 code, not a test. The primitives take
at most one reference per big operand slot (`toBigNat` of a borrowed
argument, then the owned call), and a remainder's extraction from the
`divMod` pair a second. The deepest path is Newton division:
`divModNewton` retains the divisor and calls `recip`, each of whose
descents retains at most one more while `L` shrinks to `(L >>> 1) + 1`
until it falls below 2048 (Init/Data/Nat/Big/Div.lean:232-240,
292-299), so at most 56 are outstanding at once, far below `tempDepth`.
The contract fixtures cannot check the bound: they record each count
before and after a call, and balanced extra references leave both
unchanged. -/

/-- The most temporary references a primitive holds to an argument at
once, by the trusted premise above (the audit found at most 56). -/
def tempDepth : Int := 2 ^ 28

/-- A count that balanced temporary references leave unchanged:
persistent, stuck, or within `2 ^ 30` of zero on either side. -/
def TempSafeRc (rc : Int) : Prop :=
  rc = 0 ∨ rc ≤ Layout.rcSticky ∨ (0 < rc ∧ rc ≤ 2 ^ 30) ∨ (-2 ^ 30 ≤ rc ∧ rc < 0)

instance (rc : Int) : Decidable (TempSafeRc rc) := by unfold TempSafeRc; infer_instance

/-- The object at `w`, if any, has a `TempSafeRc` count. -/
def TempSafe (H : LeanHeap) (w : Nat) : Prop := ∀ o, H w = some o → TempSafeRc o.1.rc

/-- One step on a count: an increment (`true`, `lean_inc_ref`) or a drop
(`false`, `lean_dec_ref`), `none` once it freed the object. -/
def tempStep (rc : Option Int) (inc : Bool) : Option Int :=
  rc.bind fun c => if inc then some (incRefN c 1) else decRef c

/-- The count after the steps `w`. -/
def tempRun (rc : Int) (w : List Bool) : Option Int := w.foldl tempStep (some rc)

/-- The references the steps `w` hold at their end. -/
def tempExcess (w : List Bool) : Int := (w.count true : Int) - w.count false

/-- Temporary references: no prefix of the steps drops more than it
took, nor holds more than `tempDepth`. -/
def TempWord (w : List Bool) : Prop :=
  ∀ k, 0 ≤ tempExcess (w.take k) ∧ tempExcess (w.take k) ≤ tempDepth

/-- A count with `k` more references than `rc`, for a `TempSafeRc` one. -/
def tempShift (rc k : Int) : Int :=
  if rc = 0 ∨ rc ≤ Layout.rcSticky then rc else if 0 < rc then rc + k else rc - k

theorem incRefN_one (c : Int) :
    incRefN c 1 = if 0 < c then wrap32 (c + 1) else if isUnstuckMt c then wrap32 (c - 1) else c := by
  simp [incRefN, Layout.rcIncMax]

theorem wrap32_id {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : wrap32 x = x := by
  unfold wrap32; omega

theorem tempStep_shift {rc k : Int} (hs : TempSafeRc rc) (b : Bool)
    (h0 : 0 ≤ k + (if b then 1 else -1)) (h1 : k + (if b then 1 else -1) ≤ tempDepth)
    (hk : 0 ≤ k) (hk' : k ≤ tempDepth) :
    tempStep (some (tempShift rc k)) b = some (tempShift rc (k + if b then 1 else -1)) := by
  have hst : Layout.rcSticky = -2 ^ 31 + 0x10000000 := rfl
  have hsd : Layout.rcStickyDrop = -2 ^ 31 + 0x20000000 := rfl
  simp only [TempSafeRc, tempDepth] at hs h1 hk'
  rcases hs with hs | hs | hs | hs
  · have e : ∀ j, tempShift rc j = 0 := fun j => by simp [tempShift, hs]
    cases b <;> simp [tempStep, e, incRefN_one, decRef, isUnstuckMt]
  · have e : ∀ j, tempShift rc j = rc := fun j => by simp [tempShift, hs]
    have hu : isUnstuckMt rc = false := by simp [isUnstuckMt]; omega
    have hc : decRefCold rc = some rc := by
      simp only [decRefCold]
      rw [ite_eq_left (by omega), ite_eq_left (Or.inr (by omega))]
    cases b <;> simp only [tempStep, e, Option.bind_some, ite_true, Bool.false_eq_true,
      ite_false, incRefN_one, hu, decRef]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), hc]
    · rw [ite_eq_right (by omega)]
  · have e : ∀ j, tempShift rc j = rc + j := fun j => by
      simp only [tempShift]
      rw [ite_eq_right (by omega), ite_eq_left hs.1]
    cases b <;> simp only [tempStep, e, Option.bind_some, ite_true, Bool.false_eq_true,
      ite_false, incRefN_one, decRef] at h0 h1 ⊢
    · rw [ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_left (by omega), wrap32_id (by omega) (by omega)]; congr 1; omega
  · have e : ∀ j, tempShift rc j = rc - j := fun j => by
      simp only [tempShift]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    cases b <;> simp only [tempStep, e, Option.bind_some, ite_true, Bool.false_eq_true,
      ite_false, incRefN_one, decRef] at h0 h1 ⊢
    · have hc : decRefCold (rc - k) = some (rc - (k + -1)) := by
        simp only [decRefCold]
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1; omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hc]
    · have hu : isUnstuckMt (rc - k) = true := by simp [isUnstuckMt]; omega
      rw [ite_eq_right (by omega), hu, ite_eq_left rfl, wrap32_id (by omega) (by omega)]; congr 1; omega

theorem tempRun_shift {rc : Int} (hs : TempSafeRc rc) :
    ∀ (w : List Bool) (k : Int), 0 ≤ k → k ≤ tempDepth →
      (∀ j, 0 ≤ k + tempExcess (w.take j) ∧ k + tempExcess (w.take j) ≤ tempDepth) →
      w.foldl tempStep (some (tempShift rc k)) = some (tempShift rc (k + tempExcess w))
  | [], k, _, _, _ => by simp [tempExcess]
  | b :: w, k, hk, hk', hw => by
    have e1 := hw 1
    simp only [List.take_succ_cons, List.take_zero, tempExcess] at e1
    have hb : tempExcess [b] = if b then 1 else -1 := by cases b <;> simp [tempExcess]
    have e1' : 0 ≤ k + (if b then 1 else -1) ∧ k + (if b then 1 else -1) ≤ tempDepth := by
      rw [← hb]; simpa [tempExcess] using e1
    rw [List.foldl_cons, tempStep_shift hs b e1'.1 e1'.2 hk hk']
    have ih := tempRun_shift hs w (k + if b then 1 else -1) e1'.1 e1'.2 fun j => by
      have := hw (j + 1)
      simp only [List.take_succ_cons, tempExcess, List.count_cons] at this ⊢
      cases b <;> simp at this ⊢ <;> omega
    rw [ih]
    congr 2
    cases b <;> simp [tempExcess] <;> omega

theorem tempShift_zero (rc : Int) : tempShift rc 0 = rc := by
  unfold tempShift; split <;> simp

/-- Balanced temporary references leave a `TempSafeRc` count as it was. -/
theorem tempRun_balanced {rc : Int} {w : List Bool} (hs : TempSafeRc rc) (hw : TempWord w)
    (h0 : tempExcess w = 0) : tempRun rc w = some rc := by
  have := tempRun_shift hs w 0 (by decide) (by decide) fun j => by simpa using hw j
  rw [tempShift_zero, Int.zero_add, h0, tempShift_zero] at this
  exact this

/-- Temporary references that keep one leave a `TempSafeRc` count
incremented once, as `IncEach` of the kept reference has it. -/
theorem tempRun_keep {rc : Int} {w : List Bool} (hs : TempSafeRc rc) (hw : TempWord w)
    (h1 : tempExcess w = 1) : tempRun rc w = some (incIter rc 1) := by
  have := tempRun_shift hs w 0 (by decide) (by decide) fun j => by simpa using hw j
  rw [tempShift_zero, Int.zero_add, h1] at this
  rw [tempRun, this]
  congr 1
  have := tempStep_shift hs true (k := 0) (by decide) (by decide) (by decide) (by decide)
  simp only [tempStep, tempShift_zero, Option.bind_some, ite_true, Option.some.injEq] at this
  simp only [incIter]; exact this.symm

/-! ## Arithmetic

The `lean_nat_big_*` functions borrow their arguments
(Init/Data/Nat/BigRuntime.lean:435, `compiler.exportBorrowAnnotation`;
`lean.h` declares them with plain `lean_object *`, lean.h:1853-1866)
and are called only when one is not a tagged scalar. Their domain
(`NatBigPre`, also that of the comparisons): both arguments represent
`Nat`s, one is big, and both have counts their temporary references
leave unchanged (`TempSafe`). -/

/-- The domain of a binary `lean_nat_big_*` call. -/
def NatBigPre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2) ∧ ¬ (IsScalar a1 ∧ IsScalar a2) ∧
    TempSafe V.heap a1 ∧ TempSafe V.heap a2

/-- A binary `lean_nat_big_*` call returning the `Nat` result of `f`,
which may be the first argument when `mayShare`. -/
def NatBigOp (f : Nat → Nat → Nat) (mayShare : Bool) (E : RuntimeEnv A) (a1 a2 : Nat)
    (V : AllocView) (rd : ByteReader) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧
    NatResultFrom (if mayShare then [a1] else []) E (f n1 n2) V rd out

/-- A binary `lean_nat_big_*` call returning a fresh result. -/
abbrev NatBigBinop (f : Nat → Nat → Nat) (E : RuntimeEnv A) := NatBigOp f false E

/-- `lean_nat_big_add(a1, a2)` (Init/Data/Nat/BigRuntime.lean:483-484,
`NumRepr.natAdd`, 253-254). -/
abbrev NatBigAdd (E : RuntimeEnv A) := NatBigBinop (· + ·) E
/-- `lean_nat_big_sub(a1, a2)` (Init/Data/Nat/BigRuntime.lean:486-487):
truncated subtraction. -/
abbrev NatBigSub (E : RuntimeEnv A) := NatBigBinop (· - ·) E
/-- `lean_nat_big_mul(a1, a2)` (Init/Data/Nat/BigRuntime.lean:489-490). -/
abbrev NatBigMul (E : RuntimeEnv A) := NatBigBinop (· * ·) E
/-- `lean_nat_big_div(a1, a2)` (Init/Data/Nat/BigRuntime.lean:495-496,
`NumRepr.natDiv`, 265-266): for a zero divisor `lean_box(0)`, as
`Nat.div`, before any allocation, so with no abort and no write;
otherwise a fresh result. -/
def NatBigDiv (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧
    if n2 = 0 then out = .ok (box 0, V, rd) else NatResult E (n1 / n2) V rd out

/-- `lean_nat_big_mod(a1, a2)` (Init/Data/Nat/BigRuntime.lean:501-502,
`NumRepr.natMod`, 268-269): for a zero divisor `a1` itself with one
`lean_inc`, before any allocation, so with no abort; otherwise the
remainder, which may be `a1` (a smaller dividend). -/
def NatBigMod (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧
    if n2 = 0 then ∃ V' rd', out = .ok (a1, V', rd') ∧ IncEach [a1] V rd V' rd'
    else NatResultFrom [a1] E (n1 % n2) V rd out

/-- `lean_nat_add(a1, a2)` (lean.h:1896-1901, inline): for two tagged
scalars, `lean_usize_to_nat` of the sum of their payloads (in a 64-bit
`size_t`), else `lean_nat_big_add`. -/
def NatAdd (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then USizeToNat E (UInt64.ofNat (unbox a1 + unbox a2)) V rd out
  else NatBigAdd E a1 a2 V rd out

/-- The domain of a binary `lean_int_big_*` call, also that of the
comparisons: both arguments represent `Int`s, one is big, and both have
`TempSafe` counts. -/
def IntBigPre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ i1 i2, IsInt V.heap a1 i1 ∧ IsInt V.heap a2 i2) ∧ ¬ (IsScalar a1 ∧ IsScalar a2) ∧
    TempSafe V.heap a1 ∧ TempSafe V.heap a2

/-- A binary `lean_int_big_*` call returning the `Int` result of `f`
(`NumRepr.intBinop`, Init/Data/Nat/BigRuntime.lean:347-351), which may
be the first argument when `mayShare`. -/
def IntBigOp (f : Int → Int → Int) (mayShare : Bool) (E : RuntimeEnv A) (a1 a2 : Nat)
    (V : AllocView) (rd : ByteReader) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ i1 i2, IsInt V.heap a1 i1 ∧ IsInt V.heap a2 i2 ∧
    IntResultFrom (if mayShare then [a1] else []) E (f i1 i2) V rd out

/-- A binary `lean_int_big_*` call returning a fresh result. -/
abbrev IntBigBinop (f : Int → Int → Int) (E : RuntimeEnv A) := IntBigOp f false E

/-- `lean_int_big_add(a1, a2)` (Init/Data/Nat/BigRuntime.lean:557-558). -/
abbrev IntBigAdd (E : RuntimeEnv A) := IntBigBinop (· + ·) E
/-- `lean_int_big_sub(a1, a2)` (Init/Data/Nat/BigRuntime.lean:560-561). -/
abbrev IntBigSub (E : RuntimeEnv A) := IntBigBinop (· - ·) E
/-- `lean_int_big_mul(a1, a2)` (Init/Data/Nat/BigRuntime.lean:563-564). -/
abbrev IntBigMul (E : RuntimeEnv A) := IntBigBinop (· * ·) E
/-- `lean_int_big_div(a1, a2)` (Init/Data/Nat/BigRuntime.lean:566-568):
division rounding toward zero, `Int.tdiv`. -/
abbrev IntBigDiv (E : RuntimeEnv A) := IntBigBinop Int.tdiv E
/-- `lean_int_big_mod(a1, a2)` (Init/Data/Nat/BigRuntime.lean:573-575):
`Int.tmod`, which may be `a1` itself. -/
abbrev IntBigMod (E : RuntimeEnv A) := IntBigOp Int.tmod true E
/-- `lean_int_big_ediv(a1, a2)` (Init/Data/Nat/BigRuntime.lean:577-579):
Euclidean division, `Int.ediv`. -/
abbrev IntBigEDiv (E : RuntimeEnv A) := IntBigBinop (· / ·) E
/-- `lean_int_big_emod(a1, a2)` (Init/Data/Nat/BigRuntime.lean:581-582):
`Int.emod`, which may be `a1` itself. -/
abbrev IntBigEMod (E : RuntimeEnv A) := IntBigOp (· % ·) true E

/-! ## Comparisons -/

/-- A `lean_nat_big_{eq,lt,le}` call (object.cpp:1460-1475, then
Init/Data/Nat/BigRuntime.lean:504-511 for two big sides): the relation
`rel` of the represented values; no allocation, no visible write, no
abort. -/
def NatBigCmp (rel : Nat → Nat → Bool) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Bool × AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (b, V', rd') => ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧ b = rel n1 n2 ∧
      V' = V ∧ rd' = rd

/-- `lean_nat_big_eq`. -/
abbrev NatBigEq := NatBigCmp fun m n => decide (m = n)
/-- `lean_nat_big_lt`. -/
abbrev NatBigLt := NatBigCmp fun m n => decide (m < n)
/-- `lean_nat_big_le`. -/
abbrev NatBigLe := NatBigCmp fun m n => decide (m ≤ n)

/-- `lean_nat_dec_eq` / `lean_nat_eq` (lean.h:1972-1984, inline): two
tagged scalars compare as words, else `lean_nat_big_eq`. -/
def NatDecEq (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (decide (a1 = a2), V, rd) else NatBigEq a1 a2 V rd out

/-- `lean_nat_dec_lt` / `lean_nat_lt` (lean.h:2004-2016, inline). -/
def NatDecLt (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (decide (a1 < a2), V, rd) else NatBigLt a1 a2 V rd out

/-- `lean_nat_dec_le` / `lean_nat_le` (lean.h:1990-2002, inline). -/
def NatDecLe (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (decide (a1 ≤ a2), V, rd) else NatBigLe a1 a2 V rd out

/-- A `lean_int_big_{eq,lt,le}` call (Init/Data/Nat/BigRuntime.lean:
584-591, `NumRepr.intCmp`, 357-361): the relation of the represented
values. A scalar side's `BigNat` is a temporary, so the call may abort
then, and writes only scratch storage. -/
def IntBigCmp (rel : Int → Int → Bool) (E : RuntimeEnv A) (a1 a2 : Nat) (V : AllocView)
    (rd : ByteReader) : Outcome (Bool × AllocView × ByteReader) → Prop
  | .abort => IsScalar a1 ∨ IsScalar a2
  | .ok (b, V', rd') => ∃ i1 i2, IsInt V.heap a1 i1 ∧ IsInt V.heap a2 i2 ∧ b = rel i1 i2 ∧
      V' = V ∧ ScratchOnly E V rd rd'

/-! ## Facts -/

/-- Writes to scratch storage keep the view consistent. -/
theorem AllocView.WF.scratch {E : RuntimeEnv A} {V : AllocView} {rd rd' : ByteReader}
    (hV : V.WF A rd) (h : ScratchOnly E V rd rd') : V.WF A rd' := by
  obtain ⟨hE, h1, h2, h3, h4, hW⟩ := hV
  refine ⟨⟨fun a o ha => (hE.objAt ha).frame fun x h1 h2 => ?_, hE.2.1, hE.2.2⟩, h1, h2, h3, h4,
    fun x b hb => ?_⟩
  · apply Classical.byContradiction
    intro hne
    obtain ⟨p, n, -, hap, hp1, hp2⟩ := h x hne
    rcases hap.1 a o ha with h3 | h3 <;> omega
  · by_cases hx : rd' x = rd x
    · exact hW x b (hx ▸ hb)
    · obtain ⟨p, n, hf, -, -, hp2⟩ := h x hx
      have := E.fresh_ok _ _ hf
      simp only [AddrProfile.RangeOK] at this
      omega

/-- A big number object at a pointer is a big number. -/
theorem IsBigNum.ofHeap {H : LeanHeap} {r other cap : Nat} {bytes : List UInt8}
    (hr : IsObjPtr r) (hh : H r = some (bigObj other cap bytes))
    (he : other % Layout.linearMarkMask = 1) (hl : bytes.length ≤ Layout.bigMaxBytes + 1) :
    IsBigNum H r bytes :=
  ⟨⟨hr, bigHdr other, cap, by simpa [bigObj] using hh, rfl, by
    simp only [ObjHdr.elemSize, bigHdr]; exact he⟩, hl⟩

/-- A fresh big number: the view stays consistent, the result holds
`bytes` at count 1, the call produces exactly its reference, and no
other object changes. -/
theorem NewBig.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {bytes : List UInt8} {r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h : NewBig E bytes V rd r V' rd') :
    V'.WF A rd' ∧ IsBigNum V'.heap r bytes ∧ V.heap r = none ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (single r) ∧ ∀ c, c ≠ r → V'.heap c = V.heap c := by
  obtain ⟨hl, other, cap, he, hf, rd₁, hsc, hw, ho, rfl⟩ := h
  have hrefs : (bigObj other cap bytes).2.refs = [] := by simp [bigObj, ObjBody.refs, ObjBody.fields]
  obtain ⟨hV', hnone⟩ := (hV.scratch hsc).addObj hf hw ho (by simp [hrefs])
  have hcl := hV.1.2.1
  have hptr : IsObjPtr r := by
    obtain ⟨hpos, -, ⟨hr0, hr8, hrlt⟩, -⟩ := hf
    exact ⟨hr0, hr8, by have _htl := A.top_le; (try simp only [addrSpace] at hrlt); omega⟩
  have hother : ∀ c, c ≠ r → (V.addObj r (bigObj other cap bytes)).heap c = V.heap c :=
    fun c hc => by simp [AllocView.addObj, LeanHeap.set, hc]
  refine ⟨hV', IsBigNum.ofHeap (cap := cap) hptr (by simp [AllocView.addObj, LeanHeap.set]) he hl,
    hnone, ?_,
    hother⟩
  obtain ⟨S, hSup, -⟩ := hS.addFresh (o := bigObj other cap bytes) hcl hnone hrefs
  have hrefl := rcBalanced_refl hSup fun _ _ _ => ⟨_, rfl, countStep_self _ fun _ _ _ _ => trivial⟩
  have hno : NoRefsTo (V.heap.set r (bigObj other cap bytes)) r := by
    intro c oc hc hm
    simp only [LeanHeap.set] at hc; split at hc
    · cases hc; simp [hrefs] at hm
    · have := hcl c oc hc r hm; simp [LeanHeap.Live, hnone] at this
  have := rcBalanced_addFresh hnone hrefs rfl hrefl (by simp [LeanHeap.set]) hno rfl rfl
  simpa [AllocView.addObj] using this

/-- A shared result: the view stays consistent, the result still holds
`bytes`, the call produces one more reference to it, and no other object
changes. -/
theorem SharedBig.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {bytes : List UInt8} {share : List Nat} {r : Nat} (hV : V.WF A rd)
    (hS : RCSoundMT V.heap ext) (h : SharedBig E bytes share V rd r V' rd') :
    V'.WF A rd' ∧ IsBigNum V'.heap r bytes ∧ r ∈ share ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (single r) ∧ ∀ c, c ≠ r → V'.heap c = V.heap c := by
  obtain ⟨hmem, hb, rd₁, hsc, hinc⟩ := h
  have hV₁ := hV.scratch hsc
  have hV' := hV₁.incEach hinc
  have hH : ∀ c, V'.heap c = (V.heap c).map fun o =>
      (({ o.1 with rc := incIter o.1.rc ([r].count c) } : ObjHdr), o.2) := fun c => by
    rw [hinc.1]
  have hother : ∀ c, c ≠ r → V'.heap c = V.heap c := fun c hc => by
    rw [hH]
    have : [r].count c = 0 := by simp [Ne.symm hc]
    rw [this]; cases V.heap c <;> rfl
  have hb' : IsBigNum V'.heap r bytes := by
    obtain ⟨⟨hp, hdr, cap, ho, ht, hel⟩, hl⟩ := hb
    exact ⟨⟨hp, { hdr with rc := incIter hdr.rc ([r].count r) }, cap, by rw [hH, ho]; rfl, ht, hel⟩,
      hl⟩
  have hR : Reshape V.heap V'.heap [] [] := ⟨List.nodup_nil, List.nodup_nil, by simp, by simp,
    by simp, by simp, fun c _ _ => by rw [hH]; cases V.heap c <;> rfl⟩
  refine ⟨hV', hb', hmem, rcBalanced_of_reshape hS hV.1.2.1 hR (fun c o o' h0 h' => ?_)
    (by simp) (by simp), hother⟩
  rw [hH, h0] at h'
  simp only [Option.map_some, Option.some.injEq] at h'
  subst h'
  have hc : ([r].count c : Int) = (single r c : Nat) := by
    by_cases hcr : c = r
    · subst hcr; simp
    · simp [Ne.symm hcr, single_ne hcr]
  have h2 := (incIter_countStep (Obj.rcRange (hV.1.objAt h0).2.1) ([r].count c)).1
  simp only [edgesFrom_nil]
  rw [← hc]
  simpa using h2

/-- A number result: the view stays consistent, the result is the box
when small and holds `bytes` otherwise, the call produces only the
result's reference (none for a box), and no object changes but an
argument of `share` the result may be. -/
theorem BigResult.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {small : Prop} [Decidable small] {w : Nat} {bytes : List UInt8}
    {share : List Nat} {r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h : BigResult E small w bytes share V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ (small → r = w) ∧ (¬ small → IsBigNum V'.heap r bytes) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if small then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → c ∉ share → V'.heap c = some o := by
  simp only [BigResult] at h
  split at h
  · rename_i hs
    obtain ⟨rfl, rfl, hsc⟩ := h
    obtain ⟨S, hSup, -⟩ := hS
    exact ⟨hV.scratch hsc, fun _ => rfl, fun h => absurd hs h,
      by simpa [hs] using rcBalanced_refl hSup fun _ _ _ => ⟨_, rfl, countStep_self _ fun _ _ _ _ => trivial⟩,
      fun _ _ h _ => h⟩
  · rename_i hs
    rcases h with h | h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := NewBig.facts hV hS h
      refine ⟨h1, fun h => absurd h hs, fun _ => h2, by simpa [hs] using h4, fun c o hc _ => ?_⟩
      have hcr : c ≠ r := fun e => by subst e; rw [h3] at hc; cases hc
      rw [h5 c hcr, hc]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := SharedBig.facts hV hS h
      refine ⟨h1, fun h => absurd h hs, fun _ => h2, by simpa [hs] using h4, fun c o hc hm => ?_⟩
      have hcr : c ≠ r := fun e => by subst e; exact hm h3
      rw [h5 c hcr, hc]

/-- A `Nat` result: the view stays consistent, the result represents
`n`, the call produces only the result's reference (none for a tagged
scalar), and every object of the view is unchanged but an argument of
`share` the result may be. -/
theorem NatResultFrom.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {share : List Nat} {n r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h : NatResultFrom share E n V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r n ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat n then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → c ∉ share → V'.heap c = some o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := BigResult.facts hV hS h
  refine ⟨h1, ?_, h4, h5⟩
  by_cases hs : SmallNat n
  · exact (IsNat.small hs).mpr (h2 hs)
  · exact (IsNat.big hs).mpr (h3 hs)

/-- A fresh `Nat` result: as `NatResultFrom.facts`, and every object of
the view is unchanged. -/
theorem NatResult.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {n r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h : NatResult E n V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r n ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat n then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨h1, h2, h3, h4⟩ := NatResultFrom.facts hV hS h
  exact ⟨h1, h2, h3, fun c o hc => h4 c o hc (by simp)⟩

/-- An `Int` result, as `NatResultFrom.facts`. -/
theorem IntResultFrom.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {share : List Nat} {i : Int} {r : Nat} (hV : V.WF A rd)
    (hS : RCSoundMT V.heap ext) (h : IntResultFrom share E i V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsInt V'.heap r i ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallInt i then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → c ∉ share → V'.heap c = some o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := BigResult.facts hV hS h
  refine ⟨h1, ?_, h4, h5⟩
  by_cases hs : SmallInt i
  · simp only [IsInt, hs, ite_true]; exact h2 hs
  · simp only [IsInt, hs, ite_false]; exact h3 hs

/-- A fresh `Int` result, as `NatResult.facts`. -/
theorem IntResult.facts {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {i : Int} {r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h : IntResult E i V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsInt V'.heap r i ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallInt i then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  obtain ⟨h1, h2, h3, h4⟩ := IntResultFrom.facts hV hS h
  exact ⟨h1, h2, h3, fun c o hc => h4 c o hc (by simp)⟩

/-- `lean_uint64_to_nat` returns the representation of `n`. -/
theorem uint64ToNat_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {n : UInt64} {r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext)
    (h : UInt64ToNat E n V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r n.toNat ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat n.toNat then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  simp only [UInt64ToNat] at h
  split at h
  · rename_i hs
    cases h
    exact NatResult.facts (E := E) hV hS
      (by simp [NatResultFrom, BigResult, hs, ScratchOnly])
  · exact NatResult.facts hV hS h.2

/-- Two tagged scalars representing `Nat`s are the boxes of small
values, so their payloads are the values. -/
theorem IsNat.unbox_of_scalar {H : LeanHeap} {w n : Nat} (h : IsNat H w n) (hw : IsScalar w) :
    SmallNat n ∧ w = 2 * n + 1 ∧ unbox w = n := by
  have hs := h.isScalar_iff.mp hw
  rw [IsNat.small hs] at h
  have hb := box_smallNat hs
  subst h
  exact ⟨hs, hb, by rw [hb]; simp only [unbox]; omega⟩

/-- `lean_nat_add` returns the representation of the sum, on any
`Nat` arguments, small or big: the view stays consistent, the call
produces only the result's reference, and every object is unchanged. -/
theorem natAdd_correct {E : RuntimeEnv A} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF A rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatAdd E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF A rd' ∧ IsNat V'.heap r (n1 + n2) ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat (n1 + n2) then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  simp only [NatAdd] at h
  split at h
  · rename_i hsc
    obtain ⟨s1, -, u1⟩ := h1.unbox_of_scalar hsc.1
    obtain ⟨s2, -, u2⟩ := h2.unbox_of_scalar hsc.2
    have hsum : (UInt64.ofNat (unbox a1 + unbox a2)).toNat = n1 + n2 := by
      simp only [SmallNat, Layout.maxSmallNat] at s1 s2
      rw [u1, u2, UInt64.toNat_ofNat']; omega
    have := uint64ToNat_correct hV hS (n := UInt64.ofNat (unbox a1 + unbox a2)) (by
      simp only [UInt64ToNat, USizeToNat, BigUSizeToNat, BigUInt64ToNat] at h ⊢; exact h)
    rwa [hsum] at this
  · obtain ⟨m1, m2, e1, e2, hr⟩ := h
    rw [h1.unique e1, h2.unique e2]
    exact NatResult.facts hV hS hr

/-- A big comparison returns the relation of the represented values and
changes nothing. -/
theorem NatBigCmp.correct {rel : Nat → Nat → Bool} {a1 a2 n1 n2 : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {b : Bool} (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2)
    (h : NatBigCmp rel a1 a2 V rd (.ok (b, V', rd'))) : b = rel n1 n2 ∧ V' = V ∧ rd' = rd := by
  obtain ⟨m1, m2, e1, e2, hb, rfl, rfl⟩ := h
  rw [h1.unique e1, h2.unique e2]; exact ⟨hb, rfl, rfl⟩

/-- The inline comparisons on two tagged scalars: the words compare as
the values. -/
theorem natCmp_scalar {H : LeanHeap} {a1 a2 n1 n2 : Nat} (h1 : IsNat H a1 n1) (h2 : IsNat H a2 n2)
    (hs : IsScalar a1 ∧ IsScalar a2) :
    (a1 = a2 ↔ n1 = n2) ∧ (a1 < a2 ↔ n1 < n2) ∧ (a1 ≤ a2 ↔ n1 ≤ n2) := by
  obtain ⟨-, e1, -⟩ := h1.unbox_of_scalar hs.1
  obtain ⟨-, e2, -⟩ := h2.unbox_of_scalar hs.2
  subst e1 e2; omega

/-- `lean_nat_dec_eq` decides the equality of the represented values,
small or big, and changes nothing. -/
theorem natDecEq_correct {a1 a2 n1 n2 : Nat} {V V' : AllocView} {rd rd' : ByteReader} {b : Bool}
    (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2) (h : NatDecEq a1 a2 V rd (.ok (b, V', rd'))) :
    b = decide (n1 = n2) ∧ V' = V ∧ rd' = rd := by
  simp only [NatDecEq] at h
  split at h
  · rename_i hs; cases h
    exact ⟨decide_eq_decide.mpr (natCmp_scalar h1 h2 hs).1, rfl, rfl⟩
  · exact NatBigCmp.correct (rel := fun m n => decide (m = n)) h1 h2 h

/-- `lean_nat_dec_lt` decides `<` of the represented values. -/
theorem natDecLt_correct {a1 a2 n1 n2 : Nat} {V V' : AllocView} {rd rd' : ByteReader} {b : Bool}
    (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2) (h : NatDecLt a1 a2 V rd (.ok (b, V', rd'))) :
    b = decide (n1 < n2) ∧ V' = V ∧ rd' = rd := by
  simp only [NatDecLt] at h
  split at h
  · rename_i hs; cases h
    exact ⟨decide_eq_decide.mpr (natCmp_scalar h1 h2 hs).2.1, rfl, rfl⟩
  · exact NatBigCmp.correct (rel := fun m n => decide (m < n)) h1 h2 h

/-- `lean_nat_dec_le` decides `≤` of the represented values. -/
theorem natDecLe_correct {a1 a2 n1 n2 : Nat} {V V' : AllocView} {rd rd' : ByteReader} {b : Bool}
    (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2) (h : NatDecLe a1 a2 V rd (.ok (b, V', rd'))) :
    b = decide (n1 ≤ n2) ∧ V' = V ∧ rd' = rd := by
  simp only [NatDecLe] at h
  split at h
  · rename_i hs; cases h
    exact ⟨decide_eq_decide.mpr (natCmp_scalar h1 h2 hs).2.2, rfl, rfl⟩
  · exact NatBigCmp.correct (rel := fun m n => decide (m ≤ n)) h1 h2 h

/-- The `Nat` comparisons never abort. -/
theorem NatBigCmp.no_abort {rel : Nat → Nat → Bool} {a1 a2 : Nat} {V : AllocView} {rd : ByteReader} :
    ¬ NatBigCmp rel a1 a2 V rd .abort := id

/-- An `Int` comparison of two big numbers never aborts. -/
theorem IntBigCmp.no_abort_big {rel : Int → Int → Bool} {E : RuntimeEnv A} {a1 a2 : Nat}
    {V : AllocView} {rd : ByteReader} (h1 : ¬ IsScalar a1) (h2 : ¬ IsScalar a2) :
    ¬ IntBigCmp rel E a1 a2 V rd .abort := fun h => h.elim h1 h2

/-- `lean_nat_big_div` by zero returns `lean_box(0)` and changes
nothing: no abort, no allocation. -/
theorem NatBigDiv.zero {E : RuntimeEnv A} {a1 a2 : Nat} {V : AllocView} {rd : ByteReader}
    {out : Outcome (Nat × AllocView × ByteReader)} (h2 : IsNat V.heap a2 0)
    (h : NatBigDiv E a1 a2 V rd out) : out = .ok (box 0, V, rd) := by
  obtain ⟨n1, n2, -, e2, h⟩ := h
  rw [← h2.unique e2] at h
  simpa using h

/-- `lean_nat_big_mod` by zero returns its first argument with one more
reference, and changes nothing else: no abort, no allocation. -/
theorem NatBigMod.zero {E : RuntimeEnv A} {a1 a2 : Nat} {V : AllocView} {rd : ByteReader}
    {out : Outcome (Nat × AllocView × ByteReader)} (h2 : IsNat V.heap a2 0)
    (h : NatBigMod E a1 a2 V rd out) : ∃ V' rd', out = .ok (a1, V', rd') ∧ IncEach [a1] V rd V' rd' := by
  obtain ⟨n1, n2, -, e2, h⟩ := h
  rw [← h2.unique e2] at h
  simpa using h

/-! ## Non-vacuity of the domains -/

/-- A heap holding one big number at address 8, holding `bytes` at
capacity `bytes.length` as the runtime builds it, and a reader that
encodes it. -/
theorem bigNum_encodable (bytes : List UInt8) (h : bytes.length < 2 ^ 63) :
    ∃ rd, Encodes .flat (.ofList [(8, bigObj 1 bytes.length bytes)]) rd := by
  refine (encodes_ofList_exists (by simp)).mpr ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨?_, ?_, by simp [Obj.Encodable, bigObj]⟩
    · simp [ObjAddrOK, Obj.extent, bigObj, bigHdr, ObjHdr.elemSize, AddrProfile.flat,
        Layout.sarrayDataOff, Layout.linearMarkMask]; omega
    · simp [Obj.WF, bigObj, bigHdr, ObjHdr.elemSize, objectCsSz, Layout.linearMarkMask,
        Layout.tagScalarArray, Layout.intMin, Layout.intMax, ObjBody.fields]
      exact Nat.mod_one _
  · intro p hp r hr
    simp only [List.mem_singleton] at hp; subst hp
    simp [bigObj, ObjBody.refs, ObjBody.fields] at hr
  · intro p hp q hq hne
    simp only [List.mem_singleton] at hp hq; subst hp hq; exact absurd rfl hne

/-- Every `Nat` within `BigNat`'s bound is in the instance's domain: a
small one boxed in the empty heap, a big one a `ByteArray`. -/
theorem nat_dom (n : Nat) (h : 8 * digitCount n ≤ Layout.bigMaxBytes) : LeanRepr.Dom n := by
  refine ⟨trivial, ?_⟩
  by_cases hs : SmallNat n
  · exact ⟨.empty, fun _ => none, box n, encodes_empty _ _, (IsNat.small hs).mpr rfl⟩
  · simp only [Layout.bigMaxBytes] at h
    obtain ⟨rd, hE⟩ := bigNum_encodable (bigNatBytes n) (by simp; omega)
    exact ⟨_, rd, 8, hE, (IsNat.big hs).mpr
      (IsBigNum.ofHeap (other := 1) (cap := (bigNatBytes n).length) (by decide)
        (by simp [LeanHeap.ofList, List.lookup]) (by decide)
        (by simp [Layout.bigMaxBytes]; omega))⟩

/-- Every `Int` within `BigNat`'s bound is in the instance's domain. -/
theorem int_dom (i : Int) (h : 8 * digitCount i.natAbs ≤ Layout.bigMaxBytes) :
    LeanRepr.Dom i := by
  refine ⟨trivial, ?_⟩
  by_cases hs : SmallInt i
  · exact ⟨.empty, fun _ => none, box (i % 2 ^ 32).toNat, encodes_empty _ _,
      by simp only [IsInt, hs, ite_true]⟩
  · simp only [Layout.bigMaxBytes] at h
    have hl : (bigIntBytes i).length ≤ Layout.bigMaxBytes + 1 := by
      simp only [bigIntBytes, List.length_append, bigNatBytes_length, Layout.bigMaxBytes]
      split <;> simp <;> omega
    obtain ⟨rd, hE⟩ := bigNum_encodable (bigIntBytes i) (by simp only [Layout.bigMaxBytes] at hl; omega)
    refine ⟨_, rd, 8, hE, ?_⟩
    simp only [IsInt, hs, ite_false]
    exact IsBigNum.ofHeap (other := 1) (cap := (bigIntBytes i).length) (by decide)
      (by simp [LeanHeap.ofList, List.lookup]) (by decide) hl

/-- Non-vacuity: from a consistent view holding the `Nat`s `n1` at `a1`
and `n2` at `a2`, `lean_nat_big_add` has a return wherever the
allocator has a fresh block for the sum: its contract is satisfiable,
and the satisfying return represents the sum. -/
theorem natBigAdd_satisfiable {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 r : Nat}
    (hV : V.WF A rd) (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2)
    (hf : V.FreshBlock E (bigObj 1 (bigNatBytes (n1 + n2)).length (bigNatBytes (n1 + n2))).extent r)
    (hbig : ¬ SmallNat (n1 + n2)) (hb : 8 * digitCount (n1 + n2) ≤ Layout.bigMaxBytes) :
    ∃ V' rd', NatBigAdd E a1 a2 V rd (.ok (r, V', rd')) ∧ V'.WF A rd' ∧ IsNat V'.heap r (n1 + n2) := by
  let bytes := bigNatBytes (n1 + n2)
  let o : Obj := bigObj 1 bytes.length bytes
  let bs := Obj.encode o
  let rd' := writeBytes rd r bs
  have hext : o.extent = Layout.sarrayDataOff + bytes.length := by
    simp [o, bigObj, bigHdr, Obj.extent, ObjHdr.elemSize, Layout.linearMarkMask]
  have hwf : o.WF := by
    simp [o, Obj.WF, bigObj, bigHdr, ObjHdr.elemSize, objectCsSz, Layout.linearMarkMask,
      Layout.tagScalarArray, Layout.intMin, Layout.intMax, ObjBody.fields]
    exact Nat.mod_one _
  have hlen : bs.length = o.extent := by
    rw [hext]
    simp [bs, o, bigObj, bigHdr, Obj.encode, hdrBytes_length, ObjHdr.elemSize,
      Layout.linearMarkMask, Layout.sarrayDataOff]
    omega
  have hw : WritesOnly rd rd' r o.extent := by
    have := writeBytes_writesOnly rd r bs; rwa [hlen] at this
  have hok : ObjAddrOK A r o.extent := hf.2.2.1
  have ho : ObjAt A rd' r o := ObjAt.of_encode hok hwf (by simp [o, bigObj, Obj.Encodable])
    (writeBytes_bytesAt rd r bs)
  have hn : NewBig E bytes V rd r (V.addObj r o) rd' :=
    ⟨by simp [bytes]; omega, 1, bytes.length, by decide, hf, rd, fun _ h => absurd rfl h, hw, ho, rfl⟩
  have hres : NatResult E (n1 + n2) V rd (.ok (r, V.addObj r o, rd')) := by
    simp only [NatResultFrom, BigResult, hbig, ite_false]; exact .inl hn
  refine ⟨_, _, ⟨n1, n2, h1, h2, hres⟩, ?_⟩
  obtain ⟨hV', hnone⟩ := hV.addObj (o := o) hf hw ho
    (by simp [o, bigObj, ObjBody.refs, ObjBody.fields])
  have hptr : IsObjPtr r := by
    obtain ⟨hpos, -, ⟨hr0, hr8, hrlt⟩, -⟩ := hf
    exact ⟨hr0, hr8, by have _htl := A.top_le; (try simp only [addrSpace] at hrlt); omega⟩
  exact ⟨hV', (IsNat.big hbig).mpr
    (IsBigNum.ofHeap (other := 1) (cap := bytes.length) hptr
      (by simp [AllocView.addObj, LeanHeap.set, o, bytes]) (by decide) (by simp; omega))⟩

/-- The direct conversions do not abort on a small value: they box it
before allocating. -/
theorem bigUInt64ToNat_small_no_abort {E : RuntimeEnv A} {V : AllocView} {rd : ByteReader} {n : UInt64}
    (hs : SmallNat n.toNat) : ¬ BigUInt64ToNat E n V rd .abort := fun h => h.1 rfl hs

end LeanObjectModel
