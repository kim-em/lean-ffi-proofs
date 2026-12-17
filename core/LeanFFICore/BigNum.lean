/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.FreeFacts
public import LeanFFICore.View

/-!
# Big numbers (milestone 5)

The runtime contracts of the big-number functions an extern reaches
through `lean.h`'s `Nat` and `Int` primitives (PLAN.md, the
big-number row of *Runtime contracts*), for the pinned runtime
(v4.37.0, where a big number is an `mpz` object, `ObjBody.mpz`), and
their facts.

The bodies are opaque: a contract says which value the result
represents, never how GMP computes it. An `mpz` object's value is the
heap's (`ObjBody.mpz`), so a big `Nat` or `Int` argument represents the
value its object records; that its limbs hold that value
(`MpzLimbsAt`) is the trusted premise of the representation, checked by
the fixtures. The limbs of a fresh result live in a block GMP allocates
with `malloc`, which is runtime-private memory, outside the
caller-visible reader; so a result's visible effect is its 24-byte
`mpz_object` (`alloc_mpz`, object.cpp:1383-1395, through
`lean_alloc_small_object`, so allocator-backed with `m_cs_sz = 24`).

Every big-number function may abort: out of memory in
`lean_alloc_small_object`, or in GMP's allocator, which aborts the
process. The comparisons allocate nothing (two `mpz_cmp`s, or a scalar
answer when one side is a tagged scalar) and never abort.

In v4.38.0-rc1 a big `Nat` is a scalar array holding its digits, and
the primitives are Lean code; these contracts are for v4.37.0 and are
restated when the toolchain moves (PLAN.md).

The theorems: the domains are non-vacuous (`nat_dom`, `int_dom`), the
representations are functions of the heap (`IsNat.unique`,
`IsInt.unique`), and each contract's return keeps the view consistent,
produces only its result's reference, changes no other object, and
returns the representation of the mathematical value
(`NatResult.facts`, `natAdd_correct`, `natDecEq_correct`,
`natDecLt_correct`, `natDecLe_correct`, `uint64ToNat_correct`).
-/

@[expose] public section

namespace LeanFFI

/-! ## Representation facts -/

theorem IsMpz.objPtr {H : LeanHeap} {w : Nat} {v : Int} (h : IsMpz H w v) : IsObjPtr w := h.1

theorem IsMpz.unique {H : LeanHeap} {w : Nat} {v v' : Int} (h : IsMpz H w v) (h' : IsMpz H w v') :
    v = v' := by
  obtain ⟨-, _, _, _, _, ho, -⟩ := h
  obtain ⟨-, _, _, _, _, ho', -⟩ := h'
  rw [ho] at ho'; cases ho'; rfl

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
    exact Int.ofNat.inj (hm.unique hn)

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
    exact hi.unique hj

/-! ## Non-vacuity of the domains -/

/-- A heap holding one big number `v` at address 8, the 24-byte struct
the runtime allocates, and a reader that encodes it. -/
theorem mpz_encodable (v : Int) (h : limbCount v.natAbs < 2 ^ 31) :
    ∃ rd, Encodes (.ofList [(8, (⟨1, Layout.mpzObjSize, 0, Layout.tagMPZ⟩,
      .mpz Layout.mpzObjSize (limbCount v.natAbs) 0 v))]) rd := by
  refine (encodes_ofList_exists (by simp)).mpr ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨by simp [ObjAddrOK, Obj.extent, Layout.mpzObjSize, addrSpace], ?_, by simp [Obj.Encodable]⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by simp [ObjBody.fields], rfl, rfl,
      by decide, Nat.le_refl _, h, rfl, .inl rfl⟩
  · intro p hp r hr
    simp only [List.mem_singleton] at hp; subst hp
    simp [ObjBody.refs, ObjBody.fields] at hr
  · intro p hp q hq hne
    simp only [List.mem_singleton] at hp hq; subst hp hq; exact absurd rfl hne

/-- Every `Nat` whose limb count fits GMP's `int` is in the instance's
domain: a small one boxed in the empty heap, a big one an `mpz`
object. -/
theorem nat_dom (n : Nat) (h : limbCount n < 2 ^ 31) : LeanRepr.Dom n := by
  refine ⟨trivial, ?_⟩
  by_cases hs : SmallNat n
  · exact ⟨.empty, fun _ => none, box n, encodes_empty _, (IsNat.small hs).mpr rfl⟩
  · obtain ⟨rd, hE⟩ := mpz_encodable (n : Int) (by simpa using h)
    exact ⟨_, rd, 8, hE, (IsNat.big hs).mpr ⟨by decide, ⟨1, Layout.mpzObjSize, 0, Layout.tagMPZ⟩,
      Layout.mpzObjSize, limbCount n, 0, by simp [LeanHeap.ofList, List.lookup], rfl⟩⟩

/-- Every `Int` whose limb count fits GMP's `int` is in the instance's
domain. -/
theorem int_dom (i : Int) (h : limbCount i.natAbs < 2 ^ 31) : LeanRepr.Dom i := by
  refine ⟨trivial, ?_⟩
  by_cases hs : SmallInt i
  · exact ⟨.empty, fun _ => none, box (i % 2 ^ 32).toNat, encodes_empty _,
      by simp only [IsInt, hs, ite_true]⟩
  · obtain ⟨rd, hE⟩ := mpz_encodable i h
    refine ⟨_, rd, 8, hE, ?_⟩
    simp only [IsInt, hs, ite_false]
    exact ⟨by decide, ⟨1, Layout.mpzObjSize, 0, Layout.tagMPZ⟩, Layout.mpzObjSize,
      limbCount i.natAbs, 0, by simp [LeanHeap.ofList, List.lookup], rfl⟩

/-! ## Results -/

/-- A range apart from a view and from a new object's extent is apart
from the view with the object added. -/
theorem AllocView.Apart.addObj {V : AllocView} {p n r : Nat} {o : Obj} (h : V.Apart p n)
    (hr : p + n ≤ r ∨ r + o.extent ≤ p) : (V.addObj r o).Apart p n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a o' ha => ?_, h2, fun b hb => ?_⟩
  · simp only [AllocView.addObj, LeanHeap.set] at ha
    split at ha
    · subst a; cases ha; exact hr
    · exact h1 a o' ha
  · simp only [AllocView.addObj, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hr
    · exact h3 b hb

/-- The `n` bytes from `p` overlap no big number's limb block in `V`
(`_mp_alloc` limbs at `_mp_d`). -/
def LimbsApart (V : AllocView) (p n : Nat) : Prop :=
  ∀ a h size alloc d v, V.heap a = some (h, .mpz size alloc d v) → p + n ≤ d ∨ d + 8 * alloc ≤ p

/-- The header `alloc_mpz` leaves: `m_rc = 1`, `m_cs_sz` the 24 bytes
`lean_alloc_small_object` recorded (restored after the placement
`new`), `m_other = 0`, tag `LeanMPZ`. -/
def mpzHdr : ObjHdr := ⟨1, Layout.mpzObjSize, 0, Layout.tagMPZ⟩

/-- `alloc_mpz(m)` (object.cpp:1383-1395) returning `r`, a big number
holding `v`: a fresh 24-byte block of the allocator (`AllocView.FreshBlock`,
as `lean_alloc_small_object` hands out), filled with the `mpz_object`
and published as an allocator-backed object at count 1. Only its bytes
change in the caller-visible reader. `_mp_alloc` and `_mp_d` are GMP's
choice: `_mp_d` is a nonzero, 8-aligned pointer to a block of
`_mp_alloc` limbs (at least one) of runtime-private storage
(`E.Private`), outside the caller-visible reader and apart from every
object and block of the result view, the new big number's included,
and from the limbs of every big number of the view (`LimbsApart`):
`alloc_mpz` copies the value into limbs GMP allocates afresh. -/
def NewMpz (E : RuntimeEnv) (v : Int) (V : AllocView) (rd : ByteReader) (r : Nat)
    (V' : AllocView) (rd' : ByteReader) : Prop :=
  ∃ alloc d, V.FreshBlock E Layout.mpzObjSize r ∧ WritesOnly rd rd' r Layout.mpzObjSize ∧
    0 < alloc ∧ d ≠ 0 ∧ d % 8 = 0 ∧ E.Private d (8 * alloc) ∧
    ObjAt rd' r (mpzHdr, .mpz Layout.mpzObjSize alloc d v) ∧
    V' = V.addObj r (mpzHdr, .mpz Layout.mpzObjSize alloc d v) ∧ V'.Apart d (8 * alloc) ∧
    LimbsApart V d (8 * alloc)

/-- A `Nat` result `n`, as `mpz_to_nat` (object.cpp:1412-1417) and the
`*_to_nat` helpers return it: `lean_box(n)` when small, changing
nothing visible, else a fresh big number; or an abort (out of memory,
in the runtime's allocator or in GMP's). -/
def NatResult (E : RuntimeEnv) (n : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => True
  | .ok (r, V', rd') => if SmallNat n then r = box n ∧ V' = V ∧ rd' = rd else NewMpz E n V rd r V' rd'

/-- An `Int` result `i`, as `mpz_to_int` (object.cpp:1755-1760) returns
it: `lean_box((unsigned)i)` when small, else a fresh big number. -/
def IntResult (E : RuntimeEnv) (i : Int) (V : AllocView) (rd : ByteReader) :
    Outcome (Nat × AllocView × ByteReader) → Prop
  | .abort => True
  | .ok (r, V', rd') =>
    if SmallInt i then r = box (i % 2 ^ 32).toNat ∧ V' = V ∧ rd' = rd else NewMpz E i V rd r V' rd'

/-! ## Construction from machine integers -/

/-- A conversion's result that is boxed, with no allocation, when small
(`lean_big_usize_to_nat`, `lean_big_uint64_to_nat` and
`lean_big_int64_to_int` test the bound before reaching GMP): an abort
only when the result is big. -/
def NoAbortSmall (small : Prop) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  out = .abort → ¬ small

/-- `lean_big_uint64_to_nat(n)` (object.cpp:1433-1439). -/
def BigUInt64ToNat (E : RuntimeEnv) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  NoAbortSmall (SmallNat n.toNat) out ∧ NatResult E n.toNat V rd out

/-- `lean_big_usize_to_nat(n)` (object.cpp:1425-1431). -/
def BigUSizeToNat (E : RuntimeEnv) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  NoAbortSmall (SmallNat n.toNat) out ∧ NatResult E n.toNat V rd out

/-- `lean_uint64_to_nat(n)` (lean.h:1717-1722, inline): `lean_box(n)`
for a small `n`, with no call, else `lean_big_uint64_to_nat`. -/
def UInt64ToNat (E : RuntimeEnv) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if SmallNat n.toNat then out = .ok (box n.toNat, V, rd) else BigUInt64ToNat E n V rd out

/-- `lean_usize_to_nat(n)` (lean.h:1708-1713, inline). -/
def USizeToNat (E : RuntimeEnv) (n : UInt64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if SmallNat n.toNat then out = .ok (box n.toNat, V, rd) else BigUSizeToNat E n V rd out

/-- `lean_big_int64_to_int(n)` (object.cpp:1781-1787). -/
def BigInt64ToInt (E : RuntimeEnv) (n : Int64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  NoAbortSmall (SmallInt n.toInt) out ∧ IntResult E n.toInt V rd out

/-- `lean_int64_to_int(n)` (lean.h:1954-1959, inline). -/
def Int64ToInt (E : RuntimeEnv) (n : Int64) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if SmallInt n.toInt then out = .ok (box (n.toInt % 2 ^ 32).toNat, V, rd)
  else BigInt64ToInt E n V rd out

/-! ## Arithmetic

The `lean_nat_big_*` functions take borrowed arguments (`lean_nat_add`
passes its `b_lean_obj_arg`s on) and are called only when one is not a
tagged scalar (their `lean_assert`, compiled out). Their domain
(`NatBigPre`): both arguments represent `Nat`s, and one is big. -/

/-- The domain of a binary `lean_nat_big_*` call. -/
def NatBigPre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2) ∧ ¬ (IsScalar a1 ∧ IsScalar a2)

/-- A binary `lean_nat_big_*` call returning the `Nat` result of `f`. -/
def NatBigBinop (f : Nat → Nat → Nat) (E : RuntimeEnv) (a1 a2 : Nat) (V : AllocView)
    (rd : ByteReader) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ n1 n2, IsNat V.heap a1 n1 ∧ IsNat V.heap a2 n2 ∧ NatResult E (f n1 n2) V rd out

/-- `lean_nat_big_add(a1, a2)` (object.cpp:1445-1453). -/
abbrev NatBigAdd := NatBigBinop (· + ·)
/-- `lean_nat_big_sub(a1, a2)` (object.cpp:1455-1469): truncated
subtraction, `lean_box(0)` when `a1 < a2`. That path allocates nothing
(a scalar `a1` below a big `a2`, or a comparison of two big numbers),
so it does not abort. -/
def NatBigSub (E : RuntimeEnv) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  NatBigBinop (· - ·) E a1 a2 V rd out ∧
    (out = .abort → ∀ n1 n2, IsNat V.heap a1 n1 → IsNat V.heap a2 n2 → n2 ≤ n1)
/-- `lean_nat_big_mul(a1, a2)` (object.cpp:1471-1479). -/
abbrev NatBigMul := NatBigBinop (· * ·)

/-- `lean_nat_add(a1, a2)` (lean.h:1731-1736, inline): for two tagged
scalars, `lean_usize_to_nat` of the sum of their payloads (in a 64-bit
`size_t`), else `lean_nat_big_add`. -/
def NatAdd (E : RuntimeEnv) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then USizeToNat E (UInt64.ofNat (unbox a1 + unbox a2)) V rd out
  else NatBigAdd E a1 a2 V rd out

/-- The domain of a binary `lean_int_big_*` call: both arguments
represent `Int`s, and one is big. -/
def IntBigPre (a1 a2 : Nat) (V : AllocView) : Prop :=
  (∃ i1 i2, IsInt V.heap a1 i1 ∧ IsInt V.heap a2 i2) ∧ ¬ (IsScalar a1 ∧ IsScalar a2)

/-- A binary `lean_int_big_*` call returning the `Int` result of `f`. -/
def IntBigBinop (f : Int → Int → Int) (E : RuntimeEnv) (a1 a2 : Nat) (V : AllocView)
    (rd : ByteReader) (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∃ i1 i2, IsInt V.heap a1 i1 ∧ IsInt V.heap a2 i2 ∧ IntResult E (f i1 i2) V rd out

/-- `lean_int_big_add(a1, a2)` (object.cpp:1793-1800). -/
abbrev IntBigAdd := IntBigBinop (· + ·)
/-- `lean_int_big_sub(a1, a2)`. -/
abbrev IntBigSub := IntBigBinop (· - ·)
/-- `lean_int_big_mul(a1, a2)`. -/
abbrev IntBigMul := IntBigBinop (· * ·)

/-! ## Comparisons -/

/-- A `lean_nat_big_{eq,lt,le}` call (object.cpp:1535-1569): the
relation `rel` of the represented values; no allocation, no visible
write, no abort. -/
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

/-- `lean_nat_dec_eq` / `lean_nat_eq` (lean.h:1807-1819, inline): two
tagged scalars compare as words, else `lean_nat_big_eq`. -/
def NatDecEq (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (decide (a1 = a2), V, rd) else NatBigEq a1 a2 V rd out

/-- `lean_nat_dec_lt` / `lean_nat_lt` (lean.h:1839-1851, inline). -/
def NatDecLt (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (decide (a1 < a2), V, rd) else NatBigLt a1 a2 V rd out

/-- `lean_nat_dec_le` / `lean_nat_le` (lean.h:1825-1837, inline). -/
def NatDecLe (a1 a2 : Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Bool × AllocView × ByteReader)) : Prop :=
  if IsScalar a1 ∧ IsScalar a2 then out = .ok (decide (a1 ≤ a2), V, rd) else NatBigLe a1 a2 V rd out

/-- A `lean_int_big_{eq,lt,le}` call. -/
def IntBigCmp (rel : Int → Int → Bool) (a1 a2 : Nat) (V : AllocView) (rd : ByteReader) :
    Outcome (Bool × AllocView × ByteReader) → Prop
  | .abort => False
  | .ok (b, V', rd') => ∃ i1 i2, IsInt V.heap a1 i1 ∧ IsInt V.heap a2 i2 ∧ b = rel i1 i2 ∧
      V' = V ∧ rd' = rd

/-! ## Facts -/

/-- A fresh big number: the view stays consistent, the result holds `v`
at count 1, the call produces exactly its reference, and no other
object changes. -/
theorem NewMpz.facts {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {v : Int} {r : Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (h : NewMpz E v V rd r V' rd') :
    V'.WF rd' ∧ IsMpz V'.heap r v ∧ V.heap r = none ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (single r) ∧ ∀ c, c ≠ r → V'.heap c = V.heap c := by
  obtain ⟨alloc, d, hf, hw, -, -, -, -, ho, rfl, -, -⟩ := h
  have hrefs : (ObjBody.mpz Layout.mpzObjSize alloc d v).refs = [] := by
    simp [ObjBody.refs, ObjBody.fields]
  obtain ⟨hV', hnone⟩ := hV.addObj (o := (mpzHdr, .mpz Layout.mpzObjSize alloc d v)) hf hw ho
    (by simp [hrefs])
  have hcl := hV.1.2.1
  obtain ⟨-, -, ⟨hr0, hr8, hrlt⟩, -⟩ := hf
  have hptr : IsObjPtr r := ⟨hr0, hr8, by simp only [addrSpace, Layout.mpzObjSize] at hrlt; omega⟩
  have hmpz : IsMpz (V.addObj r (mpzHdr, .mpz Layout.mpzObjSize alloc d v)).heap r v :=
    ⟨hptr, mpzHdr, Layout.mpzObjSize, alloc, d, by simp [AllocView.addObj, LeanHeap.set], rfl⟩
  have hother : ∀ c, c ≠ r → (V.addObj r (mpzHdr, .mpz Layout.mpzObjSize alloc d v)).heap c = V.heap c :=
    fun c hc => by simp [AllocView.addObj, LeanHeap.set, hc]
  refine ⟨hV', hmpz, hnone, ?_, hother⟩
  obtain ⟨S, hSup, -⟩ := hS.addFresh (o := (mpzHdr, .mpz Layout.mpzObjSize alloc d v)) hcl hnone hrefs
  have hrefl := rcBalanced_refl hSup fun _ _ _ => ⟨_, rfl, countStep_self _ fun _ _ _ _ => trivial⟩
  have hno : NoRefsTo (V.heap.set r (mpzHdr, .mpz Layout.mpzObjSize alloc d v)) r := by
    intro c oc hc hm
    simp only [LeanHeap.set] at hc; split at hc
    · cases hc; simp [hrefs] at hm
    · have := hcl c oc hc r hm; simp [LeanHeap.Live, hnone] at this
  have := rcBalanced_addFresh hnone hrefs rfl hrefl (by simp [LeanHeap.set]) hno rfl rfl
  simpa [AllocView.addObj] using this

/-- A `Nat` result: the view stays consistent, the result represents
`n`, the call produces only the result's reference (none for a tagged
scalar), and every object of the view is unchanged. -/
theorem NatResult.facts {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {n r : Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (h : NatResult E n V rd (.ok (r, V', rd'))) :
    V'.WF rd' ∧ IsNat V'.heap r n ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat n then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  simp only [NatResult] at h
  split at h
  · rename_i hs
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨S, hSup, -⟩ := hS
    exact ⟨hV, (IsNat.small hs).mpr rfl,
      by simpa [hs] using rcBalanced_refl hSup fun _ _ _ => ⟨_, rfl, countStep_self _ fun _ _ _ _ => trivial⟩,
      fun _ _ h => h⟩
  · rename_i hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := NewMpz.facts hV hS h
    refine ⟨h1, (IsNat.big hs).mpr h2, by simpa [hs] using h4, fun c o hc => ?_⟩
    have hcr : c ≠ r := fun e => by subst e; rw [h3] at hc; cases hc
    rw [h5 c hcr, hc]

/-- An `Int` result, as `NatResult.facts`. -/
theorem IntResult.facts {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {i : Int} {r : Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (h : IntResult E i V rd (.ok (r, V', rd'))) :
    V'.WF rd' ∧ IsInt V'.heap r i ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallInt i then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  simp only [IntResult] at h
  split at h
  · rename_i hs
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨S, hSup, -⟩ := hS
    exact ⟨hV, by simp only [IsInt, hs, ite_true],
      by simpa [hs] using rcBalanced_refl hSup fun _ _ _ => ⟨_, rfl, countStep_self _ fun _ _ _ _ => trivial⟩,
      fun _ _ h => h⟩
  · rename_i hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := NewMpz.facts hV hS h
    refine ⟨h1, by simp only [IsInt, hs, ite_false]; exact h2, by simpa [hs] using h4, fun c o hc => ?_⟩
    have hcr : c ≠ r := fun e => by subst e; rw [h3] at hc; cases hc
    rw [h5 c hcr, hc]

/-- `lean_uint64_to_nat` returns the representation of `n`. -/
theorem uint64ToNat_correct {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader}
    {ext : Nat → Nat} {n : UInt64} {r : Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext)
    (h : UInt64ToNat E n V rd (.ok (r, V', rd'))) :
    V'.WF rd' ∧ IsNat V'.heap r n.toNat ∧
      RCBalanced V.heap V'.heap (fun _ => 0) (fun c => if SmallNat n.toNat then 0 else single r c) ∧
      ∀ c o, V.heap c = some o → V'.heap c = some o := by
  simp only [UInt64ToNat] at h
  split at h
  · rename_i hs
    exact NatResult.facts (E := E) hV hS
      (by simp only [NatResult, hs, ite_true]; cases h; exact ⟨rfl, rfl, rfl⟩)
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
theorem natAdd_correct {E : RuntimeEnv} {V V' : AllocView} {rd rd' : ByteReader} {ext : Nat → Nat}
    {a1 a2 n1 n2 r : Nat} (hV : V.WF rd) (hS : RCSoundMT V.heap ext) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h : NatAdd E a1 a2 V rd (.ok (r, V', rd'))) :
    V'.WF rd' ∧ IsNat V'.heap r (n1 + n2) ∧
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

/-- The comparisons never abort. -/
theorem NatBigCmp.no_abort {rel : Nat → Nat → Bool} {a1 a2 : Nat} {V : AllocView} {rd : ByteReader} :
    ¬ NatBigCmp rel a1 a2 V rd .abort := id

/-- Non-vacuity: from a consistent view holding the big `n1` at `a1`,
`lean_nat_big_add` has a return, wherever 24 fresh bytes are and GMP
has a private block `d` for the limbs: its contract is satisfiable, and
the satisfying return represents the sum. -/
theorem natBigAdd_satisfiable {E : RuntimeEnv} {V : AllocView} {rd : ByteReader} {a1 a2 n1 n2 r d : Nat}
    (hV : V.WF rd) (h1 : IsNat V.heap a1 n1) (h2 : IsNat V.heap a2 n2)
    (hf : V.FreshBlock E Layout.mpzObjSize r) (hbig : ¬ SmallNat (n1 + n2))
    (hlimbs : limbCount (n1 + n2) < 2 ^ 31) (hd : IsObjPtr d)
    (hp : E.Private d (8 * limbCount (n1 + n2))) (hap : V.Apart d (8 * limbCount (n1 + n2)))
    (hdr : r + Layout.mpzObjSize ≤ d ∨ d + 8 * limbCount (n1 + n2) ≤ r)
    (hla : LimbsApart V d (8 * limbCount (n1 + n2))) :
    ∃ V' rd', NatBigAdd E a1 a2 V rd (.ok (r, V', rd')) ∧ V'.WF rd' ∧ IsNat V'.heap r (n1 + n2) := by
  let o : Obj := (mpzHdr, .mpz Layout.mpzObjSize (limbCount (n1 + n2)) d (n1 + n2 : Nat))
  let bs := Obj.encode o
  let rd' := writeBytes rd r bs
  have hext : o.extent = Layout.mpzObjSize := rfl
  have hwf : o.WF :=
    ⟨by decide, by decide, by decide, by decide, by decide, by simp [ObjBody.fields], rfl, rfl,
      hd.2.2, Nat.le_refl _, by simpa only [Int.natAbs_natCast] using hlimbs, rfl, .inl rfl⟩
  have hlen : bs.length = Layout.mpzObjSize := by
    simp [bs, o, Obj.encode, hdrBytes_length, i32Bytes, Layout.mpzObjSize]
  have hw : WritesOnly rd rd' r Layout.mpzObjSize := by
    have := writeBytes_writesOnly rd r bs; rwa [hlen] at this
  have hok : ObjAddrOK r o.extent := by rw [hext]; exact hf.2.2.1
  have ho : ObjAt rd' r o := ObjAt.of_encode hok hwf (by simp [o, Obj.Encodable])
    (writeBytes_bytesAt rd r bs)
  have hpos : 0 < limbCount (n1 + n2) := by
    simp only [limbCount]; split <;> simp_all [SmallNat]
  have hn : NewMpz E (n1 + n2 : Nat) V rd r (V.addObj r o) rd' :=
    ⟨_, _, hf, hw, hpos, hd.1, hd.2.1, hp, ho, rfl, hap.addObj (by rw [hext]; exact hdr.symm), hla⟩
  have hres : NatResult E (n1 + n2) V rd (.ok (r, V.addObj r o, rd')) := by
    simp only [NatResult, hbig, ite_false]; exact hn
  refine ⟨_, _, ⟨n1, n2, h1, h2, hres⟩, ?_⟩
  obtain ⟨hV', hnone⟩ := hV.addObj (o := o) (by rwa [hext]) (by rwa [hext]) ho
    (by simp [o, ObjBody.refs, ObjBody.fields])
  obtain ⟨-, -, ⟨hr0, hr8, hrlt⟩, -⟩ := hf
  have hptr : IsObjPtr r := ⟨hr0, hr8, by simp only [addrSpace, Layout.mpzObjSize] at hrlt; omega⟩
  exact ⟨hV', (IsNat.big hbig).mpr ⟨hptr, mpzHdr, Layout.mpzObjSize, limbCount (n1 + n2), d,
    by simp [AllocView.addObj, LeanHeap.set, o], rfl⟩⟩

/-- The direct conversions do not abort on a small value: they box it
before reaching GMP. -/
theorem bigUInt64ToNat_small_no_abort {E : RuntimeEnv} {V : AllocView} {rd : ByteReader} {n : UInt64}
    (hs : SmallNat n.toNat) : ¬ BigUInt64ToNat E n V rd .abort := fun h => h.1 rfl hs

end LeanFFI
