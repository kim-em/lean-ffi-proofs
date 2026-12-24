/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

/-!
# Ownership and ABI values

The vocabulary every statement here shares: how an argument or result is
owned (`Own`), and the values that cross the C ABI (`AbiVal`) on the
target platform, little-endian LP64 (the target-platform row in
`docs/TRUST.md`), where `size_t` and pointers are 64 bits; the calling
convention `AbiVal` describes is x86-64 SysV's (its own row).
-/

@[expose] public section

namespace LeanObjectModel

/-! Addresses and machine words are natural numbers (below `2 ^ 64`;
statements that need the bound say so). A word stored in an object field
or passed as a `lean_object *` is either the address of an object or a
tagged scalar (`lean_box`, an odd word). They are plain `Nat`, not
abbreviations, so that `omega` sees them. -/

/-- The size of the word address space on the target (see the
target-platform row in `docs/TRUST.md`). -/
def addrSpace : Nat := 2 ^ 64

/-- How a parameter or result of an extern is owned (Lean's calling
convention). The list of them is a parameter of every statement; nothing
here reads Lean's IR.
- `scalar`: an unboxed scalar, with no reference count;
- `borrowed`: an object the caller keeps (`@&`, `b_lean_obj_arg`);
- `owned`: an object whose reference passes with the value
  (`lean_obj_arg`, `lean_obj_res`);
- `erased`: an irrelevant argument, passed as `lean_box(0)` or omitted. -/
inductive Own where
  | scalar
  | borrowed
  | owned
  | erased
  deriving DecidableEq, Repr, Inhabited

/-- A value that crosses the C ABI. Integers carry their C width;
floating-point values carry their bits, since any NaN encoding may be
passed; `obj` is a `lean_object *` (an address, or a tagged scalar). On
the 64-bit target (see the target-platform row in `docs/TRUST.md`),
`size_t` is `u64`. -/
inductive AbiVal where
  | u8 (v : UInt8)
  | u16 (v : UInt16)
  | u32 (v : UInt32)
  | u64 (v : UInt64)
  | f32 (bits : UInt32)
  | f64 (bits : UInt64)
  | obj (w : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `lean_box(n)`: `(n << 1) | 1` in the target's 64-bit `size_t`
(lean.h:376 and the target-platform row in `docs/TRUST.md`), so the
top bit of `n` is lost. It is injective, with `unbox` its inverse,
only below `2 ^ 63`. -/
def box (n : Nat) : Nat := (2 * n + 1) % 2 ^ 64

/-- A word is a tagged scalar (`lean_is_scalar`): its low bit is set. -/
def IsScalar (w : Nat) : Prop := w % 2 = 1

instance (w : Nat) : Decidable (IsScalar w) := inferInstanceAs (Decidable (_ = _))

theorem box_isScalar (n : Nat) : IsScalar (box n) := by
  show (2 * n + 1) % 2 ^ 64 % 2 = 1; omega

theorem box_lt (n : Nat) : box n < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem box_of_lt {n : Nat} (h : n < 2 ^ 63) : box n = 2 * n + 1 := by
  show (2 * n + 1) % 2 ^ 64 = 2 * n + 1; omega

/-- A word that can point to an object: nonzero, 8-aligned
(`LEAN_OBJECT_SIZE_DELTA`; in particular not a tagged scalar) and in the
word address space of the target (see the target-platform row in
`docs/TRUST.md`). -/
def IsObjPtr (w : Nat) : Prop := w ≠ 0 ∧ w % 8 = 0 ∧ w < 2 ^ 64

instance (w : Nat) : Decidable (IsObjPtr w) := inferInstanceAs (Decidable (_ ∧ _))

theorem IsObjPtr.not_isScalar {w : Nat} (h : IsObjPtr w) : ¬ IsScalar w := by
  unfold IsScalar; have := h.2.1; omega

/-- `lean_unbox`: `w >> 1`. -/
def unbox (w : Nat) : Nat := w / 2

theorem unbox_box {n : Nat} (h : n < 2 ^ 63) : unbox (box n) = n := by
  rw [box_of_lt h]; show (2 * n + 1) / 2 = n; omega

theorem box_injective {m n : Nat} (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) (h : box m = box n) :
    m = n := by
  rw [box_of_lt hm, box_of_lt hn] at h; omega

/-- The `n` little-endian bytes of `v` (taken modulo `2 ^ (8 * n)`). -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v % 256) :: leBytes n (v / 256)

@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- The little-endian value of a list of bytes. -/
def ofLeBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * ofLeBytes bs

theorem ofLeBytes_leBytes (n v : Nat) : ofLeBytes (leBytes n v) = v % 2 ^ (8 * n) := by
  induction n generalizing v with
  | zero => simp [leBytes, ofLeBytes, Nat.mod_one]
  | succ n ih =>
    simp only [leBytes, ofLeBytes, ih]
    have h8 : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      simp [UInt8.toNat_ofNat']
    have h : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [h8, h, Nat.mod_mul]

theorem leBytes_ofLeBytes (bs : List UInt8) : leBytes bs.length (ofLeBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, leBytes, ofLeBytes]
    have h1 : (b.toNat + 256 * ofLeBytes bs) % 256 = b.toNat := by have := b.toNat_lt; omega
    have h2 : (b.toNat + 256 * ofLeBytes bs) / 256 = ofLeBytes bs := by have := b.toNat_lt; omega
    rw [h1, h2, ih, UInt8.ofNat_toNat]

theorem ofLeBytes_lt (bs : List UInt8) : ofLeBytes bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [ofLeBytes]
  | cons b bs ih =>
    simp only [ofLeBytes, List.length_cons]
    have : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have := b.toNat_lt
    omega

/-- `leBytes n v = bs` exactly when `bs` has `n` bytes whose value is `v`
modulo `2 ^ (8 * n)`. -/
theorem leBytes_eq_iff {n v : Nat} {bs : List UInt8} :
    leBytes n v = bs ↔ bs.length = n ∧ ofLeBytes bs = v % 2 ^ (8 * n) := by
  constructor
  · rintro rfl; exact ⟨leBytes_length n v, ofLeBytes_leBytes n v⟩
  · rintro ⟨rfl, h⟩
    have key : ∀ m v, leBytes m v = leBytes m (v % 2 ^ (8 * m)) := by
      intro m; induction m with
      | zero => intro v; rfl
      | succ m ih =>
        intro v
        simp only [leBytes]
        have h8 : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
          rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
        rw [h8, ih (v / 256), ih (v % (256 * 2 ^ (8 * m)) / 256), Nat.mod_mul_right_div_self,
          Nat.mod_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 _)]
    rw [key, ← h, leBytes_ofLeBytes]

end LeanObjectModel
