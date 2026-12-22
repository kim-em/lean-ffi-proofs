/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps
public import LeanObjectModel.Repr.Objects

/-!
# In-place string updates of `String` values (milestone 5)

`UpdateAct.string` keeps a string valid (`Utf8Length`: valid UTF-8,
`m_length` its characters' count) when it was valid. The runtime's
in-place updates check neither operand: `lean_string_append(s1, s2)`
(object.cpp, the extern of `String.append`), on an exclusive `s1` with
room (`m_size + m_size(s2) - 1 ≤ m_capacity`, `string_ensure_capacity`),
copies `s2`'s bytes after `s1`'s and sets `m_length := len1 + len2`;
`lean_string_push(s, c)` (lean.h, the extern of `String.push`), on an
exclusive `s` with `m_size + 4 ≤ m_capacity`, encodes `c` and increments
`m_length`. An operand built unchecked against `String`'s invariant
(`lean_mk_string_unchecked` with a wrong length, or
`lean_mk_string_from_bytes_unchecked` of bytes that are not UTF-8,
called from C) could make a valid left operand invalid, which
`UpdateAct` excludes.

That case does not arise for runtime values that represent their Lean
types (the premise every `LeanRepr` statement makes, `IsString` for a
`String`): `String.append` and `String.push` take `String` values, a
`String` is its bytes with a proof that they are valid UTF-8, and the
object of a `String` value (`IsString`) holds its bytes and its length.
So its `(bytes, m_length)` are `Utf8Length` (`IsString.utf8Length`),
and an object whose are not is no `String`'s
(`IsString.not_of_not_utf8Length`). Typing alone does not establish the
premise: an `@[extern]` declared to return `String` is trusted to return
an object that represents one, as every extern is trusted for its
declared type, and C code that builds a string unchecked and passes it
on breaks that trust. On objects of `String` values the runtime's exact
in-place effect is an `UpdateAct` (`UpdateAct.stringAppend_of_isString`,
`IsString.stringPush`). Separately, as representation lemmas (heap
rewrites, not runtime steps), the rewritten object is that of
`s₁ ++ s₂`, `s.push c` (`IsString.stringAppend`, `IsString.stringPush`);
the runtime takes the in-place path only on an exclusive left operand
(`Obj.UpdateGuard`, which `UpdateStep` asks) with room, asserting it
distinct from the right one (`lean_assert(s1 != s2)`: a pointer test;
the right operand is borrowed, so an alias need not be counted), and
otherwise grows it (exclusive without room, `string_ensure_capacity`)
or, for a shared left operand, copies it into a fresh string (returning
normally: a shared operand marked by `String.markLinear` panics instead
when `LEAN_ABORT_ON_NONLINEAR` is set, `lean_copy_string_nonlinear`'s
`check_string_linearity`; growing an exclusive one does not). From a valid left
operand whose result fits, the append's effect is an `UpdateAct`
exactly when the right operand is valid (`UpdateAct.stringAppend_iff`):
the excluded case is that of a right operand that is no `String`'s. The
other is a push (the C helper called directly, not `String.push`, whose
`Char` is a Unicode scalar value) whose emitted bytes are not UTF-8, as
a surrogate's are; an out-of-range code point's are wrapped by the
helper's casts and masks, and may be valid, an `UpdateAct.string` then.
`UpdateAct.stringPush` covers `Char`s only.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## `Utf8Length` and `String` values -/

/-- A string's length in characters is at most its bytes. -/
theorem String.length_le_size_toByteArray (s : String) : s.length ≤ s.toByteArray.size := by
  rw [← String.ofList_toList (s := s)]
  generalize s.toList = l
  simp only [String.length_ofList, String.toByteArray_ofList]
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.utf8Encode_cons]
    simp only [ByteArray.size_append, List.length_cons, List.utf8Encode_singleton,
      List.size_toByteArray, String.length_utf8EncodeChar]
    have := c.utf8Size_pos
    omega

/-- **A `String` value's bytes and length are `Utf8Length`.** -/
theorem Utf8Length.of_string (s : String) : Utf8Length s.toUTF8.data.toList s.length := by
  have : (⟨s.toUTF8.data.toList.toArray⟩ : ByteArray) = s.toByteArray := by simp
  simp only [Utf8Length, this, String.fromUTF8?, s.isValidUTF8, dite_true, Option.map_some,
    String.fromUTF8_eq_ofByteArray]

/-- `Utf8Length` bytes and length are some `String` value's. -/
theorem Utf8Length.exists_string {d : List UInt8} {l : Nat} (h : Utf8Length d l) :
    ∃ s : String, s.toUTF8.data.toList = d ∧ s.length = l := by
  unfold Utf8Length at h
  cases e : String.fromUTF8? ⟨d.toArray⟩ with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨s, ?_, h⟩
    simp only [String.fromUTF8?] at e
    split at e
    · cases e; simp
    · cases e

/-- **`Utf8Length` is exactly the bytes and length of a `String` value.** -/
theorem Utf8Length.iff_string {d : List UInt8} {l : Nat} :
    Utf8Length d l ↔ ∃ s : String, s.toUTF8.data.toList = d ∧ s.length = l :=
  ⟨Utf8Length.exists_string, fun ⟨s, h1, h2⟩ => h1 ▸ h2 ▸ Utf8Length.of_string s⟩

/-- A valid string's length is at most its bytes. -/
theorem Utf8Length.le_length {d : List UInt8} {l : Nat} (h : Utf8Length d l) : l ≤ d.length := by
  obtain ⟨s, rfl, rfl⟩ := Utf8Length.exists_string h
  have := String.length_le_size_toByteArray s
  rw [String.toUTF8_eq_toByteArray, Array.length_toList]; exact this

/-- Valid strings appended are valid, their lengths added. -/
theorem Utf8Length.append {d₁ d₂ : List UInt8} {l₁ l₂ : Nat} (h₁ : Utf8Length d₁ l₁)
    (h₂ : Utf8Length d₂ l₂) : Utf8Length (d₁ ++ d₂) (l₁ + l₂) := by
  obtain ⟨s, rfl, rfl⟩ := Utf8Length.exists_string h₁
  obtain ⟨t, rfl, rfl⟩ := Utf8Length.exists_string h₂
  have := Utf8Length.of_string (s ++ t)
  simpa [String.toByteArray_append, ByteArray.data_append] using this

/-- Decoding bytes after a valid prefix decodes the rest. -/
theorem utf8Decode?_utf8Encode_append (m : List Char) (b : ByteArray) :
    (m.utf8Encode ++ b).utf8Decode? = b.utf8Decode?.map (m.toArray ++ ·) := by
  induction m with
  | nil => simp
  | cons c m ih =>
    rw [← List.singleton_append, List.utf8Encode_append, ByteArray.append_assoc,
      ByteArray.utf8Decode?_utf8Encode_singleton_append, ih, Option.map_map]
    congr 1; funext x; simp [← Array.append_assoc]

/-- **Cancelling a valid prefix**: bytes whose concatenation after a
valid string is valid, the lengths adding, are valid with the
difference of the lengths. -/
theorem Utf8Length.of_append {d₁ d₂ : List UInt8} {l₁ l₂ : Nat} (h₁ : Utf8Length d₁ l₁)
    (h : Utf8Length (d₁ ++ d₂) (l₁ + l₂)) : Utf8Length d₂ l₂ := by
  obtain ⟨s, rfl, rfl⟩ := Utf8Length.exists_string h₁
  obtain ⟨u, hu, hul⟩ := Utf8Length.exists_string h
  have hb : u.toByteArray = s.toByteArray ++ ⟨d₂.toArray⟩ := by
    apply ByteArray.ext
    simp only [String.toUTF8_eq_toByteArray] at hu
    apply Array.toList_inj.mp
    simp [ByteArray.data_append, hu]
  -- the rest decodes, so it is some characters' encoding
  have hdec := utf8Decode?_utf8Encode_append s.toList ⟨d₂.toArray⟩
  rw [← String.toByteArray_ofList, String.ofList_toList, ← hb, ← String.ofList_toList (s := u),
    String.toByteArray_ofList, List.utf8Decode?_utf8Encode] at hdec
  have hsome : (ByteArray.mk d₂.toArray).utf8Decode?.isSome := by
    cases e : (ByteArray.mk d₂.toArray).utf8Decode? with
    | none => rw [e] at hdec; cases hdec
    | some _ => rfl
  obtain ⟨m₂, hm₂⟩ := ByteArray.isSome_utf8Decode?_iff.mp hsome
  have hu' : u = String.ofList (s.toList ++ m₂) := by
    rw [← String.toByteArray_inj, hb, String.toByteArray_ofList, List.utf8Encode_append, ← hm₂,
      ← String.toByteArray_ofList, String.ofList_toList]
  have hl : (String.ofList m₂).length = l₂ := by
    rw [hu', String.length_ofList, List.length_append, String.length_toList] at hul
    rw [String.length_ofList]; omega
  have := Utf8Length.of_string (String.ofList m₂)
  rw [hl, String.toUTF8_eq_toByteArray, String.toByteArray_ofList, ← hm₂] at this
  exact this

/-! ## `String` objects -/

/-- **The object of a `String` value is valid**: its bytes are valid
UTF-8 and its `m_length` their characters' count. -/
theorem IsString.utf8Length {H : LeanHeap} {w : Nat} {s : String} (h : IsString H w s)
    {hdr : ObjHdr} {cap len : Nat} {data : List UInt8}
    (hw : H w = some (hdr, .string cap len data)) : Utf8Length data len := by
  obtain ⟨-, hdr', cap', he, -⟩ := h
  rw [hw] at he; cases he
  exact Utf8Length.of_string s

/-- **An object whose bytes and length are not `Utf8Length` is no
`String`'s**: a string built unchecked against `String`'s invariant
represents no `String` value. So no `String` operation is passed it
whose runtime arguments represent their values (the representation
premise; typing alone does not give it: an extern declared to return
`String` is trusted to return such an object). -/
theorem IsString.not_of_not_utf8Length {H : LeanHeap} {w : Nat} {hdr : ObjHdr}
    {cap len : Nat} {data : List UInt8} (hw : H w = some (hdr, .string cap len data))
    (hn : ¬ Utf8Length data len) (s : String) : ¬ IsString H w s :=
  fun h => hn (h.utf8Length hw)

/-! ## The runtime's in-place append and push -/

/-- **`lean_string_append`'s in-place effect is an update** when the
right operand is valid and the left's length is at most its bytes (as a
valid left operand's is, `Utf8Length.le_length`): the left operand's
bytes followed by the right's, its length their lengths' sum, within its
capacity with room for the NUL. -/
theorem UpdateAct.stringAppend {o : Obj} {cap len₁ len₂ : Nat} {d₁ d₂ : List UInt8}
    (ho : o.2 = .string cap len₁ d₁) (hcap : d₁.length + d₂.length + 1 ≤ cap)
    (hle : len₁ ≤ d₁.length) (h₂ : Utf8Length d₂ len₂) :
    UpdateAct o (o.1, .string cap (len₁ + len₂) (d₁ ++ d₂)) (fun _ => 0) (fun _ => 0) :=
  .string ho (by simp only [List.length_append]; omega)
    (by have := Utf8Length.le_length h₂; simp only [List.length_append]; omega)
    fun h₁ => h₁.append h₂

/-- An update of a string is a string's bytes and length rewritten
within its capacity, a valid string kept valid, no reference consumed or
produced (`UpdateAct.string`, or a whole rewrite, `UpdateAct.rewrite`,
which may also set the linearity mark). -/
theorem UpdateAct.of_string {o o' : Obj} {c p : Nat → Nat} {cap len : Nat} {d : List UInt8}
    (h : UpdateAct o o' c p) (ho : o.2 = .string cap len d) :
    ∃ len' d', o'.2 = .string cap len' d' ∧ d'.length + 1 ≤ cap ∧ len' ≤ d'.length ∧
      (Utf8Length d len → Utf8Length d' len') ∧ c = (fun _ => 0) ∧ p = (fun _ => 0) := by
  cases h with
  | push he => rw [ho] at he; cases he
  | store hs => rw [ho] at hs; cases hs
  | layout he => rw [ho] at he; cases he
  | sarray he => rw [ho] at he; cases he
  | string he hcap hle hu =>
    rw [ho] at he; simp only [ObjBody.string.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨_, _, rfl, hcap, hle, hu, rfl, rfl⟩
  | rewrite hip _ hext hwf hutf =>
    obtain ⟨h₀, b⟩ := o
    obtain ⟨h₁, b'⟩ := o'
    simp only at ho
    subst ho
    cases b' with
    | string cap' len' d' =>
      have hc : cap' = cap := by
        simp only [Obj.extent] at hext; omega
      subst hc
      obtain ⟨-, -, -, -, -, -, -, hcap, hle⟩ := hwf
      refine ⟨len', d', rfl, hcap, hle, hutf _ _ _ _ _ _ rfl rfl, ?_, ?_⟩ <;>
        exact funext fun q => by simp [ObjBody.refs, ObjBody.fields]
    | _ => simp [InPlace] at hip

/-- **The append's in-place effect is an update exactly when it fits
and the right operand is valid**, from a valid left operand: room for
the bytes and the NUL, and the right operand's bytes and length
`Utf8Length` (once the result fits, the right operand's validity
decides). A right
operand built unchecked against `String`'s invariant (no `String`'s,
`IsString.not_of_not_utf8Length`) is what `UpdateAct` excludes. -/
theorem UpdateAct.stringAppend_iff {hdr : ObjHdr} {cap len₁ len₂ : Nat} {d₁ d₂ : List UInt8}
    (h₁ : Utf8Length d₁ len₁) {c p : Nat → Nat} :
    UpdateAct (hdr, .string cap len₁ d₁) (hdr, .string cap (len₁ + len₂) (d₁ ++ d₂)) c p ↔
      d₁.length + d₂.length + 1 ≤ cap ∧ Utf8Length d₂ len₂ ∧ c = (fun _ => 0) ∧
        p = (fun _ => 0) := by
  constructor
  · intro h
    obtain ⟨len', d', he, hcap, -, hu, rfl, rfl⟩ := h.of_string rfl
    simp only [ObjBody.string.injEq, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨by simpa using hcap, h₁.of_append (hu h₁), rfl, rfl⟩
  · rintro ⟨hcap, h₂, rfl, rfl⟩
    exact UpdateAct.stringAppend rfl hcap (Utf8Length.le_length h₁) h₂

/-- **`String.append`'s in place**: for the objects of two `String`
values, the left one's updated by `lean_string_append`'s in-place path
(room for both operands' bytes and the NUL) is an `UpdateAct`. -/
theorem UpdateAct.stringAppend_of_isString {H : LeanHeap} {w₁ w₂ : Nat} {s₁ s₂ : String}
    (h₁ : IsString H w₁ s₁) (h₂ : IsString H w₂ s₂) {o : Obj} {cap len₁ len₂ : Nat}
    {d₁ d₂ : List UInt8} (ho₁ : H w₁ = some o) (ho : o.2 = .string cap len₁ d₁)
    {hdr₂ : ObjHdr} {cap₂ : Nat} (ho₂ : H w₂ = some (hdr₂, .string cap₂ len₂ d₂))
    (hcap : d₁.length + d₂.length + 1 ≤ cap) :
    UpdateAct o (o.1, .string cap (len₁ + len₂) (d₁ ++ d₂)) (fun _ => 0) (fun _ => 0) := by
  have hv₁ : Utf8Length d₁ len₁ := by
    obtain ⟨hdr, body⟩ := o; simp only at ho; subst ho; exact h₁.utf8Length ho₁
  exact UpdateAct.stringAppend ho hcap (Utf8Length.le_length hv₁) (h₂.utf8Length ho₂)

/-- **The appended object is the `String` concatenation's** (a
representation lemma): the left operand's object rewritten with the
append's bytes and length is `s₁ ++ s₂`'s. It is a heap rewrite, not a
runtime step: the runtime rewrites in place only on its fast path (an
exclusive left operand with room, asserted distinct from the right,
`UpdateAct.stringAppend_of_isString`), and otherwise, returning
normally, copies. -/
theorem IsString.stringAppend {H : LeanHeap} {w₁ w₂ : Nat} {s₁ s₂ : String}
    (h₁ : IsString H w₁ s₁) (h₂ : IsString H w₂ s₂) {hdr : ObjHdr} {cap len₁ len₂ : Nat}
    {d₁ d₂ : List UInt8} (ho₁ : H w₁ = some (hdr, .string cap len₁ d₁)) {hdr₂ : ObjHdr}
    {cap₂ : Nat} (ho₂ : H w₂ = some (hdr₂, .string cap₂ len₂ d₂)) :
    IsString (H.set w₁ (hdr, .string cap (len₁ + len₂) (d₁ ++ d₂))) w₁ (s₁ ++ s₂) := by
  obtain ⟨hp, hdr', cap', he₁, ht⟩ := h₁
  obtain ⟨-, hdr₂', cap₂', he₂, -⟩ := h₂
  rw [ho₁] at he₁; cases he₁; rw [ho₂] at he₂; cases he₂
  refine ⟨hp, hdr, cap, ?_, ht⟩
  simp [LeanHeap.set, String.toByteArray_append, ByteArray.data_append]

/-- **`lean_string_push`'s in-place effect is an update**: the
character's UTF-8 encoding appended, the length one more, within the
capacity with room for the NUL (the runtime's in-place path asks for
four bytes' room, `m_size + 4 ≤ m_capacity`, which implies it), when the
length is at most the bytes (as a valid string's is). -/
theorem UpdateAct.stringPush {o : Obj} {cap len : Nat} {d : List UInt8} (c : Char)
    (ho : o.2 = .string cap len d) (hcap : d.length + 1 + 4 ≤ cap) (hle : len ≤ d.length) :
    UpdateAct o (o.1, .string cap (len + 1) (d ++ String.utf8EncodeChar c)) (fun _ => 0)
      (fun _ => 0) := by
  have hc : Utf8Length (String.utf8EncodeChar c) 1 := by
    have := Utf8Length.of_string (String.singleton c)
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_singleton, List.utf8Encode_singleton,
      List.toList_data_toByteArray, String.length_singleton] at this
    exact this
  have := c.utf8Size_le_four
  exact UpdateAct.stringAppend ho (by simp only [String.length_utf8EncodeChar]; omega) hle hc

/-- **`String.push` in place**: for the object of a `String` value, the
push's in-place effect is an `UpdateAct`, and its result the object of
`s.push c`. -/
theorem IsString.stringPush {H : LeanHeap} {w : Nat} {s : String} (h : IsString H w s)
    {hdr : ObjHdr} {cap len : Nat} {d : List UInt8} (hw : H w = some (hdr, .string cap len d))
    (c : Char) (hcap : d.length + 1 + 4 ≤ cap) :
    UpdateAct (hdr, .string cap len d) (hdr, .string cap (len + 1) (d ++ String.utf8EncodeChar c))
        (fun _ => 0) (fun _ => 0) ∧
      IsString (H.set w (hdr, .string cap (len + 1) (d ++ String.utf8EncodeChar c))) w
        (s.push c) := by
  refine ⟨UpdateAct.stringPush c rfl hcap (Utf8Length.le_length (h.utf8Length hw)), ?_⟩
  obtain ⟨hp, hdr', cap', he, ht⟩ := h
  rw [hw] at he; cases he
  refine ⟨hp, hdr, cap, ?_, ht⟩
  have hb : (s.push c).toUTF8.data.toList = s.toUTF8.data.toList ++ String.utf8EncodeChar c := by
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_push, List.utf8Encode_singleton,
      ByteArray.data_append, Array.toList_append, List.toList_data_toByteArray]; rfl
  rw [hb, String.length_push]
  exact ite_eq_left_iff.mpr fun h => absurd rfl h

end LeanObjectModel
