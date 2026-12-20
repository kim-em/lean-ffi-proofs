/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.Objects
public import LeanObjectModel.Repr.IO

/-!
# Deciding representations

`LeanReprDec α` decides `LeanRepr.repr` and `LeanRepr.boxed` for `α`, in
any heap. The fixtures use it to check the trusted instances against the
bytes of real runtime objects (`tests/fixtures`), and proofs about
concrete heaps can use `decide`.

Each object predicate is equivalent to a lookup `∃ o, H w = some o ∧ Q o`
with `Q` decidable. For floats, the stored bits determine the encoding.
-/

@[expose] public section

namespace LeanObjectModel

/-- Decides representations of `α`. -/
class LeanReprDec (α : Type) [LeanRepr α] where
  decRepr : (H : LeanHeap) → (x : α) → (v : AbiVal) → Decidable (LeanRepr.repr H x v)
  decBoxed : (H : LeanHeap) → (x : α) → (w : Nat) → Decidable (LeanRepr.boxed H x w)

instance {α : Type} [LeanRepr α] [LeanReprDec α] (H : LeanHeap) (x : α) (v : AbiVal) :
    Decidable (LeanRepr.repr H x v) := LeanReprDec.decRepr H x v

instance {α : Type} [LeanRepr α] [LeanReprDec α] (H : LeanHeap) (x : α) (w : Nat) :
    Decidable (LeanRepr.boxed H x w) := LeanReprDec.decBoxed H x w

/-- Deciding a property of the object at `w`. -/
instance decLookup (H : LeanHeap) (w : Nat) (Q : Obj → Prop) [DecidablePred Q] :
    Decidable (∃ o, H w = some o ∧ Q o) :=
  match h : H w with
  | none => isFalse (by rintro ⟨o, h', -⟩; cases h')
  | some o =>
    if hq : Q o then isTrue ⟨o, rfl, hq⟩
    else isFalse (by rintro ⟨o', h', hq'⟩; cases h'; exact hq hq')

/-! ## Boxed bytes and floats -/

/-- The object is a boxed-bytes constructor holding `bs`. -/
def QBytes (bs : List UInt8) : Obj → Prop
  | (hdr, .ctor [] bs') => bs' = bs ∧ hdr.tag = 0 ∧ hdr.other = 0
  | _ => False

instance (bs : List UInt8) : DecidablePred (QBytes bs) := fun o =>
  match o with
  | (_, .ctor [] _) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .ctor (_ :: _) _) | (_, .array ..) | (_, .sarray ..) | (_, .string ..)
  | (_, .closure ..) | (_, .sealed ..) => isFalse id

theorem boxedBytes_iff {H : LeanHeap} {w : Nat} {bs : List UInt8} :
    BoxedBytes H w bs ↔ IsObjPtr w ∧ ∃ o, H w = some o ∧ QBytes bs o := by
  constructor
  · rintro ⟨hs, hdr, hH, ht, ho⟩; exact ⟨hs, _, hH, rfl, ht, ho⟩
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .ctor [] _, ⟨rfl, ht, ho⟩ => exact ⟨hs, hdr, hH, ht, ho⟩

instance (H : LeanHeap) (w : Nat) (bs : List UInt8) : Decidable (BoxedBytes H w bs) :=
  decidable_of_iff _ boxedBytes_iff.symm

/-- The object holds the bytes of some 64-bit word `b` with `P b`. -/
def QBytesWord (n : Nat) (P : Nat → Prop) : Obj → Prop
  | (hdr, .ctor [] bs) => bs.length = n ∧ P (ofLeBytes bs) ∧ hdr.tag = 0 ∧ hdr.other = 0
  | _ => False

instance (n : Nat) (P : Nat → Prop) [DecidablePred P] : DecidablePred (QBytesWord n P) :=
  fun o => match o with
  | (_, .ctor [] _) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .ctor (_ :: _) _) | (_, .array ..) | (_, .sarray ..) | (_, .string ..)
  | (_, .closure ..) | (_, .sealed ..) => isFalse id

/-- A boxed value whose bytes are those of some `b < 2 ^ (8 * n)` with `P b`. -/
theorem exists_boxedBytes_iff {H : LeanHeap} {w n : Nat} {P : Nat → Prop} :
    (∃ b, b < 2 ^ (8 * n) ∧ P b ∧ BoxedBytes H w (leBytes n b)) ↔
      IsObjPtr w ∧ ∃ o, H w = some o ∧ QBytesWord n P o := by
  constructor
  · rintro ⟨b, hb, hp, hs, hdr, hH, ht, ho⟩
    refine ⟨hs, _, hH, by simp, ?_, ht, ho⟩
    rwa [ofLeBytes_leBytes, Nat.mod_eq_of_lt hb]
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .ctor [] bs, ⟨hl, hp, ht, ho⟩ =>
      refine ⟨ofLeBytes bs, hl ▸ ofLeBytes_lt bs, hp, hs, hdr, ?_, ht, ho⟩
      rw [hH, ← hl, leBytes_ofLeBytes]

/-! ## Scalars -/

instance : LeanReprDec UInt8 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec UInt16 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec UInt32 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec UInt64 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (BoxedBytes ..))⟩
instance : LeanReprDec USize := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (BoxedBytes ..))⟩
instance : LeanReprDec Int8 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec Int16 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec Int32 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec Int64 := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (BoxedBytes ..))⟩
instance : LeanReprDec ISize := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (BoxedBytes ..))⟩
instance : LeanReprDec Bool := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec Char := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩
instance : LeanReprDec Unit := ⟨fun _ _ _ => inferInstanceAs (Decidable (_ = _)),
  fun _ _ _ => inferInstanceAs (Decidable (_ = _))⟩

/-- The bits of a `double` ABI value. -/
def AbiVal.f64? : AbiVal → Option UInt64
  | .f64 b => some b
  | _ => none

/-- The bits of a `float` ABI value. -/
def AbiVal.f32? : AbiVal → Option UInt32
  | .f32 b => some b
  | _ => none

theorem float_repr_iff {H : LeanHeap} {x : Float} {v : AbiVal} :
    LeanRepr.repr H x v ↔ v.f64?.map Float.ofBits = some x := by
  constructor
  · rintro ⟨b, hb, rfl⟩; simp [AbiVal.f64?, hb]
  · intro h
    cases v <;> simp [AbiVal.f64?] at h
    exact ⟨_, h, rfl⟩

theorem float_boxed_iff {H : LeanHeap} {x : Float} {w : Nat} :
    LeanRepr.boxed H x w ↔
      IsObjPtr w ∧ ∃ o, H w = some o ∧ QBytesWord 8 (fun b => Float.ofBits (UInt64.ofNat b) = x) o := by
  rw [← exists_boxedBytes_iff]
  constructor
  · rintro ⟨bits, hb, hB⟩
    exact ⟨bits.toNat, bits.toNat_lt, by simpa using hb, hB⟩
  · rintro ⟨b, hlt, hp, hB⟩
    refine ⟨UInt64.ofNat b, hp, ?_⟩
    have : (UInt64.ofNat b).toNat = b := by simp only [UInt64.toNat_ofNat']; omega
    rwa [this]

instance : LeanReprDec Float where
  decRepr _ _ _ := decidable_of_iff _ float_repr_iff.symm
  decBoxed _ _ _ := decidable_of_iff _ float_boxed_iff.symm

theorem float32_repr_iff {H : LeanHeap} {x : Float32} {v : AbiVal} :
    LeanRepr.repr H x v ↔ v.f32?.map Float32.ofBits = some x := by
  constructor
  · rintro ⟨b, hb, rfl⟩; simp [AbiVal.f32?, hb]
  · intro h
    cases v <;> simp [AbiVal.f32?] at h
    exact ⟨_, h, rfl⟩

theorem float32_boxed_iff {H : LeanHeap} {x : Float32} {w : Nat} :
    LeanRepr.boxed H x w ↔
      IsObjPtr w ∧ ∃ o, H w = some o ∧ QBytesWord 4 (fun b => Float32.ofBits (UInt32.ofNat b) = x) o := by
  rw [← exists_boxedBytes_iff]
  constructor
  · rintro ⟨bits, hb, hB⟩
    exact ⟨bits.toNat, bits.toNat_lt, by simpa using hb, hB⟩
  · rintro ⟨b, hlt, hp, hB⟩
    refine ⟨UInt32.ofNat b, hp, ?_⟩
    have : (UInt32.ofNat b).toNat = b := by simp only [UInt32.toNat_ofNat']; omega
    rwa [this]

instance : LeanReprDec Float32 where
  decRepr _ _ _ := decidable_of_iff _ float32_repr_iff.symm
  decBoxed _ _ _ := decidable_of_iff _ float32_boxed_iff.symm

/-! ## Objects -/

/-- Deciding an object instance's `repr` from its `boxed`. -/
def decOfBoxed {α : Type} {Dom : α → Prop} {b : LeanHeap → α → Nat → Prop}
    (d : ∀ H x w, Decidable (b H x w)) (H : LeanHeap) (x : α) (v : AbiVal) :
    Decidable ((LeanRepr.ofBoxed Dom b).repr H x v) :=
  match v with
  | .obj w =>
    match d H x w with
    | isTrue h => isTrue ⟨w, rfl, h⟩
    | isFalse h => isFalse (by rintro ⟨w', h1, h2⟩; cases h1; exact h h2)
  | .u8 _ | .u16 _ | .u32 _ | .u64 _ | .f32 _ | .f64 _ =>
    isFalse (by rintro ⟨_, h, _⟩; cases h)

/-- The object is a constructor with tag `t`, no scalar area, and fields
satisfying `P`. -/
def QCtor (t : Nat) (P : List Nat → Prop) : Obj → Prop
  | (hdr, .ctor fs []) => hdr.tag = t ∧ hdr.other = fs.length ∧ P fs
  | _ => False

instance (t : Nat) (P : List Nat → Prop) [DecidablePred P] : DecidablePred (QCtor t P) :=
  fun o => match o with
  | (_, .ctor _ []) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .ctor _ (_ :: _)) | (_, .array ..) | (_, .sarray ..) | (_, .string ..)
  | (_, .closure ..) | (_, .sealed ..) => isFalse id

theorem exists_ctorAt_iff {H : LeanHeap} {w t : Nat} {P : List Nat → Prop} :
    (∃ fs, CtorAt H w t fs ∧ P fs) ↔ IsObjPtr w ∧ ∃ o, H w = some o ∧ QCtor t P o := by
  constructor
  · rintro ⟨fs, ⟨hs, hdr, hH, ht, ho⟩, hp⟩; exact ⟨hs, _, hH, ht, ho, hp⟩
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .ctor fs [], ⟨ht, ho, hp⟩ => exact ⟨fs, ⟨hs, hdr, hH, ht, ho⟩, hp⟩

instance (H : LeanHeap) (w t : Nat) (P : List Nat → Prop) [DecidablePred P] :
    Decidable (∃ fs, CtorAt H w t fs ∧ P fs) :=
  decidable_of_iff _ exists_ctorAt_iff.symm

/-- One field satisfying `Q`. -/
def Fields1 (Q : Nat → Prop) : List Nat → Prop
  | [f] => Q f
  | _ => False

instance (Q : Nat → Prop) [DecidablePred Q] : DecidablePred (Fields1 Q) := fun fs =>
  match fs with
  | [f] => inferInstanceAs (Decidable (Q f))
  | [] | _ :: _ :: _ => isFalse id

/-- Two fields satisfying `Q`. -/
def Fields2 (Q : Nat → Nat → Prop) : List Nat → Prop
  | [f, g] => Q f g
  | _ => False

instance (Q : Nat → Nat → Prop) [∀ f g, Decidable (Q f g)] : DecidablePred (Fields2 Q) :=
  fun fs => match fs with
  | [f, g] => inferInstanceAs (Decidable (Q f g))
  | [] | [_] | _ :: _ :: _ :: _ => isFalse id

theorem ctor1_iff {H : LeanHeap} {w t : Nat} {Q : Nat → Prop} :
    (∃ f, CtorAt H w t [f] ∧ Q f) ↔ ∃ fs, CtorAt H w t fs ∧ Fields1 Q fs :=
  ⟨fun ⟨f, h, hq⟩ => ⟨[f], h, hq⟩, fun ⟨fs, h, hq⟩ => match fs, hq with | [f], hq => ⟨f, h, hq⟩⟩

theorem ctor2_iff {H : LeanHeap} {w t : Nat} {Q : Nat → Nat → Prop} :
    (∃ f g, CtorAt H w t [f, g] ∧ Q f g) ↔ ∃ fs, CtorAt H w t fs ∧ Fields2 Q fs :=
  ⟨fun ⟨f, g, h, hq⟩ => ⟨[f, g], h, hq⟩,
   fun ⟨fs, h, hq⟩ => match fs, hq with | [f, g], hq => ⟨f, g, h, hq⟩⟩

instance (H : LeanHeap) (w t : Nat) (Q : Nat → Prop) [DecidablePred Q] :
    Decidable (∃ f, CtorAt H w t [f] ∧ Q f) := decidable_of_iff _ ctor1_iff.symm

instance (H : LeanHeap) (w t : Nat) (Q : Nat → Nat → Prop) [∀ f g, Decidable (Q f g)] :
    Decidable (∃ f g, CtorAt H w t [f, g] ∧ Q f g) := decidable_of_iff _ ctor2_iff.symm

/-! ### Scalar arrays and strings -/

def QByteArray (x : ByteArray) : Obj → Prop
  | (hdr, .sarray _ d) => d = x.data.toList ∧ hdr.tag = Layout.tagScalarArray ∧ hdr.elemSize = 1
  | _ => False

instance (x : ByteArray) : DecidablePred (QByteArray x) := fun o => match o with
  | (_, .sarray ..) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .ctor ..) | (_, .array ..) | (_, .string ..) | (_, .closure ..) | (_, .sealed ..) => isFalse id

theorem isByteArray_iff {H : LeanHeap} {w : Nat} {x : ByteArray} :
    IsByteArray H w x ↔ IsObjPtr w ∧ ∃ o, H w = some o ∧ QByteArray x o := by
  constructor
  · rintro ⟨hs, hdr, cap, hH, ht, he⟩; exact ⟨hs, _, hH, rfl, ht, he⟩
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .sarray cap _, ⟨rfl, ht, he⟩ => exact ⟨hs, hdr, cap, hH, ht, he⟩

instance : LeanReprDec ByteArray where
  decBoxed _ _ _ := decidable_of_iff _ isByteArray_iff.symm
  decRepr := decOfBoxed fun _ _ _ => decidable_of_iff _ isByteArray_iff.symm

/-- The 64-bit little-endian words of a byte list, eight bytes each; a
shorter tail is dropped. -/
def toWords : List UInt8 → List Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    ofLeBytes [b0, b1, b2, b3, b4, b5, b6, b7] :: toWords rest
  | _ => []

theorem wordBytes_toWords (d : List UInt8) (h : d.length % 8 = 0) : wordBytes (toWords d) = d := by
  match d, h with
  | [], _ => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h =>
    have ih := wordBytes_toWords rest (by simp at h; omega)
    have hl := leBytes_ofLeBytes [b0, b1, b2, b3, b4, b5, b6, b7]
    simp only [toWords, wordBytes, List.flatMap_cons] at ih ⊢
    rw [ih]; simp only [List.length_cons, List.length_nil] at hl; rw [hl]; rfl
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => simp at h

theorem toWords_lt (d : List UInt8) : ∀ n ∈ toWords d, n < 2 ^ 64 := by
  match d with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    intro n hn
    simp only [toWords, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact ofLeBytes_lt [b0, b1, b2, b3, b4, b5, b6, b7]
    · exact toWords_lt rest n hn
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => simp [toWords]

theorem toWords_wordBytes (ws : List Nat) (h : ∀ w ∈ ws, w < 2 ^ 64) :
    toWords (wordBytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (by simp)
    have ih := ih (fun v hv => h v (by simp [hv]))
    have h8 : leBytes 8 w = [UInt8.ofNat (w % 256), UInt8.ofNat (w / 256 % 256),
        UInt8.ofNat (w / 256 / 256 % 256), UInt8.ofNat (w / 256 / 256 / 256 % 256),
        UInt8.ofNat (w / 256 / 256 / 256 / 256 % 256),
        UInt8.ofNat (w / 256 / 256 / 256 / 256 / 256 % 256),
        UInt8.ofNat (w / 256 / 256 / 256 / 256 / 256 / 256 % 256),
        UInt8.ofNat (w / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256)] := rfl
    have hv : ofLeBytes (leBytes 8 w) = w := by rw [ofLeBytes_leBytes]; exact Nat.mod_eq_of_lt hw
    simp only [wordBytes, List.flatMap_cons] at ih ⊢
    rw [h8] at hv ⊢
    simp only [List.cons_append, List.nil_append, toWords]
    rw [hv, ih]

def QFloatArray (x : FloatArray) : Obj → Prop
  | (hdr, .sarray _ d) => d.length % 8 = 0 ∧
      (toWords d).map (fun n => Float.ofBits (UInt64.ofNat n)) = x.data.toList ∧
      hdr.tag = Layout.tagScalarArray ∧ hdr.elemSize = 8
  | _ => False

instance (x : FloatArray) : DecidablePred (QFloatArray x) := fun o => match o with
  | (_, .sarray ..) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .ctor ..) | (_, .array ..) | (_, .string ..) | (_, .closure ..) | (_, .sealed ..) => isFalse id

theorem isFloatArray_iff {H : LeanHeap} {w : Nat} {x : FloatArray} :
    IsFloatArray H w x ↔ IsObjPtr w ∧ ∃ o, H w = some o ∧ QFloatArray x o := by
  constructor
  · rintro ⟨hs, hdr, cap, ws, hws, hH, ht, he⟩
    refine ⟨hs, _, hH, by simp, ?_, ht, he⟩
    rw [toWords_wordBytes _ (by simp; exact fun a _ => a.toNat_lt), List.map_map, ← hws]
    congr 1; funext a; simp
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .sarray cap d, ⟨hm, hx, ht, he⟩ =>
      refine ⟨hs, hdr, cap, (toWords d).map UInt64.ofNat, by rw [List.map_map]; exact hx, ?_, ht, he⟩
      rw [hH, List.map_map]
      have : (toWords d).map (UInt64.toNat ∘ UInt64.ofNat) = toWords d := by
        conv => rhs; rw [← List.map_id (toWords d)]
        apply List.map_congr_left
        intro n hn
        simp only [Function.comp, id, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (toWords_lt d n hn)
      rw [this, wordBytes_toWords d hm]

instance : LeanReprDec FloatArray where
  decBoxed _ _ _ := decidable_of_iff _ isFloatArray_iff.symm
  decRepr := decOfBoxed fun _ _ _ => decidable_of_iff _ isFloatArray_iff.symm

def QString (s : String) : Obj → Prop
  | (hdr, .string _ len d) => len = s.length ∧ d = s.toUTF8.data.toList ∧ hdr.tag = Layout.tagString
  | _ => False

instance (s : String) : DecidablePred (QString s) := fun o => match o with
  | (_, .string ..) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .ctor ..) | (_, .array ..) | (_, .sarray ..) | (_, .closure ..) | (_, .sealed ..) => isFalse id

theorem isString_iff {H : LeanHeap} {w : Nat} {s : String} :
    IsString H w s ↔ IsObjPtr w ∧ ∃ o, H w = some o ∧ QString s o := by
  constructor
  · rintro ⟨hs, hdr, cap, hH, ht⟩; exact ⟨hs, _, hH, rfl, rfl, ht⟩
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .string cap _ _, ⟨rfl, rfl, ht⟩ => exact ⟨hs, hdr, cap, hH, ht⟩

instance : LeanReprDec String where
  decBoxed _ _ _ := decidable_of_iff _ isString_iff.symm
  decRepr := decOfBoxed fun _ _ _ => decidable_of_iff _ isString_iff.symm

/-! ### Arrays -/

def QArray {α : Type} [LeanRepr α] (H : LeanHeap) (xs : Array α) : Obj → Prop
  | (hdr, .array _ ws) => hdr.tag = Layout.tagArray ∧ ws.length = xs.size ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.size), LeanRepr.boxed H xs[i] ws[i]
  | _ => False

instance {α : Type} [LeanRepr α] [LeanReprDec α] (H : LeanHeap) (xs : Array α) :
    DecidablePred (QArray H xs) := fun o => match o with
  | (_, .array ..) => inferInstanceAs (Decidable (_ ∧ _))
  | (_, .ctor ..) | (_, .sarray ..) | (_, .string ..) | (_, .closure ..) | (_, .sealed ..) => isFalse id

theorem isArray_iff {α : Type} [LeanRepr α] {H : LeanHeap} {w : Nat} {xs : Array α} :
    IsArray H w xs ↔ IsObjPtr w ∧ ∃ o, H w = some o ∧ QArray H xs o := by
  constructor
  · rintro ⟨hs, hdr, cap, ws, hH, ht, hl, he⟩; exact ⟨hs, _, hH, ht, hl, he⟩
  · rintro ⟨hs, ⟨hdr, b⟩, hH, hq⟩
    match b, hq with
    | .array cap ws, ⟨ht, hl, he⟩ => exact ⟨hs, hdr, cap, ws, hH, ht, hl, he⟩

instance {α : Type} [LeanRepr α] [LeanReprDec α] : LeanReprDec (Array α) where
  decBoxed _ _ _ := decidable_of_iff _ isArray_iff.symm
  decRepr := decOfBoxed fun _ _ _ => decidable_of_iff _ isArray_iff.symm

/-! ### Numbers and inductive types -/

instance (H : LeanHeap) (w : Nat) (bs : List UInt8) : Decidable (IsBigNum H w bs) :=
  haveI := decidable_of_iff _ (isByteArray_iff (H := H) (w := w) (x := ⟨bs.toArray⟩)).symm
  inferInstanceAs (Decidable (_ ∧ _))

instance (H : LeanHeap) (w n : Nat) : Decidable (IsNat H w n) := by
  unfold IsNat; infer_instance

instance (H : LeanHeap) (w : Nat) (i : Int) : Decidable (IsInt H w i) := by
  unfold IsInt; infer_instance

instance : LeanReprDec Nat where
  decBoxed H n w := inferInstanceAs (Decidable (IsNat H w n))
  decRepr := decOfBoxed fun H n w => inferInstanceAs (Decidable (IsNat H w n))

instance : LeanReprDec Int where
  decBoxed H i w := inferInstanceAs (Decidable (IsInt H w i))
  decRepr := decOfBoxed fun H i w => inferInstanceAs (Decidable (IsInt H w i))

instance {α : Type} [LeanRepr α] [LeanReprDec α] : LeanReprDec (Option α) :=
  have d : ∀ H (o : Option α) w, Decidable (LeanRepr.boxed H o w) := fun H o w =>
    match o with
    | none => inferInstanceAs (Decidable (w = box 0))
    | some x => inferInstanceAs (Decidable (∃ f, CtorAt H w 1 [f] ∧ LeanRepr.boxed H x f))
  ⟨decOfBoxed d, d⟩

instance {α β : Type} [LeanRepr α] [LeanReprDec α] [LeanRepr β] [LeanReprDec β] :
    LeanReprDec (α × β) :=
  have d : ∀ H (p : α × β) w, Decidable (LeanRepr.boxed H p w) := fun H p w =>
    inferInstanceAs (Decidable (∃ f g, CtorAt H w 0 [f, g] ∧
      (LeanRepr.boxed H p.1 f ∧ LeanRepr.boxed H p.2 g)))
  ⟨decOfBoxed d, d⟩

instance {α β : Type} [LeanRepr α] [LeanReprDec α] [LeanRepr β] [LeanReprDec β] :
    LeanReprDec (α ⊕ β) :=
  have d : ∀ H (s : α ⊕ β) w, Decidable (LeanRepr.boxed H s w) := fun H s w =>
    match s with
    | .inl a => inferInstanceAs (Decidable (∃ f, CtorAt H w 0 [f] ∧ LeanRepr.boxed H a f))
    | .inr b => inferInstanceAs (Decidable (∃ f, CtorAt H w 1 [f] ∧ LeanRepr.boxed H b f))
  ⟨decOfBoxed d, d⟩

instance {ε α : Type} [LeanRepr ε] [LeanReprDec ε] [LeanRepr α] [LeanReprDec α] :
    LeanReprDec (Except ε α) :=
  have d : ∀ H (e : Except ε α) w, Decidable (LeanRepr.boxed H e w) := fun H e w =>
    match e with
    | .error x => inferInstanceAs (Decidable (∃ f, CtorAt H w 0 [f] ∧ LeanRepr.boxed H x f))
    | .ok a => inferInstanceAs (Decidable (∃ f, CtorAt H w 1 [f] ∧ LeanRepr.boxed H a f))
  ⟨decOfBoxed d, d⟩

/-- Deciding `IsList`, by recursion on the list. -/
def decIsList {α : Type} [LeanRepr α] [LeanReprDec α] (H : LeanHeap) :
    (xs : List α) → (w : Nat) → Decidable (IsList H w xs)
  | [], w => inferInstanceAs (Decidable (w = box 0))
  | x :: xs, w =>
    have : ∀ t, Decidable (IsList H t xs) := decIsList H xs
    inferInstanceAs (Decidable (∃ f t, CtorAt H w 1 [f, t] ∧
      (LeanRepr.boxed H x f ∧ IsList H t xs)))

instance {α : Type} [LeanRepr α] [LeanReprDec α] : LeanReprDec (List α) :=
  ⟨decOfBoxed fun H xs w => decIsList H xs w, fun H xs w => decIsList H xs w⟩

/-! ### `BaseIO` and `EIO` results -/

instance {σ α : Type} [LeanRepr α] [LeanReprDec α] : LeanReprDec (ST.Out σ α) :=
  ⟨fun H o v => LeanReprDec.decRepr H o.val v, fun H o w => LeanReprDec.decBoxed H o.val w⟩

instance (H : LeanHeap) (w : Nat) (ok : Bool) (Q : Nat → Prop) [DecidablePred Q] :
    Decidable (∃ f, IsIOResult H w ok f ∧ Q f) :=
  inferInstanceAs (Decidable (∃ f, CtorAt H w (if ok then 0 else 1) [f] ∧ Q f))

instance {ε α : Type} [LeanRepr ε] [LeanReprDec ε] [LeanRepr α] [LeanReprDec α]
    (H : LeanHeap) (w : Nat) (r : Except ε α) : Decidable (IsEIOResult H w r) :=
  match r with
  | .ok a => inferInstanceAs (Decidable (∃ f, IsIOResult H w true f ∧ LeanRepr.boxed H a f))
  | .error e => inferInstanceAs (Decidable (∃ f, IsIOResult H w false f ∧ LeanRepr.boxed H e f))

instance {ε σ α : Type} [LeanRepr ε] [LeanReprDec ε] [LeanRepr α] [LeanReprDec α] :
    LeanReprDec (EST.Out ε σ α) :=
  have d : ∀ H (o : EST.Out ε σ α) w, Decidable (LeanRepr.boxed H o w) := fun H o w =>
    match o with
    | .ok a _ => inferInstanceAs (Decidable (IsEIOResult H w (.ok a : Except ε α)))
    | .error e _ => inferInstanceAs (Decidable (IsEIOResult H w (.error e : Except ε α)))
  ⟨decOfBoxed d, d⟩

instance {α : Type} [LeanRepr α] [LeanReprDec α] (H : LeanHeap) (a : α) (v : AbiVal) :
    Decidable (BaseIOResult H a v) := inferInstanceAs (Decidable (LeanRepr.repr H a v))

instance {ε α : Type} [LeanRepr ε] [LeanReprDec ε] [LeanRepr α] [LeanReprDec α]
    (H : LeanHeap) (r : Except ε α) (v : AbiVal) : Decidable (EIOResult H r v) :=
  match v with
  | .obj w => decidable_of_iff (IsEIOResult H w r) ⟨fun h => ⟨w, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩
  | .u8 _ | .u16 _ | .u32 _ | .u64 _ | .f32 _ | .f64 _ => isFalse (by rintro ⟨_, h, _⟩; cases h)

instance {α : Type} [LeanRepr α] [LeanReprDec α] (H : LeanHeap) (a : α) (v : AbiVal) :
    Decidable (IOResultOk H a v) :=
  decidable_of_iff (EIOResult H (.ok a : Except Unit α) v) eioResult_ok_iff

instance (H : LeanHeap) (v : AbiVal) : Decidable (IOResultError H v) :=
  match v with
  | .obj w => decidable_of_iff (∃ f, IsIOResult H w false f ∧ True)
      ⟨fun ⟨f, h, _⟩ => ⟨w, f, rfl, h⟩, fun ⟨_, f, h, h'⟩ => by cases h; exact ⟨f, h', trivial⟩⟩
  | .u8 _ | .u16 _ | .u32 _ | .u64 _ | .f32 _ | .f64 _ => isFalse (by rintro ⟨_, _, h, _⟩; cases h)

end LeanObjectModel
