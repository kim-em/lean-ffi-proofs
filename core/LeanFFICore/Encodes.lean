/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Heap

/-!
# `Encodes`: the heap model in bytes

`Encodes H rd` says that the byte reader `rd` holds the objects of `H`
as the runtime lays them out (`lean.h`, on the 64-bit little-endian
target). It is stated over an abstract reader `rd : Nat → Option UInt8`,
so one definition serves the C memory (`DecodesC`, in `c`) and Kraken's
memory (`asm_extern`).

Each object is at a nonzero, 8-aligned address with its extent inside
the address space (`ObjAt`), distinct objects do not overlap, and every
reference in a body is to an object of `H`.
-/

@[expose] public section

namespace LeanFFI

/-- A byte reader: the byte at each address, where one is readable. -/
abbrev ByteReader := Nat → Option UInt8

/-- `rd` holds the bytes `bs` from `a`. -/
def BytesAt (rd : ByteReader) (a : Nat) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), rd (a + i) = some bs[i]

instance (rd : ByteReader) (a : Nat) (bs : List UInt8) : Decidable (BytesAt rd a bs) := by
  unfold BytesAt; infer_instance

/-- The bytes of a list of words, eight little-endian bytes each. -/
def wordBytes (ws : List Nat) : List UInt8 := ws.flatMap (leBytes 8)

@[simp] theorem wordBytes_length (ws : List Nat) : (wordBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordBytes] at *; omega

/-- `rd` holds the 64-bit word `w` at `a`. -/
def WordAt (rd : ByteReader) (a : Nat) (w : Nat) : Prop := BytesAt rd a (leBytes 8 w)

instance (rd : ByteReader) (a : Nat) (w : Nat) : Decidable (WordAt rd a w) :=
  inferInstanceAs (Decidable (BytesAt ..))

/-- `rd` holds the words `ws` from `a`. -/
def WordsAt (rd : ByteReader) (a : Nat) (ws : List Nat) : Prop := BytesAt rd a (wordBytes ws)

instance (rd : ByteReader) (a : Nat) (ws : List Nat) : Decidable (WordsAt rd a ws) :=
  inferInstanceAs (Decidable (BytesAt ..))

/-- The four bytes of a signed 32-bit `m_rc`, two's complement. -/
def rcBytes (rc : Int) : List UInt8 := leBytes 4 (rc % 2 ^ 32).toNat

/-- The four bytes of a signed 32-bit `int`, two's complement. -/
def i32Bytes (v : Int) : List UInt8 := leBytes 4 (v % 2 ^ 32).toNat

/-- The eight bytes of a header: `m_rc`, then the 32-bit unit of the
bit-fields, `m_cs_sz` in its low 16 bits, `m_other`, then `m_tag`
(`Layout`, *The header*). -/
def hdrBytes (h : ObjHdr) : List UInt8 :=
  rcBytes h.rc ++ leBytes 2 h.csSz ++ [UInt8.ofNat h.other, UInt8.ofNat h.tag]

/-- The published header offsets (`Layout.offRc` ...) are where `hdrBytes`
puts each field; the fixtures check `hdrBytes` against the runtime. -/
theorem hdrBytes_offsets (h : ObjHdr) :
    (hdrBytes h).length = Layout.hdrSize ∧
    (hdrBytes h).extract Layout.offRc (Layout.offRc + 4) = rcBytes h.rc ∧
    (hdrBytes h).extract Layout.offCsSz (Layout.offCsSz + 2) = leBytes 2 h.csSz ∧
    (hdrBytes h)[Layout.offOther]? = some (UInt8.ofNat h.other) ∧
    (hdrBytes h)[Layout.offTag]? = some (UInt8.ofNat h.tag) := by
  have h4 : (rcBytes h.rc).length = 4 := by simp [rcBytes]
  have h2 : (leBytes 2 h.csSz).length = 2 := leBytes_length 2 _
  simp only [hdrBytes, Layout.hdrSize, Layout.offRc, Layout.offCsSz, Layout.offOther, Layout.offTag]
  refine ⟨by simp [h4], ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.extract_eq_take_drop]; simp [h4]
  · rw [List.append_assoc, List.extract_eq_take_drop]; simp [h4, h2]
  · rw [List.append_assoc]; simp [h4, h2]
  · rw [List.append_assoc]; simp [h4, h2]

/-- The bytes of a body, from offset 8, as the runtime lays out each kind.
A string's bytes end with its NUL terminator. A big number's
`_mp_alloc`, `_mp_size` and `_mp_d`, not its limbs (`MpzLimbsAt`). A
closure's `m_fun`, `m_arity`, `m_num_fixed` and fixed arguments
(`lean_closure_object`, lean.h:251-257). Of an opaque body, only the
object slots are read, from offset 8 (a thunk's two, a ref's one, a
task's `m_value`), and for a task a null `m_imp`: a pending task's
implementation record holds references that are not modelled, so only
completed tasks are encoded. External objects are never encoded (their
data's references, `m_foreach`, are not modelled). -/
def BodyAt (rd : ByteReader) (a : Nat) : Obj → Prop
  | (_, .ctor objs scalars) =>
    WordsAt rd (a + Layout.ctorObjsOff) objs ∧
      BytesAt rd (a + Layout.ctorObjsOff + 8 * objs.length) scalars
  | (_, .array cap elems) =>
    WordAt rd (a + Layout.offSize) elems.length ∧ WordAt rd (a + Layout.offCapacity) cap ∧
      WordsAt rd (a + Layout.arrayDataOff) elems
  | (h, .sarray cap data) =>
    WordAt rd (a + Layout.offSize) (data.length / h.elemSize) ∧
      WordAt rd (a + Layout.offCapacity) cap ∧ BytesAt rd (a + Layout.sarrayDataOff) data
  | (_, .string cap length data) =>
    WordAt rd (a + Layout.offSize) (data.length + 1) ∧ WordAt rd (a + Layout.offCapacity) cap ∧
      WordAt rd (a + Layout.offLength) length ∧ BytesAt rd (a + Layout.stringDataOff) (data ++ [0])
  | (_, .mpz _ alloc d value) =>
    BytesAt rd (a + Layout.offMpzAlloc) (leBytes 4 alloc) ∧
      BytesAt rd (a + Layout.offMpzSize) (i32Bytes (mpzSize value)) ∧
      WordAt rd (a + Layout.offMpzD) d
  | (_, .closure fn arity fixed) =>
    WordAt rd (a + Layout.offFun) fn ∧ BytesAt rd (a + Layout.offArity) (leBytes 2 arity) ∧
      BytesAt rd (a + Layout.offNumFixed) (leBytes 2 fixed.length) ∧
      WordsAt rd (a + Layout.closureObjsOff) fixed
  | (_, .sealed .thunk _ fields) => WordsAt rd (a + 8) fields
  | (_, .sealed .ref _ fields) => WordsAt rd (a + 8) fields
  | (_, .sealed .task _ fields) => WordsAt rd (a + 8) fields ∧ WordAt rd (a + 16) 0
  | (_, .sealed .external _ _) => False

/-- The limbs of the big number `o` at `a` hold its magnitude: the
`|_mp_size|` limbs at `_mp_d`, little-endian words. Not part of
`Encodes`: for an object the runtime built they are in GMP's block,
runtime-private memory. That a big number's limbs hold the value its
heap object records is the trusted premise of its representation
(PLAN.md, the big-number row); the fixtures check it. -/
def MpzLimbsAt (rd : ByteReader) : Obj → Prop
  | (_, .mpz _ _ d value) => WordsAt rd d (limbsOf value.natAbs)
  | _ => True

instance (rd : ByteReader) (o : Obj) : Decidable (MpzLimbsAt rd o) := by
  obtain ⟨h, b⟩ := o
  cases b <;> (unfold MpzLimbsAt; infer_instance)

instance (rd : ByteReader) (a : Nat) (o : Obj) : Decidable (BodyAt rd a o) := by
  obtain ⟨h, b⟩ := o
  cases b with
  | sealed k _ _ => cases k <;> (unfold BodyAt; infer_instance)
  | _ => unfold BodyAt; infer_instance

/-- An address an object of extent `n` can have: nonzero, 8-aligned
(`LEAN_OBJECT_SIZE_DELTA`), and with the object inside the address
space. -/
def ObjAddrOK (a : Nat) (n : Nat) : Prop := a ≠ 0 ∧ a % 8 = 0 ∧ a + n ≤ addrSpace

instance (a : Nat) (n : Nat) : Decidable (ObjAddrOK a n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `rd` holds the object `o` at `a`. -/
def ObjAt (rd : ByteReader) (a : Nat) (o : Obj) : Prop :=
  ObjAddrOK a o.extent ∧ o.WF ∧ BytesAt rd a (hdrBytes o.1) ∧ BodyAt rd a o

instance (rd : ByteReader) (a : Nat) (o : Obj) : Decidable (ObjAt rd a o) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every reference in a body of `H` is to an object of `H`. -/
def LeanHeap.Closed (H : LeanHeap) : Prop :=
  ∀ a o, H a = some o → ∀ r ∈ o.2.refs, H.Live r

/-- Distinct objects of `H` do not overlap. -/
def LeanHeap.Disjoint (H : LeanHeap) : Prop :=
  ∀ a b oa ob, H a = some oa → H b = some ob → a ≠ b →
    a + oa.extent ≤ b ∨ b + ob.extent ≤ a

/-- The byte reader `rd` holds the heap `H`. -/
def Encodes (H : LeanHeap) (rd : ByteReader) : Prop :=
  (∀ a o, H a = some o → ObjAt rd a o) ∧ H.Closed ∧ H.Disjoint

/-- The empty heap is encoded by every reader: a scalar call needs no
heap. -/
theorem encodes_empty (rd : ByteReader) : Encodes .empty rd := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [LeanHeap.Closed, LeanHeap.Disjoint, LeanHeap.empty]

theorem Encodes.objAt {H : LeanHeap} {rd : ByteReader} (hE : Encodes H rd) {a : Nat} {o : Obj}
    (h : H a = some o) : ObjAt rd a o := hE.1 a o h

theorem BytesAt.append {rd : ByteReader} {a : Nat} {xs ys : List UInt8} :
    BytesAt rd a (xs ++ ys) ↔ BytesAt rd a xs ∧ BytesAt rd (a + xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (xs.length + i) (by simp; omega)
      simpa [Nat.add_assoc, List.getElem_append_right] using this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]; exact h1 i hlt
    · have := h2 (i - xs.length) (by simp at hi; omega)
      rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
      simpa [List.getElem_append_right (Nat.le_of_not_lt hlt)] using this

/-! ## Finite heaps

A heap given as a list of objects with distinct addresses, and a
decidable form of `Encodes` for it, proved equivalent. The fixture check
decides `Encodes` through this. -/

/-- The heap of the objects `l` (the first at each address). -/
def LeanHeap.ofList (l : List (Nat × Obj)) : LeanHeap := fun a => l.lookup a

theorem lookup_eq_some_iff {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup) {a : Nat} {o : Obj} :
    l.lookup a = some o ↔ (a, o) ∈ l := by
  induction l with
  | nil => simp [List.lookup]
  | cons p l ih =>
    obtain ⟨b, ob⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.lookup, List.mem_cons]
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro h; exact .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd ⟨(a, o), h, rfl⟩ hnd.1
    · have : (a == b) = false := by simpa using hab
      rw [this, ih hnd.2]
      simp [hab]

/-- `Encodes` of a finite heap, as checks over its list. -/
def EncodesList (l : List (Nat × Obj)) (rd : ByteReader) : Prop :=
  (∀ p ∈ l, ObjAt rd p.1 p.2) ∧
  (∀ p ∈ l, ∀ r ∈ p.2.2.refs, (l.lookup r).isSome) ∧
  (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → p.1 + p.2.extent ≤ q.1 ∨ q.1 + q.2.extent ≤ p.1)

instance (l : List (Nat × Obj)) (rd : ByteReader) : Decidable (EncodesList l rd) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem encodes_ofList_iff {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup) (rd : ByteReader) :
    Encodes (.ofList l) rd ↔ EncodesList l rd := by
  have hl := fun a o => lookup_eq_some_iff (l := l) hnd (a := a) (o := o)
  simp only [Encodes, EncodesList, LeanHeap.Closed, LeanHeap.Disjoint, LeanHeap.Live,
    LeanHeap.ofList, hl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun p hp => h1 _ _ hp, fun p hp => h2 _ _ hp,
      fun p hp q hq hne => h3 _ _ _ _ hp hq hne⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun a o h => h1 _ h, fun a o h => h2 _ h,
      fun a b oa ob ha hb hne => h3 _ ha _ hb hne⟩

end LeanFFI
