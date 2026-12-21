/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.Repr.IO
public import LeanObjectModel.CtorFields
public import LeanObjectModel.Ownership
meta import LeanObjectModelDerive

/-!
# `IO.Error`, and the reads of an `EIO` result

`IO.Error`'s representation is derived (`deriving LeanRepr`, the
handler of `derive/LeanObjectModelDerive.lean`), from the constructor
layouts the compiler persisted for `Init`'s `IO.Error`
(`getCtorLayout`). At v4.38.0-rc1 (`Init/System/IOError.lean`) it has
19 constructors, so its constructor index is the tag:
- `unexpectedEof` (index 17) has no fields: `lean_box(17)`;
- `userError msg` (index 18): one object field, the `String`;
- the other 17 carry an `osCode : UInt32` and a `details : String`, and
  some a filename (`String`, for `interrupted` and `noFileOrDirectory`;
  `Option String` for `alreadyExists`, `invalidArgument`,
  `permissionDenied`, `resourceExhausted`, `inappropriateType` and
  `noSuchThing`). The object fields come first, in declaration order
  (filename, then details), then the scalar area: the `UInt32` alone,
  at scalar offset 0, a 4-byte scalar area (`lean_alloc_ctor(cidx, 2,
  4)` for a constructor that declares a filename field, even when an
  `Option String` filename is `none`, which is then `lean_box(0)` in slot
  0; `lean_alloc_ctor(cidx, 1, 4)` for one that declares none).

`tests/LeanObjectModelTests/IOError.lean` checks those numbers against
the compiler's layouts, and the runtime fixtures (`scripts/fixtures.sh`,
`ioerr_*`) check the derived representation against `IO.Error` values
built by the runtime's own constructors (`lean_mk_io_user_error`, the
`lean_mk_io_error_*` exports of `Init`, `lean_decode_io_error`) and by
failing `IO` actions.

The derived declarations are `IO.Error.leanBoxed`, `IO.Error.leanDom`,
the `LeanRepr`, `LeanReprDec` and `LeanRepr.Local` instances, and the
generated lemmas (`IO.Error.leanTag_*`, `leanAddr_*`, `leanField_*`,
`leanMk_*`, `leanInv_*`, `leanFrame`).

Then, for any `EIO ε α` (`IO α` is `EIO IO.Error α`), the reads of a
result object through a view (`ValueAt`), in the style of the derived
lemmas: its tag byte, its extent, its field, and which constructor a tag
byte shows. With `IO.Error`'s instance, the field of an `IO α` error
result is `ValueAt` the thrown `IO.Error` (`ValueAt.estOut_error_field`
at `ε := IO.Error`, and from the C result `EIOResult.error_reads`), whose
reads are `IO.Error`'s derived lemmas.

There is no world field to read: at v4.38.0-rc1 the state is `void` and
has no slot (`LeanObjectModel.Repr.IO`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

deriving instance LeanRepr for IO.Error

/-! ## The reads of an `EIO` result -/

section EIO

variable {ε σ α : Type} [LeanRepr ε] [LeanRepr α] {view : ByteReader} {p : Nat}

/-- An `ok` result object is a constructor with tag 0, one object field
holding the value, and no scalar area. -/
theorem estOut_ok_boxed {H : LeanHeap} {a : α} {s : ST.Internal.Void σ} {w : Nat}
    (h : LeanRepr.boxed H (EST.Out.ok (ε := ε) a s) w) :
    CtorObjAt H w 0 1 0 fun objs _ => LeanRepr.boxed H a (objs.getD 0 0) := by
  obtain ⟨f, ⟨hp, hdr, hH, ht, ho⟩, hb⟩ := h
  exact ⟨hp, hdr, [f], [], hH, ht, ho, rfl, rfl, hb⟩

/-- An `error` result object is a constructor with tag 1, one object
field holding the thrown value, and no scalar area. -/
theorem estOut_error_boxed {H : LeanHeap} {e : ε} {s : ST.Internal.Void σ} {w : Nat}
    (h : LeanRepr.boxed H (EST.Out.error (α := α) e s) w) :
    CtorObjAt H w 1 1 0 fun objs _ => LeanRepr.boxed H e (objs.getD 0 0) := by
  obtain ⟨f, ⟨hp, hdr, hH, ht, ho⟩, hb⟩ := h
  exact ⟨hp, hdr, [f], [], hH, ht, ho, rfl, rfl, hb⟩

/-- The C result of an `EIO` entry point that returned `a`, seen through
a view that encodes its heap from the result: the result object is
`ValueAt` the `ok` outcome (whatever the erased state `s`). -/
theorem EIOResult.valueAt_ok {H : LeanHeap} {a : α} (h : EIOResult H (.ok a : Except ε α) (.obj p))
    (hV : EncodesView A H (· = p) view) (s : ST.Internal.Void σ) :
    p ⇝[A; view] (EST.Out.ok (ε := ε) a s) := by
  obtain ⟨w, hw, hr⟩ := h
  cases hw
  exact ⟨H, hV, hr⟩

/-- The C result of an `EIO` entry point that threw `e`: the result
object is `ValueAt` the `error` outcome. -/
theorem EIOResult.valueAt_error {H : LeanHeap} {e : ε}
    (h : EIOResult H (.error e : Except ε α) (.obj p)) (hV : EncodesView A H (· = p) view)
    (s : ST.Internal.Void σ) : p ⇝[A; view] (EST.Out.error (α := α) e s) := by
  obtain ⟨w, hw, hr⟩ := h
  cases hw
  exact ⟨H, hV, hr⟩

theorem ValueAt.estOut_ok_tag {a : α} {s : ST.Internal.Void σ}
    (h : p ⇝[A; view] (EST.Out.ok (ε := ε) a s)) : view (p + Layout.offTag) = some 0 :=
  h.ctor_tag fun _ => estOut_ok_boxed

theorem ValueAt.estOut_error_tag {e : ε} {s : ST.Internal.Void σ}
    (h : p ⇝[A; view] (EST.Out.error (α := α) e s)) : view (p + Layout.offTag) = some 1 :=
  h.ctor_tag fun _ => estOut_error_boxed

/-- The result object's extent, 16 bytes, fits. -/
theorem ValueAt.estOut_addr {o : EST.Out ε σ α} (h : p ⇝[A; view] o) : ObjAddrOK A p 16 := by
  cases o with
  | ok a s => exact h.ctor_addr fun _ => estOut_ok_boxed
  | error e s => exact h.ctor_addr fun _ => estOut_error_boxed

theorem ValueAt.estOut_not_scalar {o : EST.Out ε σ α} (h : p ⇝[A; view] o) : ¬ IsScalar p := by
  cases o with
  | ok a s => exact h.ctor_not_scalar fun _ => estOut_ok_boxed
  | error e s => exact h.ctor_not_scalar fun _ => estOut_error_boxed

/-- The value of an `ok` result: the word at `p + 8`
(`lean_io_result_get_value`). -/
theorem ValueAt.estOut_ok_field {a : α} {s : ST.Internal.Void σ}
    (h : p ⇝[A; view] (EST.Out.ok (ε := ε) a s)) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] a) :=
  h.ctor_field (fun _ => estOut_ok_boxed) (by decide) rfl

theorem ValueAt.estOut_ok_field_of_word {a : α} {s : ST.Internal.Void σ} {q : Nat}
    (h : p ⇝[A; view] (EST.Out.ok (ε := ε) a s)) (hw : WordAt view (p + 8) q) (hq : q < 2 ^ 64) :
    q ⇝[A; view] a :=
  h.ctor_field_of_word (fun _ => estOut_ok_boxed) (by decide) rfl hw hq

/-- The thrown value of an `error` result: the word at `p + 8`
(`lean_io_result_get_error`). For an `IO α` result, an `IO.Error`. -/
theorem ValueAt.estOut_error_field {e : ε} {s : ST.Internal.Void σ}
    (h : p ⇝[A; view] (EST.Out.error (α := α) e s)) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] e) :=
  h.ctor_field (fun _ => estOut_error_boxed) (by decide) rfl

theorem ValueAt.estOut_error_field_of_word {e : ε} {s : ST.Internal.Void σ} {q : Nat}
    (h : p ⇝[A; view] (EST.Out.error (α := α) e s)) (hw : WordAt view (p + 8) q)
    (hq : q < 2 ^ 64) : q ⇝[A; view] e :=
  h.ctor_field_of_word (fun _ => estOut_error_boxed) (by decide) rfl hw hq

/-- Tag byte 0 shows an `ok` result (`lean_io_result_is_ok`). -/
theorem ValueAt.estOut_inv_ok {o : EST.Out ε σ α} (h : p ⇝[A; view] o)
    (ht : view (p + Layout.offTag) = some 0) : ∃ a s, o = .ok a s := by
  cases o with
  | ok a s => exact ⟨a, s, rfl⟩
  | error e s => exact (h.ctor_tag_ne (fun _ => estOut_error_boxed) ht (by decide)).elim

/-- Tag byte 1 shows an `error` result (`lean_io_result_is_error`). -/
theorem ValueAt.estOut_inv_error {o : EST.Out ε σ α} (h : p ⇝[A; view] o)
    (ht : view (p + Layout.offTag) = some 1) : ∃ e s, o = .error e s := by
  cases o with
  | ok a s => exact (h.ctor_tag_ne (fun _ => estOut_ok_boxed) ht (by decide)).elim
  | error e s => exact ⟨e, s, rfl⟩

/-- The reads of an `EIO` entry point's error result, from its C result
`v`: a pointer `p`, its tag byte 1, and the word at `p + 8`, which is
`ValueAt` the thrown value (for `IO`, the `IO.Error`). -/
theorem EIOResult.error_reads {H : LeanHeap} {e : ε} {v : AbiVal}
    (h : EIOResult H (.error e : Except ε α) v) (hV : ∀ p, v = .obj p → EncodesView A H (· = p) view) :
    ∃ p, v = .obj p ∧ view (p + Layout.offTag) = some 1 ∧
      ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] e) := by
  obtain ⟨p, rfl, hr⟩ := h
  obtain ⟨s⟩ := (inferInstance : Nonempty (ST.Internal.Void IO.RealWorld))
  have hv := EIOResult.valueAt_error (α := α) ⟨p, rfl, hr⟩ (hV p rfl) s
  exact ⟨p, rfl, hv.estOut_error_tag, hv.estOut_error_field⟩

/-- The reads of an `EIO` entry point's `ok` result: tag byte 0, and the
word at `p + 8` `ValueAt` the returned value. -/
theorem EIOResult.ok_reads {H : LeanHeap} {a : α} {v : AbiVal}
    (h : EIOResult H (.ok a : Except ε α) v) (hV : ∀ p, v = .obj p → EncodesView A H (· = p) view) :
    ∃ p, v = .obj p ∧ view (p + Layout.offTag) = some 0 ∧
      ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] a) := by
  obtain ⟨p, rfl, hr⟩ := h
  obtain ⟨s⟩ := (inferInstance : Nonempty (ST.Internal.Void IO.RealWorld))
  have hv := EIOResult.valueAt_ok (ε := ε) ⟨p, rfl, hr⟩ (hV p rfl) s
  exact ⟨p, rfl, hv.estOut_ok_tag, hv.estOut_ok_field⟩

end EIO

end LeanObjectModel
