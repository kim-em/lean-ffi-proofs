/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import LeanObjectModel

/-!
# `IO.Error`'s derived representation, and the reads of an `IO` error result

- The compiler's persisted layouts of `IO.Error`'s constructors
  (`getCtorLayout`) are the ones stated here independently: the object
  fields first, in declaration order, then the `UInt32` at scalar offset
  0 of a 4-byte scalar area; `unexpectedEof` has no fields.
- The lowered IR of every `@[export lean_mk_io_*]` constructor function
  of `Init` (the ones the runtime's C calls, `lean_decode_io_error`
  included) allocates its constructor with that layout, returns it, and
  stores its `UInt32` parameter into it at that offset. The native C is
  emitted from the impure LCNF instead, which is not persisted;
  `scripts/fixtures.sh` checks that C, from the toolchain's own
  `Init/System/IOError.lean`, and the fixtures rely on it.

- The derived representation reads as that layout (`Iff.rfl`), and the
  generated lemmas are present with the expected statements.
- On concrete heaps, values represent what they should and not their
  neighbours; and an `IO` error result's field is `ValueAt` the thrown
  `IO.Error`.
-/

namespace LeanObjectModelIOErrorTests

open LeanObjectModel

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

/-! ## The layouts -/

/-- A field of a constructor layout, as stated here: an object field at
index `i`, or a `UInt32` at scalar offset `off`. -/
inductive F where
  | obj (i : Nat)
  | u32 (off : Nat)

/-- Each constructor: its index, object-field count, scalar-area size and
fields in declaration order. -/
def layouts : List (Lean.Name × Nat × Nat × Nat × List F) :=
  let file (n : Lean.Name) (c : Nat) := (n, c, 2, 4, [F.obj 0, .u32 0, .obj 1])
  let code (n : Lean.Name) (c : Nat) := (n, c, 1, 4, [F.u32 0, .obj 0])
  [file ``IO.Error.alreadyExists 0, code ``IO.Error.otherError 1, code ``IO.Error.resourceBusy 2,
   code ``IO.Error.resourceVanished 3, code ``IO.Error.unsupportedOperation 4,
   code ``IO.Error.hardwareFault 5, code ``IO.Error.unsatisfiedConstraints 6,
   code ``IO.Error.illegalOperation 7, code ``IO.Error.protocolError 8,
   code ``IO.Error.timeExpired 9, file ``IO.Error.interrupted 10,
   file ``IO.Error.noFileOrDirectory 11, file ``IO.Error.invalidArgument 12,
   file ``IO.Error.permissionDenied 13, file ``IO.Error.resourceExhausted 14,
   file ``IO.Error.inappropriateType 15, file ``IO.Error.noSuchThing 16,
   (``IO.Error.unexpectedEof, 17, 0, 0, []), (``IO.Error.userError, 18, 1, 0, [.obj 0])]

/-- `Init`'s `@[export]` constructor functions (`Init/System/IOError.lean`),
with the constructor each builds. -/
def exports : List (Lean.Name × String × Lean.Name) :=
  [(``IO.userError, "lean_mk_io_user_error", ``IO.Error.userError),
   (``IO.Error.mkAlreadyExistsFile, "lean_mk_io_error_already_exists_file", ``IO.Error.alreadyExists),
   (``IO.Error.mkEofError, "lean_mk_io_error_eof", ``IO.Error.unexpectedEof),
   (``IO.Error.mkInappropriateTypeFile, "lean_mk_io_error_inappropriate_type_file",
     ``IO.Error.inappropriateType),
   (``IO.Error.mkInterrupted, "lean_mk_io_error_interrupted", ``IO.Error.interrupted),
   (``IO.Error.mkInvalidArgumentFile, "lean_mk_io_error_invalid_argument_file",
     ``IO.Error.invalidArgument),
   (``IO.Error.mkNoFileOrDirectory, "lean_mk_io_error_no_file_or_directory",
     ``IO.Error.noFileOrDirectory),
   (``IO.Error.mkNoSuchThingFile, "lean_mk_io_error_no_such_thing_file", ``IO.Error.noSuchThing),
   (``IO.Error.mkPermissionDeniedFile, "lean_mk_io_error_permission_denied_file",
     ``IO.Error.permissionDenied),
   (``IO.Error.mkResourceExhaustedFile, "lean_mk_io_error_resource_exhausted_file",
     ``IO.Error.resourceExhausted),
   (``IO.Error.mkUnsupportedOperation, "lean_mk_io_error_unsupported_operation",
     ``IO.Error.unsupportedOperation),
   (``IO.Error.mkResourceExhausted, "lean_mk_io_error_resource_exhausted", ``IO.Error.resourceExhausted),
   (``IO.Error.mkAlreadyExists, "lean_mk_io_error_already_exists", ``IO.Error.alreadyExists),
   (``IO.Error.mkInappropriateType, "lean_mk_io_error_inappropriate_type", ``IO.Error.inappropriateType),
   (``IO.Error.mkNoSuchThing, "lean_mk_io_error_no_such_thing", ``IO.Error.noSuchThing),
   (``IO.Error.mkResourceVanished, "lean_mk_io_error_resource_vanished", ``IO.Error.resourceVanished),
   (``IO.Error.mkResourceBusy, "lean_mk_io_error_resource_busy", ``IO.Error.resourceBusy),
   (``IO.Error.mkInvalidArgument, "lean_mk_io_error_invalid_argument", ``IO.Error.invalidArgument),
   (``IO.Error.mkOtherError, "lean_mk_io_error_other_error", ``IO.Error.otherError),
   (``IO.Error.mkPermissionDenied, "lean_mk_io_error_permission_denied", ``IO.Error.permissionDenied),
   (``IO.Error.mkHardwareFault, "lean_mk_io_error_hardware_fault", ``IO.Error.hardwareFault),
   (``IO.Error.mkUnsatisfiedConstraints, "lean_mk_io_error_unsatisfied_constraints",
     ``IO.Error.unsatisfiedConstraints),
   (``IO.Error.mkIllegalOperation, "lean_mk_io_error_illegal_operation", ``IO.Error.illegalOperation),
   (``IO.Error.mkProtocolError, "lean_mk_io_error_protocol_error", ``IO.Error.protocolError),
   (``IO.Error.mkTimeExpired, "lean_mk_io_error_time_expired", ``IO.Error.timeExpired)]

/-- What `irWalk` collects from a straight-line IR body: the constructors it allocates
(with the variable each is bound to), its scalar stores (`sset x[i, off] :
ty := y`) and the variables it returns. -/
structure IRFacts where
  ctors : Array (Lean.IR.VarId × Lean.IR.CtorInfo) := #[]
  ssets : Array (Lean.IR.VarId × Nat × Nat × Lean.IR.VarId × Lean.IR.IRType) := #[]
  rets : Array Lean.IR.Arg := #[]
  /-- the body has a branch or a join point, which the walk does not follow -/
  branches : Bool := false

open Lean Compiler.LCNF in
/-- The facts of an IR body, to depth `fuel` (by fuel, not `partial`,
which the axiom check rejects as opaque). -/
def irWalk : Nat → IR.FnBody → IRFacts
  | 0, _ => {}
  | n + 1, .vdecl x _ (.ctor i _) b => let r := irWalk n b; { r with ctors := r.ctors.push (x, i) }
  | n + 1, .vdecl _ _ _ b | n + 1, .set _ _ _ b | n + 1, .setTag _ _ b | n + 1, .uset _ _ _ b
  | n + 1, .inc _ _ _ _ b | n + 1, .dec _ _ _ _ b | n + 1, .del _ b => irWalk n b
  | n + 1, .sset x i off y ty b =>
    let r := irWalk n b; { r with ssets := r.ssets.push (x, i, off, y, ty) }
  | _ + 1, .jdecl .. | _ + 1, .case .. => { branches := true }
  | _ + 1, .ret x => { rets := #[x] }
  | _ + 1, _ => {}

open Lean Compiler.LCNF in
run_meta do
  -- Every constructor is listed, once, at its index.
  let some (.inductInfo ii) := (← getEnv).find? ``IO.Error | throwError "no IO.Error"
  unless ii.ctors == layouts.map (·.1) do throwError "IO.Error's constructors are {ii.ctors}"
  if (← hasTrivialImpureStructure? ``IO.Error).isSome then throwError "IO.Error is trivial"
  for (c, cidx, size, ssize, fs) in layouts do
    let l ← getCtorLayout c
    unless l.ctorInfo.cidx == cidx && l.ctorInfo.size == size && l.ctorInfo.usize == 0 &&
        l.ctorInfo.ssize == ssize do
      throwError "{c}: cidx {l.ctorInfo.cidx}, {l.ctorInfo.size} object fields, \
        usize {l.ctorInfo.usize}, ssize {l.ctorInfo.ssize}"
    unless l.fieldInfo.size == fs.length do throwError "{c}: {l.fieldInfo.size} fields"
    for (fi, f) in l.fieldInfo.toList.zip fs do
      let ok ← match fi, f with
        | .object i _, .obj j => pure (i == j)
        | .scalar 4 off ty, .u32 off' => pure (off == off' && ty == mkConst ``UInt32)
        | _, _ => pure false
      unless ok do throwError "{c}: a field's layout is not the one stated"
  -- The runtime's constructor functions: exported under their C names,
  -- and, in their lowered IR, allocating exactly their constructor at its
  -- layout. (`lean -c` emits C from the impure LCNF, not from this IR, so
  -- `scripts/fixtures.sh` checks the emitted C of these functions too.)
  for (fn, sym, c) in exports do
    unless getExportNameFor? (← getEnv) fn == some (.mkSimple sym) do
      throwError "{fn} is not exported as {sym}"
    let some (.fdecl (xs := ps) (body := body) ..) := IR.findEnvDecl (← getEnv) fn
      | throwError "no IR body for {fn}"
    let r := irWalk 1000 body
    -- straight-line code, so every store and the return are on the one path
    if r.branches then throwError "{fn}: the IR branches"
    let some (_, cidx, size, ssize, fs) := layouts.find? (·.1 == c) | throwError "{c}"
    -- `some fn` or `none`: an `Option` besides
    let ctors := r.ctors.filter fun (_, i) => i.name != ``Option.some && i.name != ``Option.none
    -- (a constructor without fields too: `EmitC` emits it as `lean_box(cidx)`)
    let #[(x, i)] := ctors
      | throwError "{fn} allocates {ctors.map fun (_, i) => (i.name, i.cidx, i.size, i.usize, i.ssize)}"
    unless i.name == c && i.cidx == cidx && i.size == size && i.usize == 0 && i.ssize == ssize do
      throwError "{fn} allocates {(i.name, i.cidx, i.size, i.usize, i.ssize)}"
    -- and returns it
    unless r.rets == #[.var x] do throwError "{fn} does not return its constructor"
    -- the code parameter (the function's only `UInt32` one), stored into
    -- that object at the layout's slot and offset
    let codes := ps.filter (·.ty == .uint32)
    let wantS := fs.filterMap fun | .u32 off => some (size, off) | _ => none
    unless codes.size == wantS.length do throwError "{fn}: {codes.size} UInt32 parameters"
    unless r.ssets.map (fun (x', i, off, y, ty) => (x' == x && ty == .uint32 && y == codes[0]!.x, i, off)) ==
        (wantS.map fun (i, off) => (true, i, off)).toArray do
      throwError "{fn}: scalar stores {r.ssets.map fun (_, i, off, _, _) => (i, off)}"
  unless (exports.map (·.2.2)).eraseDups.length == layouts.length do
    throwError "the exported constructor functions do not cover every constructor"

/-! ## The derived representation, read -/

example (H : LeanHeap) (fn : Option String) (c : UInt32) (d : String) (w : Nat) :
    LeanRepr.boxed H (IO.Error.alreadyExists fn c d) w ↔
      CtorObjAt H w 0 2 4 fun objs sc => LeanRepr.boxed H fn (objs.getD 0 0) ∧
        LeanRepr.repr H c (scalarField .u32 sc 0) ∧ LeanRepr.boxed H d (objs.getD 1 0) := Iff.rfl
example (H : LeanHeap) (fn : String) (c : UInt32) (d : String) (w : Nat) :
    LeanRepr.boxed H (IO.Error.noFileOrDirectory fn c d) w ↔
      CtorObjAt H w 11 2 4 fun objs sc => LeanRepr.boxed H fn (objs.getD 0 0) ∧
        LeanRepr.repr H c (scalarField .u32 sc 0) ∧ LeanRepr.boxed H d (objs.getD 1 0) := Iff.rfl
example (H : LeanHeap) (c : UInt32) (d : String) (w : Nat) :
    LeanRepr.boxed H (IO.Error.otherError c d) w ↔
      CtorObjAt H w 1 1 4 fun objs sc =>
        LeanRepr.repr H c (scalarField .u32 sc 0) ∧ LeanRepr.boxed H d (objs.getD 0 0) := Iff.rfl
example (H : LeanHeap) (w : Nat) : LeanRepr.boxed H IO.Error.unexpectedEof w ↔ w = box 17 := Iff.rfl
example (H : LeanHeap) (m : String) (w : Nat) :
    LeanRepr.boxed H (IO.Error.userError m) w ↔
      CtorObjAt H w 18 1 0 fun objs _ => LeanRepr.boxed H m (objs.getD 0 0) := Iff.rfl
-- At an entry point's boundary, an object.
example (H : LeanHeap) (e : IO.Error) (v : AbiVal) :
    LeanRepr.repr H e v ↔ ∃ w, v = .obj w ∧ LeanRepr.boxed H e w := Iff.rfl
example : LeanReprDec IO.Error := inferInstance
example : LeanRepr.Local IO.Error := inferInstance

/-! ## The generated lemmas -/

section Lemmas
variable {view : ByteReader} {p q : Nat}

-- tags, extents, field reads and inversions
example {m : String} (h : p ⇝[A; view] IO.Error.userError m) : view (p + 7) = some (UInt8.ofNat 18) :=
  IO.Error.leanTag_userError h
example {m : String} (h : p ⇝[A; view] IO.Error.userError m) : ObjAddrOK A p 16 :=
  IO.Error.leanAddr_userError h
example {m : String} (h : p ⇝[A; view] IO.Error.userError m) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] m) :=
  IO.Error.leanField_userError_msg h
example {m : String} (h : p ⇝[A; view] IO.Error.userError m) (hw : WordAt view (p + 8) q)
    (hq : q < 2 ^ 64) : q ⇝[A; view] m :=
  IO.Error.leanField_userError_msg_of_word h hw hq
example {fn : Option String} {c : UInt32} {d : String} (h : p ⇝[A; view] IO.Error.alreadyExists fn c d) :
    ObjAddrOK A p 32 := IO.Error.leanAddr_alreadyExists h
example {fn : Option String} {c : UInt32} {d : String} (h : p ⇝[A; view] IO.Error.alreadyExists fn c d) :
    ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] fn) :=
  IO.Error.leanField_alreadyExists_filename h
example {fn : Option String} {c : UInt32} {d : String} (h : p ⇝[A; view] IO.Error.alreadyExists fn c d) :
    ∃ q, WordAt view (p + 16) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] d) :=
  IO.Error.leanField_alreadyExists_details h
-- the errno code: the four bytes after the two object fields
example {fn : Option String} {c : UInt32} {d : String} (h : p ⇝[A; view] IO.Error.alreadyExists fn c d) :
    ∃ bs, bs.length = 4 ∧ BytesAt view (p + 24) bs ∧
      ∃ H, LeanRepr.repr H c (ScalarKind.u32.abiVal (ofLeBytes bs)) :=
  IO.Error.leanField_alreadyExists_osCode h
example {c : UInt32} {d : String} (h : p ⇝[A; view] IO.Error.otherError c d) :
    ∃ bs, bs.length = 4 ∧ BytesAt view (p + 16) bs ∧
      ∃ H, LeanRepr.repr H c (ScalarKind.u32.abiVal (ofLeBytes bs)) :=
  IO.Error.leanField_otherError_osCode h
example {c : UInt32} {d : String} (h : p ⇝[A; view] IO.Error.otherError c d) {bs : List UInt8}
    (hb : BytesAt view (p + 16) bs) (hl : bs.length = 4) :
    ∃ H, LeanRepr.repr H c (ScalarKind.u32.abiVal (ofLeBytes bs)) :=
  IO.Error.leanField_otherError_osCode_of_bytes h hb hl
example {fn : String} {c : UInt32} {d : String} (h : p ⇝[A; view] IO.Error.noFileOrDirectory fn c d) :
    view (p + 7) = some (UInt8.ofNat 11) := IO.Error.leanTag_noFileOrDirectory h
-- which constructor the word shows
example {e : IO.Error} (h : p ⇝[A; view] e) (hs : ¬ IsScalar p) (ht : view (p + 7) = some 18) :
    ∃ m, e = IO.Error.userError m := IO.Error.leanInv_userError h hs ht
example {e : IO.Error} (h : p ⇝[A; view] e) (hs : ¬ IsScalar p) (ht : view (p + 7) = some 11) :
    ∃ fn c d, e = IO.Error.noFileOrDirectory fn c d := IO.Error.leanInv_noFileOrDirectory h hs ht
example {e : IO.Error} (h : p ⇝[A; view] e) (hp : p = box 17) : e = IO.Error.unexpectedEof :=
  IO.Error.leanInv_unexpectedEof h hp
-- construction and locality
example {H : LeanHeap} {w q0 : Nat} {hdr : ObjHdr} {m : String} (hp : IsObjPtr w)
    (hH : H w = some (hdr, .ctor [q0] [])) (ht : hdr.tag = 18) (ho : hdr.other = 1)
    (hm : LeanRepr.boxed H m q0) : LeanRepr.boxed H (IO.Error.userError m) w :=
  IO.Error.leanMk_userError hp hH ht ho rfl hm
example {H H' : LeanHeap} (e : IO.Error) (w : Nat) (hs : ∀ a, Footprint H w a → SameShape H H' a)
    (h : LeanRepr.boxed H e w) : LeanRepr.boxed H' e w := IO.Error.leanFrame e w hs h

/-! ### An `IO` error result's payload -/

/-- From the C result of an `IO α` entry point that threw `e`: the
result's tag byte is 1 and its field is `ValueAt` the `IO.Error`. -/
example {α : Type} [LeanRepr α] {H : LeanHeap} {e : IO.Error} {v : AbiVal}
    (h : EIOResult H (.error e : Except IO.Error α) v)
    (hV : ∀ p, v = .obj p → EncodesView A H (· = p) view) :
    ∃ p, v = .obj p ∧ view (p + 7) = some 1 ∧
      ∃ q, WordAt view (p + 8) q ∧ q < 2 ^ 64 ∧ (q ⇝[A; view] e) :=
  EIOResult.error_reads h hV

/-- And, when that error is a `userError m`, down to the message's
string object: the error object's tag byte 18 and its field. -/
example {α : Type} [LeanRepr α] {H : LeanHeap} {m : String} {p : Nat}
    (h : EIOResult H (.error (IO.userError m) : Except IO.Error α) (.obj p))
    (hV : EncodesView A H (· = p) view) :
    ∃ q, WordAt view (p + 8) q ∧ view (q + 7) = some (UInt8.ofNat 18) ∧
      ∃ r, WordAt view (q + 8) r ∧ (r ⇝[A; view] m) := by
  obtain ⟨_, hp, -, q, hq, -, he⟩ := EIOResult.error_reads h fun _ e => by cases e; exact hV
  cases hp
  obtain ⟨r, hr, -, hm⟩ := IO.Error.leanField_userError_msg he
  exact ⟨q, hq, IO.Error.leanTag_userError he, r, hr, hm⟩

/-- Conversely, a result object whose tag byte is 1 is an error, and a
thrown `IO.Error` whose tag byte is 18 is a `userError`. -/
example {α : Type} {o : EST.Out IO.Error IO.RealWorld α} [LeanRepr α] (h : p ⇝[A; view] o)
    (ht : view (p + 7) = some 1) : ∃ e s, o = .error e s :=
  h.estOut_inv_error ht

end Lemmas

/-! ## Concrete heaps -/

/-- `userError "e"` at `0x40`, the string `"e"` at `0xc0`;
`noFileOrDirectory "e" 2 "e"` at `0x80`; `alreadyExists none 17 "e"` at
`0x100`; an `IO` error result holding `0x40` at `0x140`; `otherError 5000
"e"` at `0x180`. -/
def heap : List (Nat × Obj) :=
  [(0x40, (⟨1, 16, 1, 18⟩, .ctor [0xc0] [])),
   (0x80, (⟨1, 32, 2, 11⟩, .ctor [0xc0, 0xc0] [2, 0, 0, 0])),
   (0xc0, (⟨1, 0, 0, Layout.tagString⟩, .string 2 1 [101])),
   (0x100, (⟨1, 32, 2, 0⟩, .ctor [box 0, 0xc0] [17, 0, 0, 0])),
   (0x140, (⟨1, 16, 1, 1⟩, .ctor [0x40] [])),
   (0x180, (⟨1, 24, 1, 1⟩, .ctor [0xc0] [0x88, 0x13, 0, 0]))]

abbrev H : LeanHeap := .ofList heap

example : LeanRepr.boxed H (IO.userError "e") 0x40 := by decide
example : LeanRepr.boxed H (IO.Error.noFileOrDirectory "e" 2 "e") 0x80 := by decide
example : LeanRepr.boxed H (IO.Error.alreadyExists none 17 "e") 0x100 := by decide
example : LeanRepr.boxed H (IO.Error.otherError 5000 "e") 0x180 := by decide
example : LeanRepr.boxed H IO.Error.unexpectedEof (box 17) := by decide
example : EIOResult H (.error (IO.userError "e") : Except IO.Error Nat) (.obj 0x140) := by decide
example : IOResultError H (.obj 0x140) := by decide
-- not a neighbour: another message, code, filename or constructor
example : ¬ LeanRepr.boxed H (IO.userError "f") 0x40 := by decide
example : ¬ LeanRepr.boxed H (IO.Error.noFileOrDirectory "e" 3 "e") 0x80 := by decide
example : ¬ LeanRepr.boxed H (IO.Error.noFileOrDirectory "f" 2 "e") 0x80 := by decide
example : ¬ LeanRepr.boxed H (IO.Error.interrupted "e" 2 "e") 0x80 := by decide
example : ¬ LeanRepr.boxed H (IO.Error.alreadyExists (some "e") 17 "e") 0x100 := by decide
example : ¬ LeanRepr.boxed H (IO.Error.invalidArgument none 17 "e") 0x100 := by decide
example : ¬ LeanRepr.boxed H (IO.Error.otherError 5001 "e") 0x180 := by decide
example : ¬ LeanRepr.boxed H (IO.Error.resourceBusy 5000 "e") 0x180 := by decide
example : ¬ LeanRepr.boxed H IO.Error.unexpectedEof (box 18) := by decide
example : ¬ LeanRepr.boxed H (IO.userError "e") (box 17) := by decide
example : ¬ EIOResult H (.error (IO.userError "f") : Except IO.Error Nat) (.obj 0x140) := by decide
example : ¬ EIOResult H (.ok 0 : Except IO.Error Nat) (.obj 0x140) := by decide

theorem heap_encoded : ∃ rd, Encodes A H rd := (encodes_ofList_exists (A := A) (by decide)).mpr (by decide)

/-- Non-vacuity: an encoded heap in which an `IO` error result holds a
`userError`, and the errno-carrying constructors are represented. -/
theorem nonvacuous :
    (∃ rd, Encodes A H rd) ∧
      EIOResult H (.error (IO.userError "e") : Except IO.Error Nat) (.obj 0x140) ∧
      LeanRepr.boxed H (IO.Error.noFileOrDirectory "e" 2 "e") 0x80 ∧
      LeanRepr.boxed H (IO.Error.alreadyExists none 17 "e") 0x100 :=
  ⟨heap_encoded, by decide, by decide, by decide⟩

end LeanObjectModelIOErrorTests
