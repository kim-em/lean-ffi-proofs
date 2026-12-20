/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# The contract check (PLAN.md, *Testing*)

`contractcheck OUT` reads the output of `core/fixtures/contracts.c` and
checks each runtime call against the model: counts against `incRefN`,
`decRef` and `decRefCold`, `lean_alloc_ctor`'s header and padding word against
`AllocCtor`, and `m_cs_sz` against `AllocSmallObjectCore` and
`AllocObject`; deletions against `Deletion` and the free sizes of
`FreeObject`; and copies against `CopySarray`, `CopyString`,
`CopyExpandArray` and the `ensure_exclusive` contracts; and the
big-number calls (milestone 5) against `BigResult` (`NatResultFrom`,
`IntResultFrom`) and the comparisons of `LeanObjectModel.BigNum`.
-/

open LeanObjectModel

def hexVal (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def hexBytes (s : String) : Option (List UInt8) :=
  if s.length % 2 != 0 then none else
  (List.range (s.length / 2)).mapM fun i =>
    (hexVal ((s.drop (2 * i)).take 2).toString).map UInt8.ofNat

/-! ## Graphs, deletions and copies -/

/-- The model address of node `i` of a record. -/
def nodeAddr (i : Nat) : Nat := 4096 * (i + 1)

/-- A field: `nI` node `I`, `sW` the tagged scalar `W`. -/
def parseField (s : String) : Option Nat :=
  if s.startsWith "n" then (s.drop 1).toString.toNat?.map nodeAddr
  else if s.startsWith "s" then hexVal (s.drop 1).toString
  else none

/-- The object a fixture builds for a node (contracts.c, `mk`): a
constructor of tag 0 with its fields, an array, a byte array holding
`abc` (up to its capacity), or the string `hi`. -/
def nodeObj (kind : String) (rc : Int) (cap : Nat) (fs : List Nat) : Option Obj :=
  match kind with
  | "c" => some (⟨rc, 0, fs.length, 0⟩, .ctor fs [])
  | "a" => some (⟨rc, 0, 0, Layout.tagArray⟩, .array cap fs)
  | "s" => some (⟨rc, 0, 1, Layout.tagScalarArray⟩, .sarray cap ([97, 98, 99].take cap))
  | "t" => some (⟨rc, 0, 0, Layout.tagString⟩, .string cap 2 [104, 105])
  | _ => none

def parseNode (s : String) : Option Obj :=
  match s.splitOn "." with
  | k :: rc :: cap :: fs => do
    let rc ← rc.toInt?
    let cap ← hexVal cap
    let fs ← fs.mapM parseField
    nodeObj k rc cap fs
  | _ => none

/-- A `-`-or-`,`-separated list. -/
def parseList {α : Type} (s : String) (f : String → Option α) : Option (List α) :=
  if s == "-" then some [] else (s.splitOn ",").mapM f

/-- A free: the node and the size passed to `mi_free_size` (`none` for
`mi_free`). -/
def parseFree (s : String) : Option (Nat × Option Nat) :=
  match s.splitOn "." with
  | [i, "-"] => i.toNat?.map (·, none)
  | [i, sz] => do pure (← i.toNat?, some (← hexVal sz))
  | _ => none

/-- How the runtime frees an object's block (`FreeObject`, `MiFree`):
`lean_free_small_object` (`mi_free`, no size) for a constructor, else
`lean_dealloc` with the extent. -/
def freeSize (o : Obj) : Option Nat :=
  match o.2 with
  | .ctor .. => none
  | _ => some o.extent

/-- Check a `del` record against `DropBy`: when the count primitive frees
the root, the logged frees `F` must satisfy each field of `Deletion`
(`lifo` by running `delLoop` itself)
(the heap after is the logged counts of the other nodes) and each block
must be freed with the size `FreeObject` gives; otherwise nothing is
freed and the root's count is the primitive's. -/
def checkDel (call : String) (nodes : List Obj) (frees : List (Nat × Option Nat))
    (after : List (Nat × Int)) : Option String := Id.run do
  let H := LeanHeap.ofList ((List.range nodes.length).zip nodes |>.map fun (i, o) => (nodeAddr i, o))
  let a := nodeAddr 0
  let some root := nodes.head? | return some "del: no nodes"
  let f := if call == "cold" then decRefCold else decRef
  if call == "cold" && !(root.1.rc == 1 || root.1.rc < 0) then
    return some "del cold: outside DecRefColdPre"
  let F := frees.map fun p => nodeAddr p.1
  let rcAfter (i : Nat) : Option Int := (after.find? (·.1 == i)).map (·.2)
  match f root.1.rc with
  | some rc' =>
    if !frees.isEmpty then return some "del: frees where the count survives"
    if rcAfter 0 != some rc' then return some s!"del: root count {rcAfter 0}, model {rc'}"
    return none
  | none =>
  unless F.Nodup do return some "del: a block freed twice"
  unless F.head? == some a do return some "del: the first free is not the root"
  -- the worklist's order (`Deletion.lifo`): `delLoop` runs once per free
  let cnt₀ : Nat → Int := fun c => ((H c).map (·.1.rc)).getD 0
  unless delLoop H (nodes.length + 1) cnt₀ a [] == some F do
    return some s!"del: freed in the order {frees.map (·.1)}, the worklist's is {(delLoop H (nodes.length + 1) cnt₀ a []).map (·.map fun c => c / 4096 - 1)}"
  for i in List.range F.length do
    let c := F[i]!
    let some o := H c | return some s!"del: freed a block that is not a node"
    unless decN o.1.rc (edgesFrom H (F.take i) c + if c = a then 1 else 0) == none do
      return some s!"del: node {c / 4096 - 1} freed before its drops exhaust its count"
  for (i, sz) in frees do
    let some o := nodes[i]? | return some "del: bad node"
    unless sz == freeSize o do return some s!"del: node {i} freed with size {sz}, model {freeSize o}"
  for i in List.range nodes.length do
    let c := nodeAddr i
    let o := nodes[i]!
    if F.contains c then
      if (rcAfter i).isSome then return some s!"del: node {i} freed and counted"
    else
      match decN o.1.rc (edgesFrom H F c), rcAfter i with
      | some rc', some r => unless rc' == r do return some s!"del: node {i} count {r}, model {rc'}"
      | none, _ => return some s!"del: node {i} survives, but its drops exhaust its count"
      | some rc', none => return some s!"del: node {i} has no count, model {rc'}"
  return none

/-- The bytes `s` at `base`, then `extra`. -/
def readerAt (base : Nat) (bs : List UInt8) : ByteReader := fun x =>
  if base ≤ x then bs[x - base]? else none

/-- Check the argument's fate after a copy: the drop `lean_dec` of a
count `rc` (`DecRef`): freed with its size, or its new count. -/
def checkDrop (what : String) (o : Obj) (frees inrc : String) : Option String :=
  match decRef o.1.rc with
  | some rc' => if frees == "-" && inrc == toString rc' then none
    else some s!"{what}: argument {inrc} {frees}, model count {rc'}"
  | none =>
    let sz := match freeSize o with | some n => String.ofList (Nat.toDigits 16 n) | none => "-"
    if inrc == "F" && frees == s!"0.{sz}" then none
    else some s!"{what}: argument {inrc} {frees}, model freed with size {sz}"

/-- Check a copy's argument bytes: `before`, its bytes before the call,
must be `ObjAt` of the argument's object; when the argument survives
beside a new result, `after`, its bytes after the call, must be the same
apart from `m_rc` (the first four bytes) and `ObjAt` of the object at its
new count `inrc`; otherwise `after` is `-`. The reader reads nothing but
the bytes recorded (an array's element words included). -/
def checkSource (what : String) (inp : Obj) (fresh inrc before after : String) :
    Option String := Id.run do
  if before.contains '?' || after.contains '?' then
    return some s!"{what}: an unrecognized pointer in the argument's elements"
  let some bb := hexBytes before | return some s!"{what}: bad argument bytes"
  unless decide (ObjAt (readerAt 4096 bb) 4096 inp) do
    return some s!"{what}: the argument is not ObjAt its bytes before the call"
  let survives := inrc != "F" && fresh == "new"
  if after == "-" then
    return if survives then some s!"{what}: the surviving argument's bytes are missing" else none
  unless survives do return some s!"{what}: argument bytes after the call, but it did not survive"
  let some ab := hexBytes after | return some s!"{what}: bad argument bytes"
  let some r := inrc.toInt? | return some s!"{what}: bad count {inrc}"
  unless ab.length == bb.length && ab.drop 4 == bb.drop 4 do
    return some s!"{what}: the surviving argument changed apart from m_rc"
  unless decide (ObjAt (readerAt 4096 ab) 4096 ({ inp.1 with rc := r }, inp.2)) do
    return some s!"{what}: the surviving argument is not ObjAt its bytes at count {r}"
  return none

/-- The capacity a copy call uses: the argument `cap` of
`lean_copy_*_nonlinear` (CALL c), or, for `ensure_exclusive` (e), the
source's own capacity, as `SarrayEnsureExclusive`, `StringEnsureExclusive`
and `ArrayEnsureExclusive` say (whatever the record reports). -/
def copyCap (call : String) (cap0 cap : Nat) : Nat := if call == "e" then cap0 else cap

/-- A byte-array or string copy record, against the contracts: when
`ensure_exclusive` meets an exclusive argument (`rc = 1`), the result is
the argument, holding what was built (`ObjAt` of the argument's object),
with nothing freed; otherwise the result is new, `ObjAt` of the copy
object at the contract's capacity, and the argument is dropped as
`DecRef` says. The argument's bytes are checked by `checkSource`. -/
def checkCopy (k call : String) (rc : Int) (other cap0 sz cap : Nat)
    (fresh res frees inrc before after : String) : Option String := Id.run do
  let what := s!"copy {k} {call} {rc}"
  let cap := copyCap call cap0 cap
  let (inp, out) : Obj × Obj :=
    if k == "s" then
      let h : ObjHdr := ⟨rc, 0, other, Layout.tagScalarArray⟩
      let data := (List.range sz).map fun i => UInt8.ofNat (37 * i + 5)
      ((h, .sarray cap0 data), copySarrayObj h cap data)
    else
      let h : ObjHdr := ⟨rc, 0, other, Layout.tagString⟩
      let data := (List.range (sz - 1)).map fun i => UInt8.ofNat (97 + i)
      ((h, .string cap0 (sz - 1) data), copyStringObj h cap (sz - 1) data)
  if let some e := checkSource what inp fresh inrc before after then return some e
  let some bs := hexBytes res | return some s!"{what}: bad bytes"
  let rd := readerAt 4096 bs
  if call == "e" && rc == 1 then
    unless fresh == "same" && frees == "-" && inrc == "1" do
      return some s!"{what}: exclusive, but {fresh} {frees} {inrc}"
    unless decide (ObjAt rd 4096 inp) do return some s!"{what}: the argument changed"
    return none
  unless fresh == "new" do return some s!"{what}: not copied"
  unless decide (ObjAt rd 4096 out) do
    return some s!"{what}: the copy is not ObjAt its bytes: {repr out}"
  checkDrop what inp frees inrc

/-- An array copy record, against `CopyExpandArray` and
`ArrayEnsureExclusive`: the element counts observed must be exactly
those of the distinct object elements; the result's header, sizes and
elements are `ObjAt` of the argument (exclusive `ensure_exclusive`,
unchanged) or of the copy at the contract's capacity; an exclusive
argument's elements move and its block is freed with its extent,
otherwise each element gets one increment per occurrence and the
argument is dropped; when that drop frees it (a multi-threaded count of
one), its deletion then drops each element once per occurrence. The
argument's bytes are checked by `checkSource`. The recorded bytes hold
every element word, a node's address written as `nodeAddr` of its
number, and are read as they are: nothing is filled in. An element
count `none` is a freed element. -/
def checkCArray (call : String) (rc : Int) (other cap0 : Nat) (exp : Bool) (elems : List Nat)
    (fresh res same frees inrc : String) (ercs : List (Nat × Int × Option Int)) (before after : String) :
    Option String := Id.run do
  let what := s!"carray {call} {rc}"
  let h : ObjHdr := ⟨rc, 0, other, Layout.tagArray⟩
  let inp : Obj := (h, .array cap0 elems)
  let objIds := ((elems.filter fun w => !decide (IsScalar w)).map fun w => w / 4096 - 1).eraseDups
  unless objIds.mergeSort (· ≤ ·) == (ercs.map (·.1)).mergeSort (· ≤ ·) do
    return some s!"{what}: counts observed for {ercs.map (·.1)}, object elements {objIds}"
  let unchanged := ercs.all fun (_, b, a) => some b == a
  if let some e := checkSource what inp fresh inrc before after then return some e
  if res.contains '?' then return some s!"{what}: an unrecognized pointer in the result's elements"
  let some bs := hexBytes res | return some s!"{what}: bad bytes"
  unless same == "1" do return some s!"{what}: the result's elements are not the argument's"
  let rd := readerAt 4096 bs
  if call == "e" && rc == 1 then
    unless fresh == "same" && frees == "-" && inrc == "1" && unchanged do
      return some s!"{what}: exclusive, but {fresh} {frees} {inrc}"
    unless decide (ObjAt rd 4096 inp) do return some s!"{what}: the argument changed"
    return none
  unless fresh == "new" do return some s!"{what}: not copied"
  let out := copyArrayObj h (expandCap cap0 (call == "c" && exp)) elems
  unless decide (ObjAt rd 4096 out) do
    return some s!"{what}: the copy is not ObjAt its bytes: {repr out}"
  if rc == 1 then
    -- the elements' references move to the copy; `a`'s block is freed
    let sz := String.ofList (Nat.toDigits 16 inp.extent)
    return if frees == s!"0.{sz}" && inrc == "F" && unchanged then none
      else some s!"{what}: exclusive argument {inrc} {frees}"
  for (i, b, a) in ercs do
    let k := elems.count (nodeAddr i)
    let model := if (decRef rc).isNone then decN (incIter b k) k else some (incIter b k)
    unless a == model do
      return some s!"{what}: element {i} count {a}, model {model}"
  checkDrop what inp frees inrc

/-- The operands' `I.ADDR.EXTENT.RC.RC'` records. -/
def parseOps (ops : String) : Option (List (Nat × Nat × Nat × Int × Int)) :=
  if ops == "-" then some [] else (ops.splitOn ",").mapM fun o =>
    match o.splitOn "." with
    | [i, d, e, rb, ra] => do pure (← i.toNat?, ← hexVal d, ← hexVal e, ← rb.toInt?, ← ra.toInt?)
    | _ => none

/-- Check an operand's count after a call against the temporary
references' model (`LeanObjectModel.BigNum`, *Temporary references*): a
`TempSafeRc` count is unchanged, or incremented once for the operand
returned as the result (`kept`); outside the domain only what any
`TempWord` allows of a thread-shared count: increments applied, drops
of the sticky-drop band skipped, so the count moves down, never past
`LEAN_RC_STICKY`. -/
def checkOpRc (what : String) (kept : Bool) (op : Nat × Nat × Nat × Int × Int) : Option String :=
  let (j, _, _, rb, ra) := op
  if decide (TempSafeRc rb) then
    let model := if kept then incIter rb 1 else rb
    if ra == model then none else some s!"{what}: operand {j}'s count {rb} became {ra}, model {model}"
  else if rb < 0 && Layout.rcSticky ≤ ra && ra ≤ rb then none
  else some s!"{what}: operand {j}'s count {rb} outside the domain became {ra}"

/-- Check a returned number word against `BigResult`'s return: for a
small value, `lean_box` of it (`small`, `boxOf`); else a big number at
`ADDR` whose bytes are `ObjAt` a `ByteArray` holding `bytes`
(`IsBigNum`). A fresh one (`NewBig`) is `bigObj` (count 1, `m_cs_sz` 0,
element size 1) at a block apart from the big operands; a shared one
(`SharedBig`, only when `mayShare`) is the first operand, its count the
operand's after the call. When `mustShare` (a zero divisor of
`lean_nat_big_mod`) the result must be the first operand. The operands'
counts are checked by `checkOpRc`, whatever the result. -/
def checkNumRes (what : String) (small : Bool) (boxOf : Nat) (bytes : List UInt8) (mayShare : Bool)
    (mustShare : Bool) (res : String) (opl : List (Nat × Nat × Nat × Int × Int)) : Option String :=
  if small then
    if res == s!"s{String.ofList (Nat.toDigits 16 boxOf)}" then
      (opl.filterMap (checkOpRc what false)).head?
    else some s!"{what}: expected the box {boxOf}, got {res}"
  else match (res.drop 1).toString.splitOn ":", res.startsWith "m" with
    | [a, bs, kind], true => Id.run do
      let (some a, some bs) := (hexVal a, hexBytes bs) | return some s!"{what}: bad result {res}"
      if bs.length < 24 then return some s!"{what}: {bs.length} bytes"
      let le (off n : Nat) := ofLeBytes ((bs.drop off).take n)
      let rc32 := le 0 4
      let rc : Int := if rc32 < 2 ^ 31 then rc32 else (rc32 : Int) - 2 ^ 32
      let hdr : ObjHdr := ⟨rc, le 4 2, le 6 1, le 7 1⟩
      let cap := le 16 8
      let o : Obj := (hdr, .sarray cap (bs.drop 24))
      unless decide (ObjAt (readerAt a bs) a o) do
        return some s!"{what}: the result is not ObjAt its bytes: {repr o}"
      unless decide (IsBigNum (LeanHeap.ofList [(a, o)]) a bytes) do
        return some s!"{what}: the result does not hold {bytes}"
      if kind == "new" then
        unless hdr.other % Layout.linearMarkMask == 1 &&
            decide (ObjAt (readerAt a bs) a (bigObj hdr.other cap bytes)) do
          return some s!"{what}: a fresh result is not the contract's object: {repr hdr}"
        for (_, d, e, _, _) in opl do
          unless a + o.extent ≤ d || d + e ≤ a do
            return some s!"{what}: the fresh result at {a} overlaps an operand at {d}"
        if let some e := (opl.filterMap (checkOpRc what false)).head? then return some e
        -- last, so that a self-test reaching it has passed every other check
        if mustShare then return some s!"{what}: a fresh result where the contract returns operand 0"
        return none
      unless mayShare && kind == "a0" do return some s!"{what}: the result is operand {kind}"
      let some (_, d, _, _, ra) := opl.find? (·.1 == 0) | return some s!"{what}: no operand 0"
      unless d == a && rc == ra do
        return some s!"{what}: the shared result's count {rc}, the operand's {ra}"
      return (opl.filterMap fun op => checkOpRc what (op.1 == 0) op).head?
    | _, _ => some s!"{what}: expected a big number, got {res}"

/-- Check a `num` record: the result against the contract, every big
operand's count, and, where the contract allocates nothing (the `Nat`
comparisons, a zero divisor of `lean_nat_big_div` and
`lean_nat_big_mod`, a small conversion), that the call freed nothing:
a temporary would be freed before the call returns. -/
def checkNum (t op x y res ops frees : String) : Option String :=
  let what := s!"num {t} {op} {x} {y}"
  match parseOps ops, frees.toNat? with
  | none, _ | _, none => some s!"{what}: bad operands {ops} or frees {frees}"
  | some opl, some nfree =>
  -- exactly the big operands are recorded, in order (none for a
  -- conversion from a machine integer)
  let conv := op == "u64" || op == "usize" || op == "i64"
  let bigs : List Nat := if conv then [] else
    (if t == "n" then [x.toNat?.any (fun v => !decide (SmallNat v)), y != "-" && y.toNat?.any (fun v => !decide (SmallNat v))]
     else [x.toInt?.any (fun v => !decide (SmallInt v)), y != "-" && y.toInt?.any (fun v => !decide (SmallInt v))]
    ).zipIdx.filterMap fun (b, i) => if b then some i else none
  if opl.map (·.1) != bigs then some s!"{what}: operands {opl.map (·.1)} recorded, expected {bigs}" else
  let noAlloc := if nfree == 0 then none else some s!"{what}: {nfree} frees, expected none"
  let bool (b : Bool) := if res == s!"b{if b then 1 else 0}" then (opl.filterMap (checkOpRc what false)).head?
    else some s!"{what}: returned {res}, expected {b}"
  let both (a b : Option String) := a <|> b
  if t == "n" then
    match x.toNat?, (if y == "-" then some 0 else y.toNat?) with
    | some a, some b =>
      let nat (n : Nat) (share := false) (must := false) :=
        checkNumRes what (decide (SmallNat n)) (box n) (bigNatBytes n) share must res opl
      match op with
      | "add" | "badd" => nat (a + b)
      | "sub" | "bsub" => nat (a - b)
      | "mul" | "bmul" => nat (a * b)
      | "div" | "bdiv" => both (nat (a / b)) (if b == 0 then noAlloc else none)
      | "mod" | "bmod" =>
        both (nat (a % b) (share := true) (must := b == 0 && !(decide (SmallNat a))))
          (if b == 0 then noAlloc else none)
      | "u64" | "usize" => both (nat a) (if decide (SmallNat a) then noAlloc else none)
      | "eq" | "beq" => both (bool (decide (a = b))) noAlloc
      | "lt" | "blt" => both (bool (decide (a < b))) noAlloc
      | "le" | "ble" => both (bool (decide (a ≤ b))) noAlloc
      | _ => some s!"{what}: unknown operation"
    | _, _ => some s!"{what}: bad arguments"
  else
    match x.toInt?, (if y == "-" then some 0 else y.toInt?) with
    | some a, some b =>
      let int (i : Int) (share := false) :=
        checkNumRes what (decide (SmallInt i)) (box (i % 2 ^ 32).toNat) (bigIntBytes i) share false
          res opl
      match op with
      | "add" | "badd" => int (a + b)
      | "sub" | "bsub" => int (a - b)
      | "mul" | "bmul" => int (a * b)
      | "div" | "bdiv" => int (a.tdiv b)
      | "mod" | "bmod" => int (a.tmod b) (share := true)
      | "ediv" | "bediv" => int (a / b)
      | "emod" | "bemod" => int (a % b) (share := true)
      | "i64" => int a
      | "beq" => bool (decide (a = b))
      | "blt" => bool (decide (a < b))
      | "ble" => bool (decide (a ≤ b))
      | _ => some s!"{what}: unknown operation"
    | _, _ => some s!"{what}: bad arguments"

/-- A value in an application's simulation: a tagged scalar (its record
token `sW`), or a closure of `code` with its arity, fixed argument
tokens, free label (`0` the input closure, `r` one a code returned, `?` a
fresh one from `fix_args`) and whether
it is exclusive. -/
inductive SVal where
  | sc (tok : String)
  | cl (code : String) (ar : Nat) (fixed : List String) (label : String) (excl : Bool)

def hexs (w : Nat) : String := String.ofList (Nat.toDigits 16 w)

/-- What the fixture codes return. -/
def codeRet : String → Option SVal
  | "rec1" | "rec2" | "rec3" | "recm" => some (.sc s!"s{hexs (box 0x77)}")
  | "ov2" | "ovm" => some (.cl "rec1" 1 [] "r" true)
  | _ => none

def closureExt (ar nf : Nat) : Nat :=
  Obj.extent (⟨1, objectCsSz, 0, Layout.tagClosure⟩, .closure 0 ar (List.replicate nf 0))

/-- The extent of the scalar callee's string argument (`mk('t', 0, 3)`). -/
def strArgExt : Nat := ((nodeObj "t" 1 3 []).map Obj.extent).getD 0

/-- An executable projection of `ApplyAux` on the fixture's values: the
calls (each with the number of frees before it), the frees, and the
result. The arm is `applyCase`, the function `ApplyAux` itself matches
on, so a change to the arms or to the release order of an
over-application changes both. Per arm, as `ApplyAux`'s: a scalar drops
its arguments (the string node is freed); `.under` builds a fresh
closure and releases `f`; `.exact` releases `f`, then calls;
`.over true` releases, calls, and applies the result to the rest;
`.over false` calls, releases, and applies the result to the rest. -/
def simApply : Nat → SVal → List String → List String → List String →
    Option (SVal × List String × List String)
  | 0, _, _, _, _ => none
  | fuel + 1, v, args, calls, frees =>
    match v with
    | .sc w => some (.sc w, calls, frees ++ args.filterMap fun a =>
        if a.startsWith "n" then some s!"{String.ofList (a.toList.drop 1)}.{hexs strArgExt}" else none)
    | .cl code ar fixed label excl =>
      let rel (fr : List String) := if excl then fr ++ [s!"{label}.{hexs (closureExt ar fixed.length)}"] else fr
      let words (ws : List String) := String.join (ws.map ("." ++ ·))
      let k := ar - fixed.length
      let call (fr : List String) := s!"{code}@{fr.length}:{words (fixed ++ args.take k)}"
      match applyCase fixed.length ar args.length with
      | .under => some (.cl code ar (fixed ++ args) "?" true, calls, rel frees)
      | .exact => do some (← codeRet code, calls ++ [call (rel frees)], rel frees)
      | .over true => do
        simApply fuel (← codeRet code) (args.drop k) (calls ++ [call (rel frees)]) (rel frees)
      | .over false => do
        simApply fuel (← codeRet code) (args.drop k) (calls ++ [call frees]) (rel frees)

/-- Check an `apply` record against the simulation of `Apply`, from the
recorded input alone (its code is the table's name, not read back):
the calls and the order of the frees relative to them, the frees, the
fixed arguments' counts, the closure's own count after (freed when
exclusive, 2 to 1 when shared) and the result. -/
def checkApply (via code : String) (ar nf rc n : Nat) (calls frees fixrc frc res : String) :
    Option String := Id.run do
  let what := s!"apply {via} {code} {ar} {nf} {rc} {n}"
  -- `Apply` requires an argument (`lean_apply_n` with none is unreachable)
  if n == 0 then return some s!"{what}: an application to no arguments"
  unless via == "k" || via == "n" do return some s!"{what}: unknown entry point"
  if via == "k" && !(1 ≤ n && n ≤ 3) then return some s!"{what}: no lean_apply_{n} case"
  let scalar := code == "-"
  let fixed := (List.range nf).map fun i => s!"n{i + 1}"
  let args := (List.range n).map fun i =>
    if scalar && i == 0 then "n1" else s!"s{hexs (box (0x100 + i))}"
  let v : SVal := if scalar then .sc s!"s{hexs (box 0)}" else .cl code ar fixed "0" (rc == 1)
  let some (r, calls', frees') := simApply (n + 2) v args [] []
    | return some s!"{what}: no model run"
  let disp (l : List String) := if l.isEmpty then "-" else ",".intercalate l
  unless calls == disp calls' do return some s!"{what}: calls {calls}, model {disp calls'}"
  unless frees == disp frees' do return some s!"{what}: frees {frees}, model {disp frees'}"
  let fixrc' := if nf == 0 then "-" else
    ",".intercalate ((List.range nf).map fun i => s!"{i + 1}.{if rc == 1 then 1 else 2}")
  unless fixrc == fixrc' do return some s!"{what}: fixed counts {fixrc}, model {fixrc'}"
  let frc' := if scalar then "-" else if rc == 1 then "F" else "1"
  unless frc == frc' do return some s!"{what}: closure count after {frc}, model {frc'}"
  let res' := match r with
    | .sc w => w
    | .cl c a fx _ _ => s!"c{c}.{hexs a}.{hexs objectCsSz}.1{String.join (fx.map ("." ++ ·))}"
  unless res == res' do return some s!"{what}: result {res}, model {res'}"
  return none

/-- The failure a line shows, if any. -/
def checkLine (line : String) : Option String :=
  match line.splitOn " " with
  | ["apply", via, code, ar, nf, rc, n, calls, frees, fixrc, frc, res] =>
    match hexVal ar, hexVal nf, rc.toNat?, hexVal n with
    | some ar, some nf, some rc, some n => checkApply via code ar nf rc n calls frees fixrc frc res
    | _, _, _, _ => some s!"bad apply line {line}"
  | ["num", t, op, x, y, res, ops, frees] => checkNum t op x y res ops frees
  -- `apfrees` on synthetic logs (two frees of one address): the returned
  -- closure's label only for a free after its recorded allocation
  | ["apfreetest", name, labels] =>
    let expected := match name with
      | "reuse" => some "0.18,r.18"
      | "other" | "late" => some "0.18,?.18"
      | _ => none
    if expected == some labels then none else some s!"apfreetest {name}: labels {labels}, expected {expected}"
  | ["inc", rc, n, rc'] =>
    match rc.toInt?, hexVal n, rc'.toInt? with
    | some rc, some n, some rc' =>
      if incRefN rc n = rc' then none else some s!"inc {rc} {n}: runtime {rc'}, model {incRefN rc n}"
    | _, _, _ => some s!"bad line {line}"
  | ["dec", rc, rc'] =>
    match rc.toInt?, rc'.toInt? with
    | some rc, some rc' =>
      if decRef rc = some rc' then none else some s!"dec {rc}: runtime {rc'}, model {decRef rc}"
    | _, _ => some s!"bad line {line}"
  | ["cold", rc, rc'] =>
    match rc.toInt?, rc'.toInt? with
    | some rc, some rc' =>
      if decRefCold rc = some rc' then none else some s!"cold {rc}: runtime {rc'}, model {decRefCold rc}"
    | _, _ => some s!"bad line {line}"
  | ["ctor", tag, n, ssz, hdr, last, _] =>
    match hexVal tag, hexVal n, hexVal ssz, hexBytes hdr with
    | some tag, some n, some ssz, some hdr =>
      let sz := align8 (ctorSize n ssz)
      if hdr != hdrBytes (ctorHdr tag n ssz) then some s!"ctor {tag} {n} {ssz}: header {hdr}"
      else if (ctorSize n ssz < sz) != (last != "-") then some s!"ctor {tag} {n} {ssz}: padding"
      else if last != "-" && hexBytes last != some (leBytes 8 0) then
        some s!"ctor {tag} {n} {ssz}: last word {last}"
      else none
    | _, _, _, _ => some s!"bad line {line}"
  | ["small", sz, cs] =>
    if (hexVal sz).map smallObjectCsSz == hexVal cs && (hexVal sz).isSome then none
    else some s!"small {sz}: m_cs_sz {cs}"
  | ["object", sz, cs] =>
    match hexVal sz, hexVal cs with
    | some _, some cs => if cs == objectCsSz then none else some s!"object {sz}: m_cs_sz {cs}"
    | _, _ => some s!"bad line {line}"
  | ["incscalar", w] =>
    match hexVal w with
    | some w => if decide (IsScalar w) then none else some s!"incscalar {w}: not a tagged scalar"
    | none => some s!"bad line {line}"
  | ["del", call, nodes, frees, after] =>
    match parseList nodes parseNode, parseList frees parseFree,
      parseList after fun s => match s.splitOn "." with
        | [i, rc] => do pure (← i.toNat?, ← rc.toInt?)
        | _ => none with
    | some nodes, some frees, some after => checkDel call nodes frees after
    | _, _, _ => some s!"bad line {line}"
  | ["copy", k, call, rc, other, cap0, sz, cap, fresh, res, frees, inrc, before, after] =>
    match rc.toInt?, hexVal other, hexVal cap0, hexVal sz, hexVal cap with
    | some rc, some other, some cap0, some sz, some cap =>
      checkCopy k call rc other cap0 sz cap fresh res frees inrc before after
    | _, _, _, _, _ => some s!"bad line {line}"
  | ["carray", call, rc, other, cap0, exp, elems, fresh, res, same, frees, inrc, ercs, before,
      after] =>
    match rc.toInt?, hexVal other, hexVal cap0, parseList elems parseField,
      parseList ercs fun s => match s.splitOn "." with
        | [i, b, "F"] => do pure (← i.toNat?, ← b.toInt?, none)
        | [i, b, a] => do pure (← i.toNat?, ← b.toInt?, some (← a.toInt?))
        | _ => none with
    | some rc, some other, some cap0, some elems, some ercs =>
      checkCArray call rc other cap0 (exp == "1") elems fresh res same frees inrc ercs before after
    | _, _, _, _, _ => some s!"bad line {line}"
  | ["fobj", k, n, frees] =>
    match hexVal n, parseList frees parseFree with
    | some n, some [(0, sz)] =>
      let fields := if k == "c" then (List.range n).map box else []
      match nodeObj k 1 (if k == "c" then 0 else n) fields with
      | some o => if sz == freeSize o then none
        else some s!"fobj {k} {n}: size {sz}, model {freeSize o}"
      | none => some s!"bad line {line}"
    | _, _ => some s!"bad line {line}"
  | [""] => none
  | _ => some s!"unparsed line {line}"

/-- The cases the fixture must cover: at least this many records of each
kind, and a padded constructor allocated in poisoned, reused storage. -/
def coverage (lines : List String) : List String := Id.run do
  let count (k : String) := (lines.filter (·.startsWith (k ++ " "))).length
  let mut bad := []
  for (k, n) in [("inc", 400), ("dec", 35), ("cold", 35), ("ctor", 9), ("small", 5), ("object", 6),
      ("del", 10), ("copy", 30), ("carray", 22), ("fobj", 8), ("num", 1000),
      ("apply", 57), ("apfreetest", 3)] do
    if count k < n then bad := bad ++ [s!"only {count k} {k} records, expected {n}"]
  -- a padded constructor in reused, poisoned storage on each allocator
  -- path: `lean_alloc_small_object_core` and `mi_malloc`
  let poisoned (small : Bool) := lines.filter fun l => l.startsWith "ctor " &&
    match l.splitOn " " with
    | [_, _, n, ssz, _, last, "1"] =>
      last != "-" && match hexVal n, hexVal ssz with
        | some n, some ssz => (align8 (ctorSize n ssz) ≤ Layout.miSmallSizeMax) == small
        | _, _ => false
    | _ => false
  if (poisoned true).isEmpty then bad := bad ++ ["no small padded constructor in reused poisoned storage"]
  if (poisoned false).isEmpty then bad := bad ++ ["no large padded constructor in reused poisoned storage"]
  -- deletions through both entry points, with a multi-threaded root, and
  -- copies whose argument is freed, among them array copies whose
  -- argument's deletion drops its elements, one of them from just above
  -- the sticky-drop threshold
  for p in ["del dec c.-1.", "del cold c.1.", "del cold a.-1.", "copy s c 1 ", "copy t e -1 ",
      "carray c 1 ", "carray e 1 ", "carray c -1 0 4 0 n1", "carray e -1 0 5 0 n1",
      "carray c -1 0 6 0 n1", "carray e -1 0 6 0 n1"] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  -- a final multi-threaded array copy whose repeated element starts just
  -- above the sticky-drop threshold
  for c in ["c", "e"] do
    unless lines.any fun l => l.startsWith s!"carray {c} -1 0 6 0 n1,s3,n1,n2 " &&
        ((l.splitOn " ")[12]?.any (·.startsWith s!"1.{Layout.rcStickyDrop + 1}.")) do
      bad := bad ++ [s!"no carray {c} -1 record with an element at the sticky-drop threshold"]
  -- big results of every allocating kind, and small results of big
  -- arguments (a difference that fits, a mixed comparison)
  for p in ["num n badd ", "num n bmul ", "num n bsub ", "num n bdiv ", "num n bmod ",
      "num n u64 9223372036854775808 - m", "num i i64 -9223372036854775808 - m",
      "num n sub 9223372036854775808 1 s", "num i badd 2147483648 -1 s", "num n blt 5 ",
      "num i bsub ", "num i bmul ", "num i bdiv ", "num i bmod ", "num i bediv ", "num i bemod ",
      "num i i64 2147483648 - m"] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  -- remainders that are their first operand, `Nat` and `Int`
  for p in ["num n bmod ", "num i bmod ", "num i bemod "] do
    unless lines.any fun l => l.startsWith p && ((l.splitOn " ")[5]?.any (·.endsWith ":a0")) do
      bad := bad ++ [s!"no shared result in a record starting {p}"]
  -- a zero divisor: a quotient of 0 and a remainder that is the dividend
  for p in ["num n bdiv 340282366920938463463374607431768211456 0 s1 ",
      "num n bmod 340282366920938463463374607431768211456 0 m"] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  -- big operands at every kind of count the domain admits, and outside
  -- it, in the sticky-drop band, counts the temporary references moved:
  -- for a Boolean result, a small result and a shared remainder (two
  -- increments, one of them the result's)
  let opsOf (l : String) : List (Nat × Nat × Nat × Int × Int) :=
    ((l.splitOn " ")[6]?.bind parseOps).getD []
  for rc in [-1, 0, Layout.rcSticky, 2 ^ 30, -2 ^ 30] do
    unless lines.any fun l => l.startsWith "num n blt " && (opsOf l).any (·.2.2.2.1 == rc) do
      bad := bad ++ [s!"no comparison of an operand at count {rc}"]
  -- (the operand checked: any for a comparison, any for the boxed
  -- difference, the dividend itself for the shared remainder)
  let resOf (l : String) : String := (l.splitOn " ")[5]?.getD ""
  for (p, res, only0, kept) in [("num n blt ", "b", false, false), ("num i blt ", "b", false, false),
      ("num n bsub ", "s", false, false),
      ("num n bmod 18446744073709551616 340282366920938463463374607431768211456 ", "m", true, true)] do
    unless lines.any fun l => l.startsWith p && (resOf l).startsWith res &&
        (!kept || (resOf l).endsWith ":a0") && (opsOf l).any fun (j, _, _, rb, ra) =>
          (!only0 || j == 0) && !decide (TempSafeRc rb) &&
            ra != (if kept && j == 0 then incIter rb 1 else rb) do
      bad := bad ++ [s!"no record starting {p} with result {res}... whose operand's count outside the domain moved"]
  -- every application case, exclusive and shared
  for p in ["apply k rec1 1 0 1 1 ", "apply k rec3 3 1 1 1 ", "apply k rec3 3 1 2 1 ",
      "apply k ov2 2 0 1 3 ", "apply n ov2 2 1 2 2 ", "apply n ov2 2 1 1 10 ", "apply n recm 12 1 1 11 ",
      "apply n recm 12 0 2 11 ", "apply n ov2 2 0 1 11 ", "apply n ovm 11 0 1 12 ", "apply k - ",
      "apply n - 0 0 1 11 "] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  for w in ["1", "b", "ffffffffffffffff"] do
    unless lines.contains s!"incscalar {w}" do bad := bad ++ [s!"no incscalar {w} record"]
  return bad

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: contractcheck OUT"; return 2
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let bad := lines.filterMap checkLine ++ coverage lines
  for b in bad do IO.eprintln s!"contractcheck: {b}"
  let n := (lines.filter (· != "")).length
  IO.println s!"contractcheck: {n} runtime calls, {bad.length} failures"
  return if bad.isEmpty && n > 0 then 0 else 1
