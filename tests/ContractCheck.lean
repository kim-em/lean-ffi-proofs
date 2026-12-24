/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RCChecks
import LeanObjectModelTests.CallCheck

/-!
# The contract check (PLAN.md, *Testing*)

`contractcheck OUT` reads the output of `fixtures/contracts.c` and
checks each runtime call against the model: counts against `incRefN`,
`decRef` and `decRefCold`, `lean_alloc_ctor`'s arguments against
`AllocCtorPre` (its records reach each bound) and its header and padding
word against `AllocCtor`, and `m_cs_sz` against `AllocSmallObjectCore` and
`AllocObject`; deletions against `Deletion` and the free sizes of
`FreeObject`; and copies against `CopySarray`, `CopyString`,
`CopyExpandArray` and the `ensure_exclusive` contracts; and the
big-number calls (milestone 5) against `BigResult` (`NatResultFrom`,
`IntResultFrom`) and the comparisons of `LeanObjectModel.BigNum`, and
the other entry points of `LeanObjectModel.BigNumOps` (a decimal string
against `StringResult`); and thunk forcing and `lean_io_wait` against
`ThunkForce`, `ThunkGetOwn` and `IoWait` (`LeanObjectModel.Force`); and
the marking helpers (milestone 5) against `MarkMt` and `MarkPersistent`.

Milestone 3's other contracts: `mi_malloc` against `MiMalloc` (at size 0,
its reserved arm), `lean_inc_heartbeat` against `IncHeartbeat`, the panic entry
points against `NoReturn`, and `lean_inc` of an object against `Inc`;
RC runs of increments and drops against `Inc`, `DecRef` and
`DecRefCold`, each step's heaps, like every deletion's, against
`RCSoundMT` and `RCBalanced` (*RC accounting on observed heaps*).
Milestone 4's `mi_free` and `mi_free_size` of a raw pending block
against `MiFree`, and milestone 5's `lean_thunk_get` of a forced thunk
and `lean_task_get` of a completed task against `ThunkGet` and
`TaskGet`.
-/

open LeanObjectModel RCChecks

/-- The address profile these checks run at: the host's (`CallCheck.A`). -/
private abbrev A : AddrProfile := CallCheck.A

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

/-- A field: `nI` node `I`, `sW` the tagged scalar `W`, `z` a null slot. -/
def parseField (s : String) : Option Nat :=
  if s.startsWith "n" then (s.drop 1).toString.toNat?.map nodeAddr
  else if s.startsWith "s" then hexVal (s.drop 1).toString
  else if s == "z" then some 0
  else none

/-- The object a fixture builds for a node (contracts.c, `mk`): a
constructor of tag 0 with its fields (`m_cs_sz` the size
`lean_alloc_ctor` writes), an array, a byte array holding `abc` (up to
its capacity), the string `hi`; for the markings, a closure of its
fields as fixed arguments, a thunk (`m_value`, `m_closure`), a ref
(`m_value`), a completed task (`m_value`). Only the counts and the
references of these are checked. -/
def nodeObj (kind : String) (rc : Int) (cap : Nat) (fs : List Nat) : Option Obj :=
  match kind, fs with
  | "c", _ => some (⟨rc, align8 (ctorSize fs.length 0), fs.length, 0⟩, .ctor fs [])
  | "a", _ => some (⟨rc, 0, 0, Layout.tagArray⟩, .array cap fs)
  | "s", _ => some (⟨rc, 0, 1, Layout.tagScalarArray⟩, .sarray cap ([97, 98, 99].take cap))
  | "t", _ => some (⟨rc, 0, 0, Layout.tagString⟩, .string cap 2 [104, 105])
  | "l", _ => some (⟨rc, 0, 0, Layout.tagClosure⟩, .closure 0 (fs.length + 1) fs)
  | "h", [_, _] => some (⟨rc, 0, 0, Layout.tagThunk⟩, .sealed .thunk 24 fs)
  | "r", [_] => some (⟨rc, 0, 0, Layout.tagRef⟩, .sealed .ref 16 fs)
  | "k", [v] => if v == 0 then none else some (⟨rc, 0, 0, Layout.tagTask⟩, .sealed .task 24 fs)
  | _, _ => none

/-- A node, rejected when malformed: a count outside 32 bits, a field of
a byte array or string, more elements than an array's capacity, a string
without room for `hi` and its NUL, an untagged or wider than 64-bit
scalar `sW`, or a null slot `z` outside a thunk or a ref. -/
def parseNode (s : String) : Option Obj :=
  match s.splitOn "." with
  | k :: rc :: cap :: fs => do
    let rc ← rc.toInt?
    let cap ← hexVal cap
    if rc < -2 ^ 31 || 2 ^ 31 ≤ rc then none
    if (k == "s" || k == "t") && !fs.isEmpty then none
    if k == "a" && cap < fs.length then none
    if k == "t" && cap < 3 then none
    if fs.any (· == "z") && !(k == "h" || k == "r") then none
    let ws ← fs.mapM parseField
    if (fs.zip ws).any fun (f, w) => f.startsWith "s" && (w % 2 == 0 || 2 ^ 64 ≤ w) then none
    nodeObj k rc cap ws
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

/-! ## RC accounting on observed heaps

The Boolean checks of `RCSoundMT` and `RCBalanced`, proved to imply them,
and `checkAccounting`, are in `LeanObjectModelTests.RCChecks`, which
`tests/RCAgree.lean` uses too. -/

/-- The bytes `bs` at `base`, and nothing else. -/
def readerAt (base : Nat) (bs : List UInt8) : ByteReader := fun x =>
  if base ≤ x then bs[x - base]? else none

/-- A recorded change of the heap's blocks in use, `A:R` (the blocks
added and removed, as tokens: `r` the call's result, `I` node `I`, `?`
another block), is exactly `added` and `removed`, in any order: the
view's pending blocks and objects change only as the contract says. -/
def viewIs (v : String) (added removed : List String) : Bool :=
  let srt (l : List String) := l.mergeSort (fun a b => decide (a ≤ b))
  match v.splitOn ":" with
  | [a, r] => match parseList a some, parseList r some with
    | some a, some r => srt a == srt added && srt r == srt removed
    | _, _ => false
  | _ => false

/-- The live nodes' bytes, `I:BYTES:SPARE`. -/
def parseLive (s : String) : Option (List (Nat × String × String)) :=
  parseList s fun t => match t.splitOn ":" with
    | [i, b, sp] => i.toNat?.map (·, b, sp)
    | _ => none

/-- The bytes of a node's object that its representation reads, which
the fixture records before its spare capacity: a constructor's whole
extent, an array's header, sizes and elements, a byte array's or a
string's header, sizes and data (a string's NUL included). -/
def usedLen (o : Obj) : Nat :=
  match o.2 with
  | .array _ elems => Layout.arrayDataOff + 8 * elems.length
  | .sarray _ data => Layout.sarrayDataOff + data.length
  | .string _ _ data => Layout.stringDataOff + data.length + 1
  | _ => o.extent

/-- The recorded bytes of the live nodes are exactly the nodes of `live`,
in order, each `ObjAt` its object at its node address (pointer words
recorded as `nodeAddr` of their node; an unrecognized one fails), and
the bytes after those up to its extent still the fill `0x5a` the
fixture wrote there (a write to an object's spare capacity is a write
outside what the contracts allow). -/
def liveMatches (what : String) (live : List (Nat × Obj)) (obs : List (Nat × String × String)) :
    Option String := Id.run do
  unless obs.map (·.1) == live.map (·.1) do
    return some s!"{what}: live nodes {obs.map (·.1)}, model {live.map (·.1)}"
  for ((i, o), (_, b, sp)) in live.zip obs do
    if b.contains '?' then return some s!"{what}: an unrecognized pointer in node {i}"
    let some bs := hexBytes b | return some s!"{what}: bad bytes of node {i}"
    unless bs.length == usedLen o do
      return some s!"{what}: node {i}'s bytes end at {bs.length}, its representation's at {usedLen o}"
    unless decide (ObjAt A (readerAt (nodeAddr i) bs) (nodeAddr i) o) do
      return some s!"{what}: node {i} is not ObjAt the model's object, count {o.1.rc}"
    let fill := String.join (List.replicate (o.extent - bs.length) "5a")
    unless sp == (if fill.isEmpty then "-" else fill) do
      return some s!"{what}: node {i}'s spare capacity changed"
  return none

/-- Every object field of every node is a node of the graph. -/
def refsOK (nodes : List Obj) : Bool :=
  nodes.all fun o => o.2.refs.all fun w => (List.range nodes.length).any (nodeAddr · == w)

/-- Check a `del` record against `DropBy`: when the count primitive frees
the root, the logged frees `F` must satisfy each field of `Deletion`
(`lifo` by running `delLoop` itself)
(the heap after is the logged counts of the other nodes) and each block
must be freed with the size `FreeObject` gives; otherwise nothing is
freed and the root's count is the primitive's. -/
def checkDel (call : String) (nodes : List Obj) (frees : List (Nat × Option Nat))
    (after : List (Nat × Int)) (bytes : List (Nat × String × String)) (inuse : List Nat)
    (view frame : String) : Option String := Id.run do
  let H := LeanHeap.ofList ((List.range nodes.length).zip nodes |>.map fun (i, o) => (nodeAddr i, o))
  let a := nodeAddr 0
  let some root := nodes.head? | return some "del: no nodes"
  let f := if call == "cold" then decRefCold else decRef
  if call == "cold" && !(root.1.rc == 1 || root.1.rc < 0) then
    return some "del cold: outside DecRefColdPre"
  unless refsOK nodes do return some "del: a field refers to no node"
  -- the frees end the blocks' lifetimes, and nothing is allocated: the
  -- heap has in use exactly the nodes not freed, and its blocks in use
  -- lose exactly the freed ones
  let survivors := (List.range nodes.length).filter fun i => !frees.any (·.1 == i)
  unless inuse == survivors do return some s!"del: blocks in use {inuse}, model {survivors}"
  unless viewIs view [] (frees.map (toString ·.1)) do
    return some s!"del: the heap's blocks changed {view}, model the frees"
  -- nothing outside the graph is written (`DeletionBytes`)
  unless frame == "1" do return some "del: the frame changed"
  let F := frees.map fun p => nodeAddr p.1
  let rcAfter (i : Nat) : Option Int := (after.find? (·.1 == i)).map (·.2)
  let live := (List.range nodes.length).zip nodes
  let one := fun c => if c = a then 1 else 0
  match f root.1.rc with
  | some rc' =>
    if !frees.isEmpty then return some "del: frees where the count survives"
    if rcAfter 0 != some rc' then return some s!"del: root count {rcAfter 0}, model {rc'}"
    -- every other node unchanged, and the accounting
    let live' := live.map fun (i, o) => if i == 0 then (i, ({ o.1 with rc := rc' }, o.2)) else (i, o)
    unless after == live'.map (fun (i, o) => (i, o.1.rc)) do
      return some s!"del: counts {after} where only the root's moves"
    if let some e := liveMatches s!"del {call}" live' bytes then return some e
    return checkAccounting s!"del {call}" live live' one (fun _ => 0) one (fun _ => 0) []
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
  -- the accounting: the caller's one reference to the root, consumed
  let live' := live.filterMap fun (i, o) =>
    if F.contains (nodeAddr i) then none else (rcAfter i).map fun r => (i, ({ o.1 with rc := r }, o.2))
  -- the survivors' bytes: their headers and fields are the model's, so
  -- that the accounting runs on the heap the runtime left
  if let some e := liveMatches s!"del {call}" live' bytes then return some e
  if let some e := checkAccounting s!"del {call}" live live' one (fun _ => 0) one (fun _ => 0) F then
    return some e
  return none

/-- The traversal of a fixture graph run to its end, with fuel for every
push and the last pop. -/
def markWalk (P : Int → Bool) (f : Int → Int) (H : LeanHeap) (nodes : List Obj) : Option MarkWalk :=
  markWalkExec P f (2 + (nodes.map fun o => o.2.markPushList.length).sum) (.start H (nodeAddr 0))

/-- Whether the contracts' abort clause allows an abort of the marking
from node 0: the traversal run to its end has made a growth request
(`markAbortB_mt`, `markAbortB_per`: then, on a consistent view, `MarkMt`'s,
or `MarkPersistent`'s, `.abort` holds, a failure's projection). -/
def markAbortB (P : Int → Bool) (f : Int → Int) (H : LeanHeap) (nodes : List Obj) : Bool :=
  (markWalk P f H nodes).map (·.reqs.isEmpty) == some false

theorem markAbortB_mt {V : AllocView} {rd : ByteReader} {nodes : List Obj}
    (hE : Encodes A V.heap rd) (h : markAbortB isUnshared markMtRc V.heap nodes = true) :
    MarkMt (nodeAddr 0) V rd .abort :=
  MarkMt.abort_of_exec hE (by simpa [markAbortB, markWalk] using h)

theorem markAbortB_per {V : AllocView} {rd : ByteReader} {nodes : List Obj}
    (hE : Encodes A V.heap rd) (h : markAbortB hasRc (fun _ => 0) V.heap nodes = true) :
    MarkPersistent (nodeAddr 0) V rd .abort :=
  MarkPersistent.abort_of_exec hE (by simpa [markAbortB, markWalk] using h)

/-- Check a `markfail` record: the graph is well formed (every reference
to a node), the child's wrapper failed the `k`-th growth (`failed`, which it
reported), a marking whose `k`-th worklist growth
failed may end only by aborting, which the contract's abort clause must
allow (`markAbortB`, by `markAbortB_mt` and `markAbortB_per` that
clause), and a `k`-th growth must be one the walk makes (`MarkSpills`). -/
def checkMarkFail (call : String) (nodes : List Obj) (k failed : Nat) (fin : String) : Option String :=
  Id.run do
  if nodes.isEmpty then return some "markfail: no nodes"
  let H := LeanHeap.ofList ((List.range nodes.length).zip nodes |>.map fun (i, o) => (nodeAddr i, o))
  for o in nodes do
    for b in o.2.refs do
      unless (H b).isSome do return some s!"markfail: a reference {b} to no node"
  unless failed == k do
    return some s!"markfail {call}: growth {k} was to fail, the child's wrapper failed growth {failed}"
  let some (P, f) := (if call == "mt" then some (isUnshared, markMtRc)
    else if call == "per" then some (hasRc, fun _ => 0) else none) | return some s!"markfail {call}?"
  let some t := markWalk P f H nodes | return some "markfail: the walk does not end"
  unless 0 < k && k ≤ t.reqs.length do
    return some s!"markfail {call}: growth {k} failed, the walk makes {t.reqs.length}"
  unless fin == "abort" do return some s!"markfail {call}: growth {k} failed, the call ended {fin}"
  unless markAbortB P f H nodes do
    return some s!"markfail {call}: the call aborted, the contract's abort clause does not allow it"
  return none

/-- Check a `markcaught` record against the failure result
(`MarkResults`'s `.failed k`): a marking whose `k`-th worklist growth
failed (`failed`, the wrapper's report, must be `k`), the exception
caught (`caught`), frees nothing and leaves each node the count
`LeanHeap.markRc` of the objects the traversal had written when that
request failed gives it (`markFailExec`, a `MarkFails` by
`markFails_of_exec`; its heap is the result's, `MarkResults.failed_heap`),
every other byte of the nodes unchanged. -/
def checkMarkCaught (call : String) (nodes : List Obj) (k failed : Nat) (caught : Bool)
    (frees : List (Nat × Option Nat)) (after : List (Nat × Option (Int × Bool))) : Option String :=
  Id.run do
  if nodes.isEmpty then return some "markcaught: no nodes"
  let H := LeanHeap.ofList ((List.range nodes.length).zip nodes |>.map fun (i, o) => (nodeAddr i, o))
  for o in nodes do
    for b in o.2.refs do
      unless (H b).isSome do return some s!"markcaught: a reference {b} to no node"
  unless 0 < k && failed == k do
    return some s!"markcaught {call}: growth {k} was to fail, the wrapper failed growth {failed}"
  unless caught do return some s!"markcaught {call}: growth {k} failed, the call returned"
  unless frees.isEmpty do return some "markcaught: the call freed a node"
  unless after.map (·.1) == List.range nodes.length do
    return some "markcaught: AFTER does not list each node once, in order"
  let some (P, f) := (if call == "mt" then some (isUnshared, markMtRc)
    else if call == "per" then some (hasRc, fun _ => 0) else none) | return some s!"markcaught {call}?"
  let fuel := 2 + (nodes.map fun o => o.2.markPushList.length).sum
  let some t := markFailExec P f k fuel (.start H (nodeAddr 0))
    | return some s!"markcaught {call}: the walk makes no growth {k}"
  for (i, a) in after do
    let some (got, same) := a | return some s!"markcaught {call}: node {i} freed"
    let want := ((H.markRc t.done f) (nodeAddr i)).map (·.1.rc)
    unless some got == want do
      return some s!"markcaught {call}: node {i} count {got}, model {want} (growth {k} failed)"
    unless same do return some s!"markcaught {call}: node {i} changed beyond its count"
  return none

/-- Check a `mark` record against `MarkMt` (CALL `mt`) or
`MarkPersistent` (`per`) of node 0: the graph is well formed (a node 0,
every reference to a node), the marked list computed by `markClosure`
must pass `markSetCheck`, which makes it a `MarkSet` (`markSet_of_check`,
proved); the traversal run to its end (`markWalkExec`, a `MarkRun`,
`markWalkExec_run`) must have made exactly the worklist growth requests
`reqs` the runtime made (`operator new[]`'s, in order: the contracts'
abort clause, `MarkSpills`, rests on them), and leave each node the
object, header and body, `LeanHeap.markRc` of the `MarkSet` gives it; nothing is freed, and each node, observed once, in order,
has after the call the count `LeanHeap.markRc` gives it (`MarkWrites`'s
heap), and every other byte of the graph's nodes unchanged, their
spare capacity included (`MarkWrites`'s frame on the nodes, as the
harness compares it: bytes outside the nodes are not observed). The heap is a projection of the graph, its
counts and references: its headers (`m_cs_sz` 0 but for constructors, say) are not those of an
`Obj.WF` heap, so this checks the contract's endpoints on that projection,
not `AllocView.WF`, the domains' supplemental premise. -/
def checkMark (call : String) (nodes : List Obj) (frees : List (Nat × Option Nat))
    (after : List (Nat × Option (Int × Bool))) (reqs : List Nat) : Option String := Id.run do
  if nodes.isEmpty then return some "mark: no nodes"
  let H := LeanHeap.ofList ((List.range nodes.length).zip nodes |>.map fun (i, o) => (nodeAddr i, o))
  for o in nodes do
    for b in o.2.refs do
      unless (H b).isSome do return some s!"mark: a reference {b} to no node"
  unless frees.isEmpty do return some "mark: the call freed a node"
  unless after.map (·.1) == List.range nodes.length do
    return some "mark: AFTER does not list each node once, in order"
  let r := nodeAddr 0
  let some (P, f) := (if call == "mt" then some (isUnshared, markMtRc)
    else if call == "per" then some (hasRc, fun _ => 0) else none) | return some s!"mark {call}?"
  let M := markClosure P H (nodes.length + 1) (markStart P H r)
  -- `markSet_of_check`: passing this makes `M` a `MarkSet`
  unless markSetCheck P H M do return some "mark: the marked list is not a MarkSet"
  let some t := markWalk P f H nodes | return some "mark: the walk does not end"
  unless t.reqs == reqs do
    return some s!"mark {call}: worklist requests {reqs}, the walk's {t.reqs}"
  for i in List.range nodes.length do
    -- the whole object, header and body, not only its count
    unless decide (t.heap (nodeAddr i) = (H.markRc M f) (nodeAddr i)) do
      return some s!"mark {call}: the walk leaves node {i} unlike the MarkSet"
  for (i, a) in after do
    let some (got, same) := a | return some s!"mark {call}: node {i} freed"
    -- the count `MarkWrites` gives the node: `LeanHeap.markRc`'s
    let want := ((H.markRc M f) (nodeAddr i)).map (·.1.rc)
    unless some got == want do return some s!"mark {call}: node {i} count {got}, model {want}"
    unless same do return some s!"mark {call}: node {i} changed beyond its count"
  return none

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
  unless decide (ObjAt A (readerAt 4096 bb) 4096 inp) do
    return some s!"{what}: the argument is not ObjAt its bytes before the call"
  let survives := inrc != "F" && fresh == "new"
  if after == "-" then
    return if survives then some s!"{what}: the surviving argument's bytes are missing" else none
  unless survives do return some s!"{what}: argument bytes after the call, but it did not survive"
  let some ab := hexBytes after | return some s!"{what}: bad argument bytes"
  let some r := inrc.toInt? | return some s!"{what}: bad count {inrc}"
  unless ab.length == bb.length && ab.drop 4 == bb.drop 4 do
    return some s!"{what}: the surviving argument changed apart from m_rc"
  unless decide (ObjAt A (readerAt 4096 ab) 4096 ({ inp.1 with rc := r }, inp.2)) do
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
    unless decide (ObjAt A rd 4096 inp) do return some s!"{what}: the argument changed"
    return none
  unless fresh == "new" do return some s!"{what}: not copied"
  unless decide (ObjAt A rd 4096 out) do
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
    unless decide (ObjAt A rd 4096 inp) do return some s!"{what}: the argument changed"
    return none
  unless fresh == "new" do return some s!"{what}: not copied"
  let out := copyArrayObj h (expandCap cap0 (call == "c" && exp)) elems
  unless decide (ObjAt A rd 4096 out) do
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
(`SharedBig`, only when `mayShare`) is the first operand, or, when
`shareB` (`lean_nat_gcd`), the second, its count the operand's after
the call. When `mustShare` (a zero divisor of
`lean_nat_big_mod`) the result must be the first operand. The operands'
counts are checked by `checkOpRc`, whatever the result. -/
def checkNumRes (what : String) (small : Bool) (boxOf : Nat) (bytes : List UInt8) (mayShare : Bool)
    (mustShare : Bool) (res : String) (opl : List (Nat × Nat × Nat × Int × Int))
    (shareB : Bool := false) (opBytes : List (List UInt8) := []) : Option String :=
  -- slots holding one object (a call with the same argument twice) agree
  -- on its extent and its counts before and after
  if opl.any (fun (_, d, e, b, a) => opl.any fun (_, d', e', b', a') =>
      d == d' && (e, b, a) != (e', b', a')) then
    some s!"{what}: two slots at one address disagree on its extent or counts"
  -- and on its value: one object cannot hold two inputs
  else if opl.any (fun (k, d, _) => opl.any fun (k', d', _) =>
      d == d' && opBytes[k]? != opBytes[k']?) then
    some s!"{what}: two slots at one address hold different inputs"
  else if small then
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
      unless decide (ObjAt A (readerAt a bs) a o) do
        return some s!"{what}: the result is not ObjAt its bytes: {repr o}"
      unless decide (IsBigNum (LeanHeap.ofList [(a, o)]) a bytes) do
        return some s!"{what}: the result does not hold {bytes}"
      if kind == "new" then
        unless hdr.other % Layout.linearMarkMask == 1 &&
            decide (ObjAt A (readerAt a bs) a (bigObj hdr.other cap bytes)) do
          return some s!"{what}: a fresh result is not the contract's object: {repr hdr}"
        for (_, d, e, _, _) in opl do
          unless a + o.extent ≤ d || d + e ≤ a do
            return some s!"{what}: the fresh result at {a} overlaps an operand at {d}"
        if let some e := (opl.filterMap (checkOpRc what false)).head? then return some e
        -- last, so that a self-test reaching it has passed every other check
        if mustShare then return some s!"{what}: a fresh result where the contract returns operand 0"
        return none
      unless (mayShare && kind == "a0") || (shareB && kind == "a1") do
        return some s!"{what}: the result is operand {kind}"
      let k := if kind == "a0" then 0 else 1
      let some (_, d, e, _, ra) := opl.find? (·.1 == k) | return some s!"{what}: no operand {k}"
      unless d == a && rc == ra do
        return some s!"{what}: the shared result's count {rc}, the operand's {ra}"
      -- `SharedBig`: the operand already held the result, in its extent
      unless o.extent == e do
        return some s!"{what}: the shared result's extent {o.extent}, the operand's {e}"
      if let some ob := opBytes[k]? then
        unless ob == bytes do
          return some s!"{what}: operand {k}'s value is not the result's"
      -- the increment is the result object's: every slot holding it (both,
      -- for a call with the same argument twice) shows it
      return (opl.filterMap fun op => checkOpRc what (op.2.1 == a) op).head?
    | _, _ => some s!"{what}: expected a big number, got {res}"

/-- Check a `lean_nat_big_to_decimal` result against `StringResult`'s
return: a string at `ADDR` that is `ObjAt` its bytes `strObj cap s`
(count 1, `m_cs_sz` 0, `m_other` 0, the string's bytes, length and NUL)
with room for its NUL, fresh: apart from the operand, whose count is
unchanged (`checkOpRc`). -/
def checkStrRes (what : String) (s : String) (res : String)
    (opl : List (Nat × Nat × Nat × Int × Int)) : Option String :=
  match (res.drop 1).toString.splitOn ":", res.startsWith "t" with
  | [a, bs, kind], true => Id.run do
    let (some a, some bs) := (hexVal a, hexBytes bs) | return some s!"{what}: bad result {res}"
    if bs.length < 32 then return some s!"{what}: {bs.length} bytes"
    unless kind == "new" do return some s!"{what}: the string result is operand {kind}"
    let cap := ofLeBytes ((bs.drop 16).take 8)
    let o := strObj cap s
    unless decide (s.utf8ByteSize + 1 ≤ cap) do return some s!"{what}: capacity {cap}"
    unless decide (ObjAt A (readerAt a bs) a o) do
      return some s!"{what}: the result is not the contract's string {repr o}"
    for (_, d, e, _, _) in opl do
      unless a + o.extent ≤ d || d + e ≤ a do
        return some s!"{what}: the fresh string at {a} overlaps an operand at {d}"
    return (opl.filterMap (checkOpRc what false)).head?
  | _, _ => some s!"{what}: expected a string, got {res}"

/-! Reference values for milestone 5's entry points, computed without
the runtime functions under test (`Nat.gcd`, `Nat.pow`, the bitwise
operations, the shifts and `Nat.repr` compile to them): from `+`, `*`,
`/`, `%` and the machine bytes' operations, which other records check. -/

/-- Bytewise `f` of two `Nat`s, least significant byte first. -/
def refBitwise (f : UInt8 → UInt8 → UInt8) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if a == 0 && b == 0 then 0
    else (f (a % 256).toUInt8 (b % 256).toUInt8).toNat + 256 * refBitwise f fuel (a / 256) (b / 256)

def refPow (a : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => a * refPow a e

/-- Euclid's algorithm by `%`. -/
def refGcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else refGcd fuel b (a % b)

/-- The largest shift or exponent the checker evaluates. -/
def refMax : Nat := 8192

/-- `PowOK`, executable (the base's power-of-two exponent found by
halving). -/
def refPowOK (a b : Nat) : Bool :=
  if b ≤ uintMax then
    match exp2 (a + 1) a with
    | some k => k == 0 || b ≤ (2 ^ 64 - 1) / k
    | none => true
  else a ≤ 1
where
  /-- `some k` when `a = 2 ^ k`. -/
  exp2 : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, a => if a == 1 then some 0 else if a != 0 && a % 2 == 0 then (exp2 fuel (a / 2)).map (· + 1) else none

/-- `⌊log₂ a⌋` by halving (0 for 0). -/
def refLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a => if a < 2 then 0 else 1 + refLog2 fuel (a / 2)

/-- The zero bits below the lowest set bit, by halving (0 for 0). -/
def refTZ : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a => if a == 0 || a % 2 == 1 then 0 else 1 + refTZ fuel (a / 2)

/-- The 64-bit digits, least significant first, by shifts and masks (not
`/` and `%`, `Big.divMod`). -/
def refDigits : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, a => if a == 0 then [] else (a &&& (2 ^ 64 - 1)) :: refDigits fuel (a >>> 64)

/-- `lean_nat_big_hash`'s fold of the digits with the transcribed
`lean_uint64_mix_hash` (`mixHash64`, the contract's). -/
def refHash (a : Nat) : UInt64 :=
  match refDigits (a + 1) a with
  | [] => 0
  | d :: ds => ds.foldl (fun h w => mixHash64 h w.toUInt64) d.toUInt64

/-- The bit length, by shifts. -/
def refBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a => if a == 0 then 0 else 1 + refBits fuel (a >>> 1)

/-- The quotient rounding down and the remainder, for `b > 0`, by binary
long division with shifts, comparisons and subtractions (never `Nat`'s
`/` or `%`, which `lean_nat_big_div`/`mod` implement, through the
`Big.divMod` the exact divisions and `lean_nat_powmod` use). -/
def refDivMod (a b : Nat) : Nat × Nat :=
  (List.range (refBits (a + 1) a)).reverse.foldl (fun (q, r) i =>
    let r := (r <<< 1) + (if a.testBit i then 1 else 0)
    if r ≥ b then ((q <<< 1) + 1, r - b) else (q <<< 1, r)) (0, 0)

/-- The quotient rounding down, 0 for a zero divisor (`refDivMod`). -/
def refDiv (a b : Nat) : Nat := if b == 0 then 0 else (refDivMod a b).1

/-- The remainder, for `b > 0` (`refDivMod`). -/
def refMod (a b : Nat) : Nat := (refDivMod a b).2


/-- The 30-bit limbs, least significant first, by shifts and masks (not
`/` and `%`, `Big.divMod`). -/
def refLimbs : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, a => if a == 0 then [] else (a &&& (2 ^ 30 - 1)) :: refLimbs fuel (a >>> 30)

/-- A product from the limbs' products, each below `2 ^ 60` and computed
as `UInt64`s (never `lean_nat_mul` or `lean_nat_overflow_mul`), shifted
and summed. -/
def refMul (a b : Nat) : Nat :=
  let la := refLimbs (a + 1) a; let lb := refLimbs (b + 1) b
  (la.zipIdx.flatMap fun (x, i) => lb.zipIdx.map fun (y, j) => (x.toUInt64 * y.toUInt64).toNat <<< (30 * (i + j))).sum

/-- `a ^ e` by repeated `refMul` (not `Big.mul`, `lean_nat_pow`'s). -/
def refPowMul (a : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => refMul a (refPowMul a e)

/-- `a ^ e % m` by square and multiply on the bits of `e`, for `m > 0`,
with `refMul` and `refMod` (not `Big.mul` or `Big.divMod`). -/
def refPowMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => refMod 1 m
  | fuel + 1, a, e => if e == 0 then refMod 1 m
    else
      let r := refPowMod m fuel (refMod (refMul a a) m) (e >>> 1)
      if e.testBit 0 then refMod (refMul r a) m else r

/-- Division rounding toward zero, from the magnitudes. -/
def refTDiv (a b : Int) : Int :=
  let q : Int := (refDiv a.natAbs b.natAbs : Nat)
  if (a < 0) == (b < 0) then q else -q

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
  let conv := op == "u64" || op == "usize" || op == "i64" || op == "cstr" || op == "omul" ||
    op == "btoint" || op == "bint" || op == "inttoint"
  -- `lean_nat_powmod`'s exponent and modulus are `E:M`
  let args := if op == "powmod" then x :: y.splitOn ":" else [x, y]
  let bigs : List Nat := if conv then [] else
    (args.map fun s => s != "-" && if t == "n" then s.toNat?.any (fun v => !decide (SmallNat v))
      else s.toInt?.any (fun v => !decide (SmallInt v))).zipIdx.filterMap fun (b, i) => if b then some i else none
  if opl.map (·.1) != bigs then some s!"{what}: operands {opl.map (·.1)} recorded, expected {bigs}" else
  -- milestone 5's entry points are fixtured only inside their domains'
  -- `TempSafe` counts (no out-of-domain probes for them)
  let m5 := ["succ", "bsucc", "land", "lor", "lxor", "bland", "blor", "bxor", "shiftl", "bshiftl",
    "shiftr", "bshiftr", "pow", "gcd", "neg", "bneg", "cstr", "bdec", "divx", "bdivx", "powmod",
    "log2", "tz", "size", "hash", "bhash", "nonneg", "bnonneg"]
  if m5.contains op && opl.any (fun (_, _, _, rb, _) => !decide (TempSafeRc rb)) then
    some s!"{what}: an operand's count outside the domain" else
  let noAlloc := if nfree == 0 then none else some s!"{what}: {nfree} frees, expected none"
  let agree (c e : UInt64) : Option String :=
    if c == e then none else some s!"{what}: the contract's value {c} is not the expected {e}"
  let bool (b : Bool) := if res == s!"b{if b then 1 else 0}" then (opl.filterMap (checkOpRc what false)).head?
    else some s!"{what}: returned {res}, expected {b}"
  let both (a b : Option String) := a <|> b
  let word (w : UInt64) := if res == s!"w{String.ofList (Nat.toDigits 16 w.toNat)}" then
      (opl.filterMap (checkOpRc what false)).head?
    else some s!"{what}: returned {res}, expected the word {w}"
  if op == "powmod" then
    match args.mapM String.toNat? with
    | some [a, e, m] =>
      let nat (n : Nat) := checkNumRes what (decide (SmallNat n)) (box n) (bigNatBytes n) false false
        res opl (opBytes := [bigNatBytes a, bigNatBytes e, bigNatBytes m])
      if m == 0 then
        -- `lean_nat_pow`'s answer (`NatPow`)
        if !refPowOK a e then some s!"{what}: outside the domain"
        else if e ≤ uintMax then
          if e > refMax then some s!"{what}: an exponent too large to check" else nat (refPowMul a e)
        else both (nat a) noAlloc
      else if m == 1 then both (nat 0) noAlloc
      else nat (refPowMod m (e + 1) a e)
    | _ => some s!"{what}: bad arguments"
  else if t == "n" then
    match x.toNat?, (if y == "-" then some 0 else y.toNat?) with
    | some a, some b =>
      let nat (n : Nat) (share := false) (must := false) (shareB := false) :=
        checkNumRes what (decide (SmallNat n)) (box n) (bigNatBytes n) share must res opl shareB
          [bigNatBytes a, bigNatBytes b]
      let scalars := decide (SmallNat a) && (y == "-" || decide (SmallNat b))
      -- the inline paths on tagged scalars allocate nothing
      let inl := if scalars then noAlloc else none
      match op with
      | "add" | "badd" => nat (a + b)
      | "sub" | "bsub" => nat (a - b)
      | "mul" | "bmul" =>
        -- two tagged scalars with a small product (or a zero first
        -- argument): `lean_nat_mul`'s inline path, allocating nothing
        both (nat (refMul a b))
          (if op == "mul" && scalars && (a == 0 || decide (SmallNat (refMul a b))) then noAlloc else none)
      | "div" | "bdiv" => both (nat (a / b)) (if b == 0 then noAlloc else none)
      | "mod" | "bmod" =>
        both (nat (a % b) (share := true) (must := b == 0 && !(decide (SmallNat a))))
          (if b == 0 then noAlloc else none)
      | "u64" | "usize" => both (nat a) (if decide (SmallNat a) then noAlloc else none)
      | "eq" | "beq" => both (bool (decide (a = b))) noAlloc
      | "lt" | "blt" => both (bool (decide (a < b))) noAlloc
      | "le" | "ble" => both (bool (decide (a ≤ b))) noAlloc
      -- milestone 5's other entry points (`LeanObjectModel.BigNumOps`)
      | "succ" => both (nat (a + 1)) (if decide (SmallNat (a + 1)) then inl else none)
      | "bsucc" => nat (a + 1)
      | "land" => both (nat (refBitwise (· &&& ·) (a + b + 1) a b)) inl
      | "lor" => both (nat (refBitwise (· ||| ·) (a + b + 1) a b)) inl
      | "lxor" => both (nat (refBitwise (· ^^^ ·) (a + b + 1) a b)) inl
      | "bland" => nat (refBitwise (· &&& ·) (a + b + 1) a b)
      | "blor" => nat (refBitwise (· ||| ·) (a + b + 1) a b)
      | "bxor" => nat (refBitwise (· ^^^ ·) (a + b + 1) a b)
      | "shiftl" | "bshiftl" =>
        -- `NatBigShiftlPre`: a nonzero value shifted by more than `UINT_MAX` panics
        if a != 0 && b > uintMax then some s!"{what}: outside the domain"
        else if a != 0 && b > refMax then some s!"{what}: a shift too large to check"
        else
          let r := if a == 0 then 0 else a * refPow 2 b
          let free := if op == "shiftl" then
              a == 0 || (scalars && decide (SmallNat r))
            else a == 0
          both (nat r) (if free then noAlloc else none)
      | "shiftr" | "bshiftr" =>
        let r := if b ≥ refMax then (if a < refPow 2 refMax then some 0 else none) else some (a / refPow 2 b)
        match r with
        | none => some s!"{what}: a shift too large to check"
        | some r =>
          -- a shift that is not a tagged scalar is answered without allocating
          let free := (op == "shiftr" && scalars) || !decide (SmallNat b)
          both (nat r) (if free then noAlloc else none)
      | "pow" =>
        if !refPowOK a b then some s!"{what}: outside the domain"
        else if b ≤ uintMax then
          if b > refMax then some s!"{what}: an exponent too large to check" else nat (refPow a b)
        else both (nat a) noAlloc
      | "gcd" => both (nat (refGcd (a + b + 1) a b) (share := true) (shareB := true)) inl
      -- `LeanObjectModel.BigNumMore`
      | "omul" =>
        if a < 2 ^ 64 && b < 2 ^ 64 then nat (refMul a b) else some s!"{what}: not machine words"
      | "divx" | "bdivx" =>
        both (nat (refDiv a b)) (if b == 0 || (op == "divx" && scalars) then noAlloc else none)
      | "log2" => both (nat (refLog2 (a + 1) a)) noAlloc
      | "tz" => both (nat (refTZ (a + 1) a)) noAlloc
      -- the contract's value (`NatSizeInBytes`, `natHash`, `bigHash`) must
      -- also be the independent one the runtime's is compared with
      | "size" =>
        let e := if decide (SmallNat a) then 8 else (8 * (refDigits (a + 1) a).length).toUInt64
        agree (natSizeBytes a) e <|>
          both (word e) noAlloc
      | "hash" =>
        let e := if decide (SmallNat a) then a.toUInt64 else refHash a
        agree (natHash a) e <|> both (word e) noAlloc
      | "bhash" =>
        if decide (SmallNat a) then some s!"{what}: outside the domain"
        else agree (bigHash a) (refHash a) <|> both (word (refHash a)) noAlloc
      | "cstr" =>
        let bs := x.toUTF8.toList
        if decide (IsDecimal bs) then nat (decimalValue bs) else some s!"{what}: outside the domain"
      -- the input's canonical decimal text is the expected string: digits
      -- only (`IsDecimal`, not `String.toNat?`'s underscores), no leading
      -- zero, and the value big
      | "bdec" =>
        let bs := x.toUTF8.toList
        if !decide (IsDecimal bs) || decide (SmallNat (decimalValue bs)) || x.startsWith "0" then
          some s!"{what}: not a canonical big decimal"
        else checkStrRes what x res opl
      | _ => some s!"{what}: unknown operation"
    | _, _ => some s!"{what}: bad arguments"
  else
    match x.toInt?, (if y == "-" then some 0 else y.toInt?) with
    | some a, some b =>
      let int (i : Int) (share := false) :=
        checkNumRes what (decide (SmallInt i)) (box (i % 2 ^ 32).toNat) (bigIntBytes i) share false
          res opl (opBytes := [bigIntBytes a, bigIntBytes b])
      match op with
      | "add" | "badd" => int (a + b)
      | "sub" | "bsub" => int (a - b)
      | "mul" | "bmul" => int (a * b)
      | "div" | "bdiv" => int (a.tdiv b)
      | "mod" | "bmod" => int (a.tmod b) (share := true)
      | "ediv" | "bediv" => int (a / b)
      | "emod" | "bemod" => int (a % b) (share := true)
      | "i64" => int a
      | "neg" =>
        both (int (0 - a)) (if decide (SmallInt a) && decide (SmallInt (0 - a)) then noAlloc else none)
      | "bneg" => int (0 - a)
      | "cstr" =>
        let bs := x.toUTF8.toList
        if decide (IsIntDecimal bs) then int (intDecimalValue bs) else some s!"{what}: outside the domain"
      | "beq" => bool (decide (a = b))
      | "blt" => bool (decide (a < b))
      | "ble" => bool (decide (a ≤ b))
      -- `LeanObjectModel.BigNumMore`
      | "divx" | "bdivx" =>
        let q := refTDiv a b
        let scalars := decide (SmallInt a) && decide (SmallInt b)
        both (int q) (if op == "divx" && scalars && decide (SmallInt q) then noAlloc else none)
      | "tz" =>
        both (checkNumRes what (decide (SmallNat (refTZ (a.natAbs + 1) a.natAbs)))
          (box (refTZ (a.natAbs + 1) a.natAbs)) (bigNatBytes (refTZ (a.natAbs + 1) a.natAbs)) false
          false res opl) noAlloc
      | "nonneg" | "bnonneg" => both (bool (decide (0 ≤ a))) noAlloc
      | "btoint" =>
        -- from the text as a `Nat`: the parsed `Int` is built by
        -- `Int.ofNat`, which reaches `lean_big_size_t_to_int`
        match x.toNat? with
        | some n =>
          if n < 2 ^ 64 then checkNumRes what (decide (n < 2 ^ 31)) (box n) (bigNatBytes n) false false res opl
          else some s!"{what}: not a machine word"
        | none => some s!"{what}: not a machine word"
      | "bint" => if -2 ^ 31 ≤ a && a < 2 ^ 31 then int a else some s!"{what}: not a C int"
      | "inttoint" =>
        if -2 ^ 31 ≤ a && a < 2 ^ 31 then both (int a) noAlloc else some s!"{what}: not a C int"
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
  | "rec1" | "rec2" | "rec3" | "recm" | "thr" => some (.sc s!"s{hexs (box 0x77)}")
  | "ov2" | "ovm" | "thc" => some (.cl "rec1" 1 [] "r" true)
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

/-- Check an `apchain` record: an application of a closure with
tagged-scalar fixed arguments (`lean_box(0)` when there is one) to `n1` tagged
scalars, then of its result to `n2` more, against the simulation of
`Apply` run twice, the second from the first's result (a `fix_args`
closure is exclusive, so the second step frees it, labelled `1`): the calls, the
frees, the closure's own count after and the result. -/
def checkApChain (via code : String) (ar nf rc n1 n2 : Nat) (calls frees frc res : String) :
    Option String := Id.run do
  let what := s!"apchain {via} {code} {ar} {nf} {rc} {n1} {n2}"
  if n1 == 0 then return some s!"{what}: an application to no arguments"
  unless via == "k" || via == "n" do return some s!"{what}: unknown entry point"
  if via == "k" && !(n1 ≤ 3 && n2 ≤ 3) then return some s!"{what}: no lean_apply_k case"
  let fixed := (List.range nf).map fun j =>
    s!"s{hexs (box (if j == 0 && nf == 1 then 0 else 0x80 + j))}"
  let arg (i : Nat) := s!"s{hexs (box (if i == 0 then 0 else 0x100 + i))}"
  let args1 := (List.range n1).map arg
  let args2 := (List.range n2).map fun i => arg (n1 + i)
  let v : SVal := .cl code ar fixed "0" (rc == 1)
  let some (r1, calls1, frees1) := simApply (n1 + 2) v args1 [] []
    | return some s!"{what}: no model run"
  -- the closure `fix_args` built is recorded as input 1
  let r1 := match r1 with
    | .cl c a fx "?" e => SVal.cl c a fx "1" e
    | r1 => r1
  let some (r, calls', frees') := if n2 == 0 then some (r1, calls1, frees1)
      else simApply (n2 + 2) r1 args2 calls1 frees1
    | return some s!"{what}: no model run of the second step"
  let disp (l : List String) := if l.isEmpty then "-" else ",".intercalate l
  unless calls == disp calls' do return some s!"{what}: calls {calls}, model {disp calls'}"
  unless frees == disp frees' do return some s!"{what}: frees {frees}, model {disp frees'}"
  let frc' := if rc == 1 then "F" else "1"
  unless frc == frc' do return some s!"{what}: closure count after {frc}, model {frc'}"
  let res' := match r with
    | .sc w => w
    | .cl c a fx _ _ => s!"c{c}.{hexs a}.{hexs objectCsSz}.1{String.join (fx.map ("." ++ ·))}"
  unless res == res' do return some s!"{what}: result {res}, model {res'}"
  return none

/-! ## Milestone 3: allocation, panics, `lean_inc` of an object, RC runs -/

/-- Check the `malloc` records against `MiMalloc`, the blocks all kept
live to the end, so apart from each other and from the `mframe`
objects. Each call frees nothing and leaves the frame unchanged (those
objects and every earlier block: `Allocated`'s `WritesOnly`, or the null
arm's `V' = V ∧ rd' = rd`), and returns null or a fresh block at an
object address (`ObjAddrOK`) apart from everything live (`Apart`), at
least as large as requested (its `mi_usable_size`). A
zero-size request takes `MiMalloc`'s reserved arm (`AllocView.Reserved`
of `miMallocExtent 0` bytes): a block whose usable size covers that
extent, at an object address, apart from the rest. -/
def checkMallocs (lines : List String) : List String := Id.run do
  let mut bad := []
  let mut live : List (Nat × Nat) := []
  for l in lines do
    match l.splitOn " " with
    | ["mframe", a, n] =>
      match hexVal a, hexVal n with
      | some a, some n => live := live ++ [(a, n)]
      | _, _ => bad := bad ++ [s!"bad line {l}"]
    | ["malloc", sz, a, us, nf, frame, view] =>
      match hexVal sz, hexVal a with
      | some sz, some a =>
        let what := s!"malloc {hexs sz}"
        -- the view gains exactly the block returned (`Allocated`'s
        -- pending block), or nothing for null
        unless viewIs view (if a == 0 then [] else ["r"]) [] do
          bad := bad ++ [s!"{what}: the heap's blocks changed {view}"]
        if nf != "0" then bad := bad ++ [s!"{what}: {nf} frees"]
        if frame != "1" then bad := bad ++ [s!"{what}: the frame changed"]
        if a == 0 then
          if us != "-" then bad := bad ++ [s!"{what}: a usable size for null"]
        else
          let ext := miMallocExtent sz
          if !((hexVal us).any (ext ≤ ·)) then bad := bad ++ [s!"{what}: usable size {us}"]
          else if !decide (ObjAddrOK A a ext) then bad := bad ++ [s!"{what}: not at an object address"]
          else if live.any fun (b, n) => !(a + ext ≤ b || b + n ≤ a) then
            bad := bad ++ [s!"{what}: the block overlaps a live one"]
          live := live ++ [(a, ext)]
      | _, _ => bad := bad ++ [s!"bad line {l}"]
    | _ => pure ()
  return bad

/-- Check an `incobj` record against `Inc`'s object arm: the bytes before
are `ObjAt` the constructor the fixture built, at count `rc` (a pointer,
not a tagged scalar), and the call is `RcUpdate (incRefN · 1)`: the
count after is `incRefN rc 1`, the first four bytes hold it (`rcBytes`)
and the object's other bytes are unchanged. -/
def checkIncObj (rc rc' : Int) (before after : String) : Option String := Id.run do
  let what := s!"incobj {rc}"
  let (some bb, some ab) := (hexBytes before, hexBytes after) | return some s!"{what}: bad bytes"
  let o : Obj := (⟨rc, 24, 1, 0⟩, .ctor [box 5] [1, 2, 3, 4, 5, 6, 7, 8])
  unless decide (ObjAt A (readerAt 4096 bb) 4096 o) do
    return some s!"{what}: the object is not ObjAt its bytes"
  let m := incRefN rc 1
  unless rc' == m do return some s!"{what}: runtime {rc'}, model {m}"
  unless ab.length == bb.length && ab.drop 4 == bb.drop 4 && ab.take 4 == rcBytes m do
    return some s!"{what}: the bytes after are not the object at count {m}"
  return none

/-- One `rcrun` step, `OP/FREES/INUSE/VIEW/FRAME/AFTER`. -/
def parseStep (s : String) : Option (Char × Nat × List (Nat × Option Nat) × List Nat × String ×
    String × List (Nat × String × String)) :=
  match s.splitOn "/" with
  | [op, fr, iu, delta, frame, af] => do
    let c ← op.toList.head?
    let k ← (op.drop 1).toString.toNat?
    let fr ← parseList fr parseFree
    let iu ← parseList iu String.toNat?
    let af ← parseLive af
    pure (c, k, fr, iu, delta, frame, af)
  | _ => none

/-- Check an `rcrun` record. The graph `nodes` must refer only to its
own nodes, and its recorded bytes `init` must be `ObjAt` them. Then each
step against its contract, from the model's state: `iN` is `Inc`
(`incRefN rc 1`, nothing freed), `dN` `DecRef` and `cN` `DecRefCold`
(`DropBy`: the count primitive's count, or the deletion `delLoop` gives,
its survivors at `decN` of their dropped references and its blocks freed
with `freeSize`). A drop needs an external reference to its node, from
`ext0` (node, number) and the steps so far (`OwnsRef`), a cold one also
`DecRefColdPre`'s count. The frees must be the model's, the blocks the
heap still has in use exactly the model's live nodes (and its blocks
in use lose exactly the freed ones: nothing else is allocated or freed),
the frame
unchanged, and the bytes of the live nodes after each step `ObjAt` the
model's objects (headers and fields, not only counts, and spare
capacity untouched: `liveMatches`), so that the heaps the step's
accounting is checked on (`checkAccounting`: `Inc` produces one
reference, a drop consumes one) are the runtime's. -/
def checkRcRun (nodes : List Obj) (ext0 : List (Nat × Nat)) (init : List (Nat × String × String))
    (steps : List String) : Option String := Id.run do
  unless refsOK nodes do return some "rcrun: a field refers to no node"
  let mut live : List (Nat × Obj) := (List.range nodes.length).zip nodes
  if let some e := liveMatches "rcrun" live init then return some e
  let mut ext : Nat → Nat := fun c => ((ext0.find? fun (i, _) => nodeAddr i = c).map (·.2)).getD 0
  if steps.isEmpty then return some "rcrun: no steps"
  for st in steps do
    let what := s!"rcrun {(st.splitOn "/").head!}"
    let some (op, k, frees, inuse, delta, frame, after) := parseStep st
      | return some s!"bad rcrun step {st}"
    let some o := (live.find? (·.1 == k)).map (·.2) | return some s!"{what}: node {k} is not live"
    let a := nodeAddr k
    let H := (nodeHeap live).1
    let one : Nat → Nat := fun c => if c = a then 1 else 0
    let setAt (rc : Int) := live.map fun (i, p) => if i == k then (i, ({ p.1 with rc }, p.2)) else (i, p)
    let mut model : List (Nat × Obj) := []
    let mut F : List Nat := []
    let mut consumed : Nat → Nat := fun _ => 0
    let mut produced : Nat → Nat := fun _ => 0
    if op == 'i' then
      model := setAt (incRefN o.1.rc 1)
      produced := one
    else
      unless op == 'd' || op == 'c' do return some s!"{what}: unknown step"
      if ext a == 0 then return some s!"{what}: a drop without an owned reference (OwnsRef)"
      if op == 'c' && !(o.1.rc == 1 || o.1.rc < 0) then return some s!"{what}: outside DecRefColdPre"
      consumed := one
      let f := if op == 'c' then decRefCold else decRef
      match f o.1.rc with
      | some rc' => model := setAt rc'
      | none =>
        let cnt₀ : Nat → Int := fun c => ((H c).map (·.1.rc)).getD 0
        let some F' := delLoop H (live.length + 1) cnt₀ a [] | return some s!"{what}: no model deletion"
        F := F'
        for (i, p) in live do
          if F'.contains (nodeAddr i) then continue
          let some rc' := decN p.1.rc (edgesFrom H F' (nodeAddr i))
            | return some s!"{what}: node {i} survives the model's deletion with no count"
          model := model ++ [(i, ({ p.1 with rc := rc' }, p.2))]
    let modelFrees := F.filterMap fun c =>
      (live.find? fun q => nodeAddr q.1 == c).map fun (i, p) => (i, freeSize p)
    unless frees == modelFrees do return some s!"{what}: frees {frees}, model {modelFrees}"
    -- the frees end the blocks' lifetimes: the heap has in use exactly
    -- the model's live nodes; and nothing outside the nodes is written
    unless inuse == model.map (·.1) do
      return some s!"{what}: blocks in use {inuse}, model {model.map (·.1)}"
    unless viewIs delta [] (modelFrees.map (toString ·.1)) do
      return some s!"{what}: the heap's blocks changed {delta}, model the frees"
    unless frame == "1" do return some s!"{what}: the frame changed"
    if let some e := liveMatches what model after then return some e
    let ext' : Nat → Nat := fun c => ext c + produced c - consumed c
    if let some e := checkAccounting what live model ext ext' consumed produced F then return some e
    live := model
    ext := ext'
  return none

/-! ## Milestone 5: completed thunks and tasks -/

/-- A header from its eight bytes. -/
def hdrOfBytes (bs : List UInt8) : ObjHdr :=
  let le (off n : Nat) := ofLeBytes ((bs.drop off).take n)
  let rc32 := le 0 4
  ⟨if rc32 < 2 ^ 31 then rc32 else (rc32 : Int) - 2 ^ 32, le 4 2, le 6 1, le 7 1⟩

/-- Check a `tget` (`ThunkGet`) or `taskget` (`TaskGet`) record. The
object's bytes before must be `ObjAt` a forced thunk, its slots
`m_value` and `m_closure` (in `ThunkGetPre`: a nonzero `m_value`), or a
completed task (`BodyAt`: a null `m_imp`), at the recorded count; its
value a tagged scalar or node 1, `ObjAt` the string the fixture built.
Then the contract's return: the result is the stored value, and nothing
changes (`V' = V`, `rd' = rd`): no free, and the object's and the value's
bytes after are those before, and so are the canaries'. -/
def checkGet (task : Bool) (vk : String) (trc : Int) (ob vb res frees ob' vb' frame view : String) :
    Option String := Id.run do
  let what := s!"{if task then "taskget" else "tget"} {vk} {trc}"
  if ob.contains '?' || ob'.contains '?' then return some s!"{what}: an unrecognized pointer in a slot"
  let some bs := hexBytes ob | return some s!"{what}: bad bytes"
  unless bs.length == 24 do return some s!"{what}: {bs.length} bytes"
  let hdr := hdrOfBytes bs
  unless hdr.rc == trc do return some s!"{what}: count {hdr.rc}, recorded as {trc}"
  let v := ofLeBytes ((bs.drop 8).take 8)
  let c := ofLeBytes ((bs.drop 16).take 8)
  let o : Obj := (hdr, if task then .sealed .task 24 [v] else .sealed .thunk 24 [v, c])
  unless decide (ObjAt A (readerAt 4096 bs) 4096 o) do
    return some s!"{what}: the object is not ObjAt its bytes: {repr o}"
  if v == 0 then return some s!"{what}: outside the domain (no value)"
  if vk == "s" then
    unless decide (IsScalar v) && vb == "-" do return some s!"{what}: the value is not a tagged scalar"
  else
    unless v == nodeAddr 1 do return some s!"{what}: the value is not node 1"
    let some vbs := hexBytes vb | return some s!"{what}: bad value bytes"
    let some vo := nodeObj "t" (hdrOfBytes vbs).rc 3 [] | return some s!"{what}: no value object"
    unless decide (ObjAt A (readerAt (nodeAddr 1) vbs) (nodeAddr 1) vo) do
      return some s!"{what}: the value is not ObjAt its bytes"
  unless parseField res == some v do return some s!"{what}: returned {res}, the stored value is {v}"
  unless frees == "-" do return some s!"{what}: frees {frees}"
  unless ob' == ob do return some s!"{what}: the object changed"
  unless vb' == vb do return some s!"{what}: the value changed"
  unless frame == "1" do return some s!"{what}: the frame changed"
  unless viewIs view [] [] do return some s!"{what}: the heap's blocks changed {view}"
  return none
/-- Check a `thunk` record against `ThunkForce` (`lean_thunk_get_core`
on the single-threaded path; `ThunkGetOwn` for `lean_thunk_get_own`):
its application is `Apply`'s, run by `simApply` on the thunk's closure
and `lean_box(0)`, with the same call (after the release of an exclusive
closure) and frees; then the thunk holds the result in `m_value`, its
`m_closure` null and its count unchanged (the domain: `Unshared`, before
and after), and returns `m_value`; the value's count is the call's
reference, incremented once by `lean_thunk_get_own` (`Inc`); and a
second `lean_thunk_get` is `ThunkGet`'s: no call, no free, the same
word. While the code runs, both of the thunk's slots are null
(`ThunkForce` applies the closure to the view `setThunk t hdr size 0 0`). -/
def checkThunk (via code : String) (trc crc : Int)
    (calls frees val clo ret trc' crc' vrc again inside own : String) : Option String := Id.run do
  let what := s!"thunk {via} {code} {trc} {crc}"
  unless via == "g" || via == "o" do return some s!"{what}: unknown entry point"
  unless decide (Unshared trc) && (crc == 1 || crc == 2) do return some s!"{what}: outside the domain"
  let some (r, calls', frees') := simApply 3 (.cl code 1 [] "0" (crc == 1)) [s!"s{hexs (box 0)}"] [] []
    | return some s!"{what}: no model run"
  let disp (l : List String) := if l.isEmpty then "-" else ",".intercalate l
  unless calls == disp calls' do return some s!"{what}: calls {calls}, model {disp calls'}"
  unless frees == disp frees' do return some s!"{what}: frees {frees}, model {disp frees'}"
  let (val', vrc') := match r with
    | .sc w => (w, "-")
    | .cl c a fx label _ => (s!"{label}:{c}.{hexs a}.{hexs fx.length}",
        toString (if via == "o" then incRefN 1 1 else 1))
  unless val == val' do return some s!"{what}: m_value {val}, model {val'}"
  unless clo == "0" do return some s!"{what}: m_closure {clo} after the forcing"
  unless ret == "1" do return some s!"{what}: the result is not m_value"
  unless trc'.toInt? == some trc do return some s!"{what}: the thunk's count became {trc'}"
  let crc'' := if crc == 1 then "F" else "1"
  unless crc' == crc'' do return some s!"{what}: the closure's count after {crc'}, model {crc''}"
  unless vrc == vrc' do return some s!"{what}: the value's count {vrc}, model {vrc'}"
  unless again == s!"-.0.1.1.{trc}.{vrc'}" do
    return some s!"{what}: a second lean_thunk_get did {again}, model -.0.1.1.{trc}.{vrc'}"
  -- a shared closure is released (2 to 1) before its code runs
  let inside' := s!"0.0.{if crc == 1 then "-" else "1"}.h"
  unless inside == inside' do
    return some s!"{what}: the thunk's slots, the closure's count and the thunk's header {inside} while the code ran, model {inside'}"
  -- a further `lean_thunk_get_own` of the forced thunk: `ThunkGet`, then `Inc`
  let own' := match vrc.toInt? with
    | some v => toString (incRefN v 1)
    | none => "-"
  unless own == own' do return some s!"{what}: an owned cached read left the value's count {own}, model {own'}"
  return none

/-- Check an `iowait` record against `IoWait` (`lean_task_get_own`): the
task's value returned, incremented (`Inc`), and the task dropped
(`DecRef`), without deleting it (`IoWaitPre`); nothing freed; the task
still completed with its value, and a string value's other bytes
unchanged (`IoWait` changes only counts). -/
def checkIoWait (kind : String) (trc : Int) (vrc res trc' vrc' frees kept : String) :
    Option String :=
  let what := s!"iowait {kind} {trc} {vrc}"
  if kept != "1" then some s!"{what}: the task's slots changed" else
  match decRef trc with
  | none => some s!"{what}: outside the domain (the drop deletes the task)"
  | some t' =>
    if res != "same" then some s!"{what}: returned another word than the value"
    else if trc'.toInt? != some t' then some s!"{what}: the task's count {trc'}, model {t'}"
    else if frees != "-" then some s!"{what}: frees {frees}"
    else match kind, vrc.toInt? with
      | "s", _ => if vrc == "-" && vrc' == "-" then none else some s!"{what}: a scalar's count"
      | "t", some v =>
        if vrc'.toInt? == some (incRefN v 1) then none
        else some s!"{what}: the value's count {vrc'}, model {incRefN v 1}"
      | _, _ => some s!"{what}: bad record"

/-- Check a `thunkmt` record: cached reads of a forced thunk marked
multi-threaded are `ThunkGet` (the word `m_value`, nothing changed,
nothing freed) and `ThunkGetOwn` (`ThunkGet`, then `Inc` of the value:
`incRefN` on its multi-threaded count). -/
def checkThunkMt (trc vrc : Int) (same kept frees same' vrc' kept' frees' : String) :
    Option String :=
  let what := s!"thunkmt {trc} {vrc}"
  -- the fixture's live multi-threaded counts (a frozen or persistent
  -- count would not show the increment)
  if trc != -1 || vrc != -1 then some s!"{what}: not the fixture's live multi-threaded counts -1"
  else if same != "1" || kept != "1" then some s!"{what}: a borrowed cached read changed the thunk or its value"
  else if frees != "-" || frees' != "-" then some s!"{what}: a cached read freed"
  else if same' != "1" || kept' != "1" then some s!"{what}: an owned cached read changed the thunk"
  else if vrc'.toInt? != some (incRefN vrc 1) then
    some s!"{what}: an owned cached read left the value's count {vrc'}, model {incRefN vrc 1}"
  else none

/-- The operand's count after an owned call that drops it (`DecRef`):
`decRef`'s count, or freed (`F`, with the operand among the frees). -/
def checkDropAfter (what : String) (rc : Int) (after : String) : Option String :=
  match decRef rc with
  | none => if after == "F" then none else some s!"{what}: count {rc} dropped to {after}, model freed"
  | some rc' => if after == toString rc' then none
    else some s!"{what}: count {rc} dropped to {after}, model {rc'}"

/-- An owned call's result that is its operand (`BigIntToNat`'s big
case, `NatToInt`'s): `mADDR:BYTES:a0` holding `bytes`, its count the
one it had, nothing freed. -/
def checkOwnSame (what : String) (bytes : List UInt8) (rc : Int) (res after frees : String) :
    Option String :=
  match (res.drop 1).toString.splitOn ":", res.startsWith "m" with
  | [a, bs, "a0"], true => Id.run do
    let (some a, some bs) := (hexVal a, hexBytes bs) | return some s!"{what}: bad result {res}"
    if bs.length < 24 then return some s!"{what}: {bs.length} bytes"
    let le (off n : Nat) := ofLeBytes ((bs.drop off).take n)
    let rc32 := le 0 4
    let rc' : Int := if rc32 < 2 ^ 31 then rc32 else (rc32 : Int) - 2 ^ 32
    let o : Obj := (⟨rc', le 4 2, le 6 1, le 7 1⟩, .sarray (le 16 8) (bs.drop 24))
    unless decide (ObjAt A (readerAt a bs) a o) do return some s!"{what}: not ObjAt its bytes"
    unless decide (IsBigNum (LeanHeap.ofList [(a, o)]) a bytes) do
      return some s!"{what}: the result does not hold {bytes}"
    unless rc' == rc && after == toString rc do
      return some s!"{what}: the operand's count {rc} became {rc'} / {after}"
    unless frees == "0" do return some s!"{what}: {frees} frees"
    return none
  | _, _ => some s!"{what}: expected the operand itself, got {res}"

/-- Check an `own` record (`LeanObjectModel.BigNumMore`'s owned
conversions): `NatToInt`, `IntToNat`, `BigIntToNat`, `DecodeDecimalLit`. -/
def checkOwn (op x rc res after frees : String) : Option String :=
  let what := s!"own {op} {x} {rc}"
  match op with
  | "toint" =>
    match x.toNat? with
    | none => some s!"{what}: bad argument"
    | some a =>
      if decide (SmallNat a) then
        if rc != "-" || after != "-" then some s!"{what}: a scalar recorded with a count"
        -- a non-negative `Int`'s bytes are its `Nat`'s (`bigIntBytes_ofNat`),
        -- taken from the `Nat`: `(a : Int)` is `lean_nat_to_int` itself
        else if a < 2 ^ 31 then
          if res == s!"s{String.ofList (Nat.toDigits 16 (box a))}" && frees == "0" then none
          else some s!"{what}: expected the argument, got {res} with {frees} frees"
        else checkNumRes what false 0 (bigNatBytes a) false false res []
      else match rc.toInt? with
        | some r => checkOwnSame what (bigNatBytes a) r res after frees
        | none => some s!"{what}: bad count"
  | "tonat" | "btonat" =>
    -- the value from the text as a `Nat` (`Int.toNat` is
    -- `lean_big_int_to_nat` itself)
    match (if x.startsWith "-" then some none else (x.toNat?).map some) with
    | none => some s!"{what}: bad argument"
    | some none => some s!"{what}: outside the domain"
    | some (some n) =>
      if n < 2 ^ 31 then
        if op == "btonat" then some s!"{what}: outside the domain"
        else if rc == "-" && after == "-" && frees == "0" &&
            res == s!"s{String.ofList (Nat.toDigits 16 (box n))}" then none
        else some s!"{what}: expected the argument, got {res} {after} {frees}"
      else match rc.toInt? with
        | none => some s!"{what}: bad count"
        | some r =>
          if decide (SmallNat n) then
            if res != s!"s{String.ofList (Nat.toDigits 16 (box n))}" then
              some s!"{what}: returned {res}, expected the box of {n}"
            else checkDropAfter what r after <|>
              (if frees == (if after == "F" then "1" else "0") then none
               else some s!"{what}: {frees} frees")
          else checkOwnSame what (bigNatBytes n) r res after frees
  | "dec" =>
    match (if x == "-" then some [] else hexBytes x), rc.toInt? with
    | some bs, some r =>
      checkDropAfter what r after <|>
      match decimalLitValue bs with
      | none =>
        if res != "s1" then some s!"{what}: returned {res}, expected none"
        else if frees != (if after == "F" then "1" else "0") then some s!"{what}: {frees} frees"
        else none
      | some n =>
        match (res.drop 1).toString.splitOn ":", res.startsWith "c" with
        | a :: cb :: field, true => Id.run do
          let fres := ":".intercalate field
          let (some a, some cb) := (hexVal a, hexBytes cb) | return some s!"{what}: bad result {res}"
          let w := if fres.startsWith "s" then hexVal (fres.drop 1).toString
            else ((fres.drop 1).toString.splitOn ":").head?.bind hexVal
          let some w := w | return some s!"{what}: bad field {fres}"
          unless decide (ObjAt A (readerAt a cb) a (ctorObj 1 [w])) do
            return some s!"{what}: the result is not the constructor some {w}"
          -- a big field's block (its extent, from its capacity) is apart
          -- from the constructor's
          if let [_, fb, _] := (fres.drop 1).toString.splitOn ":" then
            if let some fb := hexBytes fb then
              let fo : Obj := (⟨1, 0, 1, Layout.tagScalarArray⟩,
                .sarray (ofLeBytes ((fb.drop 16).take 8)) (fb.drop 24))
              let ext := Obj.extent fo
              unless a + 16 ≤ w || w + ext ≤ a do
                return some s!"{what}: the constructor at {a} overlaps its field at {w}"
          return checkNumRes what (decide (SmallNat n)) (box n) (bigNatBytes n) false false fres []
        | _, _ => some s!"{what}: expected some, got {res}"
    | _, _ => some s!"{what}: bad argument or count"
  | _ => some s!"{what}: unknown operation"

/-! ## Allocator backing (ASSUMED-BACKING-C)

The `bk` and `bkg` records (contracts.c, `backing`) check, on the paths
a fixture can call, the runtime evidence of `GState.BackingKept` and
`HeapBacked` (`LeanObjectModel.RelyBacked`): an object allocator-backed
before a call is after it, with its capacity and block unchanged (no
in-place reallocation, growth or capacity shrink), and every object at a
nonzero count the call leaves is allocator-backed (`AllocBacked`, read
off the allocator's records, contracts.c's block log). Each record is
checked against what its path does (`bkExpect`, `bkgExpect`): whether
its result is its argument, whether its argument is freed, the kinds of
its result and the graph it reaches. -/

/-- An object's description in a `bk` or `bkg` record (contracts.c,
`bk_desc`): its kind, count, the per-kind fields E, SZ and CAP, the size
the allocator was asked for at the live block starting at it (`none`
for none), and its usable size (`none` outside mimalloc's heap). -/
structure BkDesc where
  kind : String
  rc : Int
  e : Nat
  sz : Nat
  cap : Nat
  blk : Option Nat
  usable : Option Nat

/-- A description, rejected when an array's, scalar array's or string's
size exceeds its capacity, or when E, SZ or CAP exceeds 2^20 (the
fixture's objects are far smaller; `BkDesc.obj` builds payloads of these
lengths). -/
def parseBk (s : String) : Option BkDesc :=
  let opt (x : String) : Option (Option Nat) := if x == "-" then some none else (hexVal x).map some
  match s.splitOn "." with
  | [k, rc, e, sz, cap, blk, u] => do
    let d : BkDesc := ⟨k, ← rc.toInt?, ← hexVal e, ← hexVal sz, ← hexVal cap, ← opt blk, ← opt u⟩
    if (k == "a" || k == "s" || k == "t") && d.cap < d.sz then none
    if d.e > 2 ^ 20 || d.sz > 2 ^ 20 || d.cap > 2 ^ 20 then none
    pure d
  | _ => none

/-- The model object a description records, for its extent and its
backing class (`ObjBody.someBlock`): a constructor of E object fields
and `m_cs_sz` SZ, an array, scalar array of element size E or string of
length E, each of size SZ and capacity CAP, a closure of arity SZ with E
fixed arguments, a ref, a task. Only the extent and the class are
checked. -/
def BkDesc.obj (d : BkDesc) : Option Obj :=
  match d.kind with
  | "c" => some (⟨d.rc, d.sz, d.e, 0⟩, .ctor (List.replicate d.e 0) [])
  | "a" => some (⟨d.rc, 0, 0, Layout.tagArray⟩, .array d.cap (List.replicate d.sz 0))
  | "s" => some (⟨d.rc, 0, d.e, Layout.tagScalarArray⟩, .sarray d.cap (List.replicate (d.e * d.sz) 0))
  | "t" => some (⟨d.rc, 0, 0, Layout.tagString⟩, .string d.cap d.e (List.replicate d.sz 0))
  | "l" => some (⟨d.rc, 0, 0, Layout.tagClosure⟩, .closure 0 d.sz (List.replicate d.e 0))
  | "r" => some (⟨d.rc, 0, 0, Layout.tagRef⟩, .sealed .ref 16 [0])
  | "k" => some (⟨d.rc, d.sz, 0, Layout.tagTask⟩, .sealed .task 24 [0])
  | _ => none

/-- `AllocBacked` read off the records, at a live block of the
allocator's starting at the object: for an object `AllocBacked` asks
some block of (`ObjBody.someBlock`: a constructor, a ref), a block
covering its extent and a constructor's `m_cs_sz`; for any other, a
block asked for with exactly its extent (`(c, o.extent) ∈ V.blocks`);
mimalloc's usable size covering both. -/
def BkDesc.backed (d : BkDesc) (o : Obj) : Bool :=
  let need := if o.2.someBlock then max o.extent d.sz else o.extent
  (if o.2.someBlock then d.blk.any fun b => decide (need ≤ b) else d.blk == some o.extent) &&
    d.usable.any fun u => decide (need ≤ u)

/-- A parsed description and its model object. -/
def parseBkObj (s : String) : Option (BkDesc × Obj) := do
  let d ← parseBk s
  pure (d, ← d.obj)

/-- Why a survivor's backing is not kept (`GState.BackingKept`), if it is
not: its kind, its capacity, its block changed, or allocator-backed
before and not after. -/
def bkKept (d : BkDesc) (o : Obj) (d' : BkDesc) (o' : Obj) : Option String :=
  if d'.kind != d.kind then some "kind changed"
  else if d'.cap != d.cap then some "capacity changed"
  else if d'.blk != d.blk then some "block changed"
  else if d.backed o && !d'.backed o' then some "backing lost"
  else none

/-- A free in a `bk` or `bkg` record: the node (`none` for another
block, `?`) and the size passed to `mi_free_size` (`none` for
`mi_free`). -/
def parseBkFree (s : String) : Option (Option Nat × Option Nat) :=
  match s.splitOn "." with
  | ["?", sz] => (parseFree s!"0.{sz}").map fun (_, z) => (none, z)
  | _ => (parseFree s).map fun (i, z) => (some i, z)

/-- What a `bk` case does: its argument's kind (`-` for none), its
result's kind, the kinds of its borrowed operands, the objects reachable
from its result as `K.E.SZ` (`bkKid`), and the result's size and
capacity (the `SZ` and `CAP` of its description) at its argument's
count 1 and at counts 2 and -1. -/
structure BkCase where
  name : String
  arg : String
  res : String
  ops : List String
  kids : List String
  sz : Nat
  cap1 : Nat
  cap2 : Nat

/-- Every `bk` case, from the v4.38.0-rc1 source arms (object.cpp,
lean.h; the fixture's inputs in contracts.c `backing`): a string of
length 3 has size 4; `string_ensure_capacity` grows to `cap + sz +
extra` (object.cpp:1668), a shared string's push or append copies to
`2 * (sz + 5)` or `2 * new_sz` (`mk_capacity`, 1758, 1788, 1800);
`lean_sarray_ensure_capacity` grows to `min_cap`, doubled unless exact
(2278-2280); `lean_copy_expand_array` to `2 * (cap + 1)` when expanding
(2428); `lean_array_push` on a shared array expands only when `cap <
2 * sz + 1` (2466); an ensure-exclusive copy keeps the capacity; the
conversions and constructors allocate exactly their size (a string's
with its NUL); a spawned task's `m_cs_sz` is 0 (1233), a completed
one's its 24-byte request (mimalloc.cpp:50); a partial application's
closure has the arity and one more fixed argument, and reaches the
captured string (length 3, size 4); a float array's boxed elements are
constructors of no object fields and `m_cs_sz` 16 (lean.h
`lean_box_float`: 8 bytes of header, 8 of the float). -/
def bkCaseTable : List BkCase := [
  ⟨"spush.room", "t", "t", [], [], 5, 8, 0x12⟩, ⟨"spush.full", "t", "t", [], [], 5, 0xd, 0x12⟩,
  ⟨"spush.wide", "t", "t", [], [], 8, 8, 0x12⟩, ⟨"spushcold", "t", "t", [], [], 5, 0x11, 0x12⟩,
  ⟨"sappend.room", "t", "t", ["t"], [], 7, 0x10, 0xe⟩, ⟨"sappend.full", "t", "t", ["t"], [], 7, 0xb, 0xe⟩,
  ⟨"sset.ascii", "t", "t", [], [], 6, 8, 8⟩, ⟨"sset.wide", "t", "t", [], [], 7, 7, 7⟩,
  ⟨"scopy", "t", "t", [], [], 4, 0x20, 0x20⟩, ⟨"scopynl", "t", "t", [], [], 4, 0x20, 0x20⟩,
  ⟨"stoutf8", "t", "s", [], [], 3, 3, 3⟩, ⟨"sextract", "t", "t", [], [], 3, 3, 3⟩,
  ⟨"sfromutf8", "s", "t", [], [], 4, 4, 4⟩,
  ⟨"bcopy", "s", "s", [], [], 3, 0x20, 0x20⟩, ⟨"bcopynl", "s", "s", [], [], 3, 0x20, 0x20⟩,
  ⟨"bpush.room", "s", "s", [], [], 4, 8, 8⟩, ⟨"bpush.full", "s", "s", [], [], 4, 8, 8⟩,
  ⟨"fpush.room", "s", "s", [], [], 3, 4, 4⟩, ⟨"fpush.full", "s", "s", [], [], 3, 6, 6⟩,
  ⟨"bslice.room", "s", "s", ["s"], [], 7, 0x10, 0x10⟩, ⟨"bslice.grow", "s", "s", ["s"], [], 7, 0xe, 0xe⟩,
  ⟨"bslice.exact", "s", "s", ["s"], [], 7, 7, 7⟩, ⟨"bslice.off", "s", "s", ["s"], [], 3, 4, 4⟩,
  ⟨"bshrink", "s", "s", [], [], 1, 8, 8⟩, ⟨"bdata", "s", "a", [], [], 3, 3, 3⟩,
  ⟨"fdata", "s", "a", [], ["c.0.10", "c.0.10"], 2, 2, 2⟩, ⟨"bmk", "a", "s", [], [], 3, 3, 3⟩,
  ⟨"fmk", "a", "s", [], [], 2, 2, 2⟩,
  ⟨"acopy", "a", "a", [], [], 3, 4, 4⟩, ⟨"acopy.exp", "a", "a", [], [], 3, 0xa, 0xa⟩,
  ⟨"acopynl.exp", "a", "a", [], [], 3, 0xa, 0xa⟩, ⟨"apush.room", "a", "a", [], [], 4, 8, 8⟩,
  ⟨"apush.full", "a", "a", [], [], 4, 8, 8⟩, ⟨"apop", "a", "a", [], [], 2, 4, 4⟩,
  ⟨"lapply", "l", "l", [], ["t.3.4"], 3, 0, 0⟩,
  ⟨"smk.unchecked", "-", "t", [], [], 4, 4, 4⟩, ⟨"smk", "-", "t", [], [], 7, 7, 7⟩,
  ⟨"smk.bytes", "-", "t", [], [], 6, 6, 6⟩, ⟨"smk.list", "-", "t", [], [], 4, 4, 4⟩,
  ⟨"smk.ascii", "-", "t", [], [], 4, 4, 4⟩, ⟨"bmk.unchecked", "-", "s", [], [], 3, 3, 3⟩,
  ⟨"breplicate", "-", "s", [], [], 5, 5, 5⟩, ⟨"bmkempty", "-", "s", [], [], 0, 6, 6⟩,
  ⟨"amk", "-", "a", [], [], 5, 5, 5⟩, ⟨"rmk", "-", "r", [], [], 0, 0, 0⟩,
  ⟨"kpure", "-", "k", [], [], 0x18, 0, 0⟩, ⟨"kspawn", "-", "k", [], [], 0, 0, 0⟩]

/-- A reached object's kind, E and SZ, as `bkCaseTable` lists them. -/
def bkKid (d : BkDesc) : String := s!"{d.kind}.{hexs d.e}.{hexs d.sz}"

/-- A new result's count: 1, its only reference the caller's, but a
spawned task's -1 (`lean_set_task_header`, object.cpp:1230, from
`alloc_task`'s 1239). -/
def bkResRc (name : String) : Int := if name == "kspawn" then -1 else 1

/-- Each `bk` case's result's E (contracts.c `bk_desc`): a string's
length, a scalar array's element size, a closure's fixed arguments, 0
for an array, a ref or a task; pinned, as the extent `AllocBacked`
asks follows from it. -/
def bkCaseE (name : String) : Nat :=
  match name with
  | "spush.room" | "spush.full" | "spush.wide" | "spushcold" => 4
  | "sappend.room" | "sappend.full" => 6
  | "sset.ascii" | "sset.wide" | "smk" => 5
  | "scopy" | "scopynl" | "sfromutf8" | "smk.unchecked" | "smk.bytes" | "smk.list" | "smk.ascii" => 3
  | "sextract" | "lapply" => 2
  | "fpush.room" | "fpush.full" | "fmk" => 8
  | "stoutf8" | "bcopy" | "bcopynl" | "bpush.room" | "bpush.full" | "bslice.room" | "bslice.grow"
  | "bslice.exact" | "bslice.off" | "bshrink" | "bmk" | "bmk.unchecked" | "breplicate" | "bmkempty" => 1
  | _ => 0

/-- What a `bk` record's path does at its argument's entry count (`none`
for a name or count the fixture does not run): its case, whether its
result is its argument, and whether the argument is freed. In place, at
count 1, when its capacity suffices: the pushes and appends with room,
the ASCII `utf8_set`, the slice into room, the shrink, the pop
(`string_ensure_capacity`, `lean_sarray_ensure_capacity`,
`lean_array_push`'s exclusive arms); the slice from past the source's
end returns its destination at every count (object.cpp:2341); the
extract borrows its argument. Every other call makes a new object,
freeing an argument at count 1 or -1 (its last reference, which
`lean_is_exclusive` does not take for -1) and leaving one at count 2
(one reference the fixture's). -/
def bkExpect (name : String) (rc : Int) : Option (BkCase × Bool × Bool) :=
  let inPlace := ["spush.room", "spush.wide", "sappend.room", "sset.ascii", "bpush.room",
    "fpush.room", "bslice.room", "bshrink", "apush.room", "apop"]
  match bkCaseTable.find? (·.name == name) with
  | none => none
  | some c =>
    if c.arg == "-" then (if rc == 1 then some (c, false, false) else none)
    else if !(rc == 1 || rc == 2 || rc == -1) then none
    else if name == "bslice.off" then some (c, true, false)
    else if name == "sextract" then some (c, false, false)
    else if rc == 1 && inPlace.contains name then some (c, true, false)
    else some (c, false, rc != 2)

/-- Every `bk` case the fixture runs, as its name and entry count. -/
def bkCases : List (String × Int) :=
  bkCaseTable.flatMap fun c => if c.arg == "-" then [(c.name, 1)] else [(c.name, 1), (c.name, 2), (c.name, -1)]

/-- An object a call leaves that the fixture expects counted: at a
nonzero count and allocator-backed. -/
def bkCounted (what : String) (d : BkDesc) (o : Obj) : Option String :=
  if d.rc == 0 then some s!"{what} at count 0"
  else if !d.backed o then some s!"{what} is not allocator-backed"
  else none

/-- A `bk` record: the path's expectation (`bkExpect`); the argument
allocator-backed at its count (the `HeapBacked` seed), freed once at its
extent (`freeSize`, `lean_dealloc`) when expected, else surviving with
its backing kept; each borrowed operand's backing kept, none freed; the
result and every object it reaches counted and allocator-backed; any
other block freed only by `mi_free` (a constructor's), never by a sized
free, which only the extent-class objects take. -/
def checkBk (name bef aft res kids ops frees : String) : Option String :=
  let fail (m : String) : Option String := some s!"bk {name}: {m}"
  let arg : Option (Option (BkDesc × Obj)) := if bef == "-" then some none else (parseBkObj bef).map some
  -- a new result: its description and whether its block was allocated
  -- during the call (`+`)
  let result : Option (Option ((BkDesc × Obj) × Bool)) :=
    if res == "=" then some none
    else match res.splitOn "@" with
      | [d, f] => (parseBkObj d).bind fun r => if f == "+" then some (some (r, true))
          else if f == "-" then some (some (r, false)) else none
      | _ => none
  let opPair (s : String) : Option ((BkDesc × Obj) × String) :=
    match s.splitOn "/" with
    | [a, b] => do pure (← parseBkObj a, b)
    | _ => none
  match arg, result, parseList kids parseBkObj, parseList ops opPair, parseList frees parseBkFree with
  | some arg, some result, some ks, some os, some fs =>
    let own := fs.filterMap fun (i, z) => if i == some 0 then some z else none
    let rc := match arg with | some (d, _) => d.rc | none => 1
    match bkExpect name rc with
    | none => fail s!"no such case at count {rc}"
    | some (c, wantSame, wantFreed) =>
      let wantArg := c.arg
      let wantRes := if wantSame then "=" else c.res
      let argKind := match arg with | some (d, _) => d.kind | none => "-"
      let resKind := match result with | some ((r, _), _) => r.kind | none => "="
      -- the object returned: the result, or the argument after the call
      let returned : Option (BkDesc × Obj) := match result with
        | some (r, _) => some r
        | none => parseBkObj aft
      -- the argument's count after the call, when it survives: the
      -- call's reference returned with it (`=`), or kept by a borrowing
      -- call, else dropped
      let afterRc := if wantSame || name == "sextract" then rc else rc - 1
      let wantCap := if rc == 1 then c.cap1 else c.cap2
      -- the argument: backed at entry, then freed once at its extent or
      -- surviving with its backing kept
      let argBad : Option String := match arg with
        | some (d, o) =>
          if d.rc != 0 && !d.backed o then some "the argument is not allocator-backed before the call"
          else if aft == "F" then
            if !wantFreed then some "the argument is freed, expected to survive"
            else if own == [freeSize o] then none
            else some s!"the argument's frees {own}, model {[freeSize o]}"
          else if wantFreed then some "the argument survives, expected freed"
          else if !own.isEmpty then some "the argument survives a free"
          else match parseBkObj aft with
            | none => some s!"the argument after the call is {aft}"
            | some (d', o') =>
              if d'.rc != afterRc then some s!"the argument's count after the call {d'.rc}, expected {afterRc}"
              else (bkKept d o d' o').map (s!"the argument's " ++ ·)
        | none => if aft != "-" || !own.isEmpty then some "an argument record without an argument" else none
      let opBad := (os.zipIdx).findSome? fun (((d, o), after), i) =>
        if d.rc != 0 && !d.backed o then some s!"operand {i + 1} is not allocator-backed before the call"
        else if fs.any (·.1 == some (i + 1)) then some s!"operand {i + 1} is freed"
        else match parseBkObj after with
          | none => some s!"operand {i + 1} after the call is {after}"
          | some (d', o') => (bkKept d o d' o').map (s!"operand {i + 1}'s " ++ ·)
      let resBad : Option String := match returned with
        | some (r, ro) =>
          if r.sz != c.sz || r.cap != wantCap then
            some s!"the result's size and capacity {r.sz} {r.cap}, expected {c.sz} {wantCap}"
          else if r.e != bkCaseE name then some s!"the result's E {r.e}, expected {bkCaseE name}"
          else if result.any (!·.2) then some "the result's block was not allocated by the call"
          else if result.isSome && r.rc != bkResRc name then
            some s!"the result at count {r.rc}, expected {bkResRc name}"
          else bkCounted "the result" r ro
        | none => some "no result"
      let kidBad := (ks.zipIdx).findSome? fun ((k, ko), i) => bkCounted s!"reached object {i + 1}" k ko
      if argKind != wantArg then fail s!"an argument of kind {argKind}, expected {wantArg}"
      else if resKind != wantRes then fail s!"the result {resKind}, expected {wantRes}"
      else if os.map (·.1.1.kind) != c.ops then fail s!"operands {os.map (·.1.1.kind)}, expected {c.ops}"
      else if ks.map (bkKid ·.1) != c.kids then fail s!"reached objects {ks.map (bkKid ·.1)}, expected {c.kids}"
      else if fs.any fun (i, z) => (i.isNone && z.isSome) || (i.isSome && i != some 0 && !(i.any (· ≤ os.length))) then
        fail "a sized free of another block"
      else match argBad <|> opBad <|> resBad <|> kidBad with
        | some m => fail m
        | none => none
  | _, _, _, _, _ => some s!"bad line bk {name}"

/-- A `bkg` result object: its description, its identity (`nI` source
node I, `rW` starting in the compacted region with W bytes of it from
its start, `+` allocated by the call, `-` none of these) and its
children's indices. -/
def parseBkgRes (s : String) : Option ((BkDesc × Obj) × String × List String) :=
  match s.splitOn "@" with
  | [d, rest] => match rest.splitOn ">" with
    | [id, ks] => do pure (← parseBkObj d, id, ← parseList (ks.replace "+" ",") some)
    | _ => none
  | _ => none

/-- The graph a `bkg` call leaves, by kind and children (`bk_walk`'s
breadth-first order), the identity each of its objects has, and the
root's count at entry: a deep copy copies the source's shape, its
sharing kept (the byte array once), every object new; a max sharing and
a compaction merge the two equal strings. The quick max sharing's
`visit_terminal` reuses the source's first string and its byte array
(sharecommon.cpp:386-395), its array and constructors new; the stateful
one's visitors allocate every object (188-233); the compaction's
objects are all in its region. Each new object's capacity is its size
(`lean_alloc_array(sz, sz)`, `lean_alloc_sarray(1, sz, sz)`, a
string's `mk_string_unchecked`/`alloc_string(sz, sz, len)`), the reused
ones keep the source's 8. The deep copy, the quick max sharing and the
compaction borrow the root, at count 1 (`.held` 2); the stateful max
sharing consumes it, the fixture keeping one (2) or two (3), and its
state keeps the consumed reference: every call leaves the root at its
entry count. -/
def bkgExpect (name : String) :
    Option (List (String × Nat × Nat × Nat × List String) × List String × Int) :=
  -- each object's kind, E, SZ, CAP and slots (a child's index, or sW
  -- the tagged scalar W: c2's lean_box(5))
  let copy := [("c", 4, 0x28, 0, ["1", "2", "3", "4"]), ("t", 5, 6, 6, []), ("a", 0, 2, 2, ["5", "3"]),
    ("s", 1, 3, 3, []), ("c", 1, 0x10, 0, ["sb"]), ("t", 5, 6, 6, [])]
  let shared := [("c", 4, 0x28, 0, ["1", "2", "3", "4"]), ("t", 5, 6, 6, []), ("a", 0, 2, 2, ["1", "3"]),
    ("s", 1, 3, 3, []), ("c", 1, 0x10, 0, ["sb"])]
  let reused := [("c", 4, 0x28, 0, ["1", "2", "3", "4"]), ("t", 5, 6, 8, []), ("a", 0, 2, 2, ["1", "3"]),
    ("s", 1, 3, 8, []), ("c", 1, 0x10, 0, ["sb"])]
  match name with
  | "deepcopy" => some (copy, List.replicate 6 "+", 1)
  | "deepcopy.held" => some (copy, List.replicate 6 "+", 2)
  | "share" => some (reused, ["+", "n1", "+", "n4", "+"], 1)
  | "share.held" => some (reused, ["+", "n1", "+", "n4", "+"], 2)
  | "sharestate" => some (shared, List.replicate 5 "+", 2)
  | "sharestate.held" => some (shared, List.replicate 5 "+", 3)
  | "compact" => some (shared, List.replicate 5 "r", 1)
  | "compact.held" => some (shared, List.replicate 5 "r", 2)
  | _ => none

/-- A `bkg` record: each source node allocator-backed at its count, none
freed (each call borrows its graph or the fixture keeps a reference),
each keeping its backing, the root at its entry count; the result graph
the call's (`bkgExpect`), each of its objects counted and
allocator-backed, or, for a compaction, at count 0 with its extent
inside its region; each object of a returned state counted and
allocator-backed; other blocks (the call's tables and buffers,
and objects it allocates and frees) may be freed. -/
def checkBkg (name src res extra frees : String) : Option String :=
  let fail (m : String) : Option String := some s!"bkg {name}: {m}"
  let pair (s : String) : Option ((BkDesc × Obj) × String) :=
    match s.splitOn "/" with
    | [a, b] => do pure (← parseBkObj a, b)
    | _ => none
  match bkgExpect name, parseList src pair, parseList res parseBkgRes, parseList extra parseBkObj,
      parseList frees parseBkFree with
  | none, _, _, _, _ => fail "no such case"
  | some (shape, ids, rootRc), some ns, some rs, some xs, some fs =>
    let bad := (ns.zipIdx).findSome? fun (((d, o), after), i) =>
      if d.rc == 0 || !d.backed o then some s!"node {i} is not counted and allocator-backed before the call"
      else if fs.any (·.1 == some i) then some s!"node {i} is freed"
      else match parseBkObj after with
        | none => some s!"node {i} after the call is {after}"
        | some (d', o') => (bkKept d o d' o').map (s!"node {i}'s " ++ ·)
    let compact := name.startsWith "compact"
    let got := rs.map fun ((r, _), _, ks) => (r.kind, r.e, r.sz, r.cap, ks)
    let badRes := (rs.zipIdx).findSome? fun (((r, ro), id, _), j) =>
      if compact then
        -- in the region: its start (`r`) and its whole extent (W bytes
        -- of the region from its start)
        match id.startsWith "r", hexVal (id.drop 1).toString with
        | true, some room =>
          if r.rc != 0 then some s!"result object {j} at count {r.rc}"
          else if room < ro.extent then some s!"result object {j}'s extent {ro.extent} past the region's {room} bytes"
          else none
        | _, _ => some s!"result object {j} is {id}, expected r"
      else if ids[j]? != some id then some s!"result object {j} is {id}, expected {ids[j]?.getD "none"}"
      else bkCounted s!"result object {j}" r ro
    let badExtra := (xs.zipIdx).findSome? fun ((x, xo), j) => bkCounted s!"returned state object {j}" x xo
    let root := ns.head?.map (·.1.1.rc)
    let rootAfter := ns.head?.bind fun (_, a) => (parseBk a).map (·.rc)
    if ns.length != 6 then fail "a source not of six nodes"
    else if root != some rootRc then fail s!"the root at count {root.getD 0}, expected {rootRc}"
    else if rs.length != ids.length then fail s!"a result graph of {rs.length} objects, expected {ids.length}"
    else if rootAfter.any (· != rootRc) then
      fail s!"the root's count after the call {rootAfter.getD 0}, expected {rootRc}"
    else if got != shape then fail s!"the result graph {got}, expected {shape}"
    else if name.startsWith "sharestate" && xs.isEmpty then fail "no returned state"
    else match bad <|> badRes <|> badExtra with
      | some m => fail m
      | none => none
  | _, _, _, _, _ => some s!"bad line bkg {name}"

/-- The failure a line shows, if any. -/
def checkLine (line : String) : Option String :=
  match line.splitOn " " with
  | ["apply", via, code, ar, nf, rc, n, calls, frees, fixrc, frc, res] =>
    match hexVal ar, hexVal nf, rc.toNat?, hexVal n with
    | some ar, some nf, some rc, some n => checkApply via code ar nf rc n calls frees fixrc frc res
    | _, _, _, _ => some s!"bad apply line {line}"
  | ["apchain", via, code, ar, nf, rc, n1, n2, calls, frees, frc, res] =>
    match hexVal ar, hexVal nf, rc.toNat?, hexVal n1, hexVal n2 with
    | some ar, some nf, some rc, some n1, some n2 =>
      checkApChain via code ar nf rc n1 n2 calls frees frc res
    | _, _, _, _, _ => some s!"bad apchain line {line}"
  | ["num", t, op, x, y, res, ops, frees] => checkNum t op x y res ops frees
  | ["own", op, x, rc, res, after, frees] => checkOwn op x rc res after frees
  | ["thunk", via, code, trc, crc, calls, frees, val, clo, ret, trc', crc', vrc, again, inside, own] =>
    match trc.toInt?, crc.toInt? with
    | some trc, some crc => checkThunk via code trc crc calls frees val clo ret trc' crc' vrc again inside own
    | _, _ => some s!"bad thunk line {line}"
  | ["thunkmt", trc, vrc, same, kept, frees, same', vrc', kept', frees'] =>
    match trc.toInt?, vrc.toInt? with
    | some trc, some vrc => checkThunkMt trc vrc same kept frees same' vrc' kept' frees'
    | _, _ => some s!"bad thunkmt line {line}"
  | ["iowait", kind, trc, vrc, res, trc', vrc', frees, kept] =>
    match trc.toInt? with
    | some trc => checkIoWait kind trc vrc res trc' vrc' frees kept
    | none => some s!"bad iowait line {line}"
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
      if !decide (AllocCtorPre tag n ssz) then some s!"ctor {tag} {n} {ssz}: outside AllocCtorPre"
      else if hdr != hdrBytes (ctorHdr tag n ssz) then some s!"ctor {tag} {n} {ssz}: header {hdr}"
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
  | ["del", call, nodes, frees, after, bytes, inuse, view, frame] =>
    match parseList nodes parseNode, parseList frees parseFree,
      parseList after (fun s => match s.splitOn "." with
        | [i, rc] => do pure (← i.toNat?, ← rc.toInt?)
        | _ => none), parseLive bytes, parseList inuse String.toNat? with
    | some nodes, some frees, some after, some bytes, some inuse =>
      checkDel call nodes frees after bytes inuse view frame
    | _, _, _, _, _ => some s!"bad line {line}"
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
  | ["mark", call, nodes, frees, after, reqs] =>
    match parseList nodes parseNode, parseList frees parseFree,
      parseList after (fun s => match s.splitOn "." with
        | [i, "F"] => do pure (← i.toNat?, none)
        | [i, rc, b] => do
          let same ← if b == "1" then some true else if b == "0" then some false else none
          pure (← i.toNat?, some (← rc.toInt?, same))
        | _ => none), parseList reqs hexVal with
    | some nodes, some frees, some after, some reqs => checkMark call nodes frees after reqs
    | _, _, _, _ => some s!"bad line {line}"
  | ["markfail", call, nodes, k, failed, fin] =>
    match parseList nodes parseNode, k.toNat?, failed.toNat? with
    | some nodes, some k, some failed => checkMarkFail call nodes k failed fin
    | _, _, _ => some s!"bad line {line}"
  | ["markcaught", call, nodes, k, failed, caught, frees, after] =>
    match parseList nodes parseNode, k.toNat?, failed.toNat?, parseList frees parseFree,
      parseList after (fun s => match s.splitOn "." with
        | [i, "F"] => do pure (← i.toNat?, none)
        | [i, rc, b] => do
          let same ← if b == "1" then some true else if b == "0" then some false else none
          pure (← i.toNat?, some (← rc.toInt?, same))
        | _ => none) with
    | some nodes, some k, some failed, some frees, some after =>
      checkMarkCaught call nodes k failed (caught == "1") frees after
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
  -- checked across lines by `checkMallocs`
  | ["mframe", _, _] | ["malloc", _, _, _, _, _, _] => none
  | ["mifree", call, sz, frees, life, frame, view] =>
    match hexVal sz with
    | some n =>
      -- `MiFree`'s pending-block arm: exactly that block freed, by the
      -- sized form with its allocation size (`MiFreePre`), its lifetime
      -- ended (no longer in use by the heap) and its neighbours' not,
      -- they and the frame unchanged (`WritesOnly`)
      let want := if call == "s" then s!"0.{hexs n}" else "0.-"
      if !(call == "s" || call == "f") then some s!"bad line {line}"
      else if frees != want then some s!"mifree {call} {sz}: frees {frees}, model {want}"
      else if life != "1.0.1" then some s!"mifree {call} {sz}: in use before, after, neighbours {life}"
      else if frame != "1" then some s!"mifree {call} {sz}: a neighbour or the frame changed"
      else if !viewIs view [] ["0"] then some s!"mifree {call} {sz}: the heap's blocks changed {view}"
      else none
    | none => some s!"bad line {line}"
  -- `IncHeartbeat`: it returns, and changes nothing in the view or the bytes
  | ["heartbeat", n, nf, frame, view] =>
    if n.toNat?.isNone then some s!"bad line {line}"
    else if !viewIs view [] [] then some s!"heartbeat {n}: the heap's blocks changed {view}"
    else if nf == "0" && frame == "1" then none
    else some s!"heartbeat {n}: {nf} frees, frame {frame}"
  -- `NoReturn`: the call ends the process (its `.ok` arm is `False`), by
  -- an exit with a failure status or an abort (`SIGABRT`, 6), as
  -- PLAN.md's panic row allows: not a return, a crash or a success
  | ["panic", name, status] =>
    if (status.startsWith "exit:" && status != "exit:0") || status == "signal:6" then none
    else some s!"panic {name}: {status}"
  | ["incobj", rc, rc', before, after, nf, frame, view] =>
    -- `Inc` frees and allocates nothing, and writes nothing outside the
    -- object
    if nf != "0" then some s!"incobj {rc}: {nf} frees"
    else if frame != "1" then some s!"incobj {rc}: the frame changed"
    else if !viewIs view [] [] then some s!"incobj {rc}: the heap's blocks changed {view}"
    else match rc.toInt?, rc'.toInt? with
    | some rc, some rc' => checkIncObj rc rc' before after
    | _, _ => some s!"bad line {line}"
  | ["tget", vk, trc, ob, vb, res, frees, ob', vb', frame, view] =>
    match trc.toInt? with
    | some trc => checkGet false vk trc ob vb res frees ob' vb' frame view
    | none => some s!"bad line {line}"
  | ["taskget", vk, trc, ob, vb, res, frees, ob', vb', frame, view] =>
    match trc.toInt? with
    | some trc => checkGet true vk trc ob vb res frees ob' vb' frame view
    | none => some s!"bad line {line}"
  | "rcrun" :: nodes :: ext :: init :: steps =>
    match parseList nodes parseNode, parseList ext (fun s => match s.splitOn "." with
        | [i, k] => do pure (← i.toNat?, ← k.toNat?)
        | _ => none), parseLive init with
    | some nodes, some ext, some init => checkRcRun nodes ext init steps
    | _, _, _ => some s!"bad line {line}"
  | ["bk", name, bef, aft, res, kids, ops, frees] => checkBk name bef aft res kids ops frees
  | ["bkg", name, src, res, extra, frees] => checkBkg name src res extra frees
  -- the stateful max sharing's returned state reused: a second call on
  -- an equal graph returns the first call's root
  | ["bkgstate", name, same] =>
    if !(name == "sharestate" || name == "sharestate.held") then some s!"bad line {line}"
    else if same == "1" then none
    else some s!"bkgstate {name}: the returned state does not give a second call the first call's root"
  -- the spawned task's closure ran on a worker, its value the task's
  | ["bktask", worker, value] =>
    if worker == "1" && value == "1" then none
    else some s!"bktask: on a worker {worker}, its value {value}"
  | [""] => none
  | _ => some s!"unparsed line {line}"

/-- The cases the fixture must cover: at least this many records of each
kind, a padded constructor allocated in poisoned, reused storage, and
constructors at `AllocCtorPre`'s bounds. -/
def coverage (lines : List String) : List String := Id.run do
  let count (k : String) := (lines.filter (·.startsWith (k ++ " "))).length
  let mut bad := []
  for (k, n) in [("inc", 400), ("dec", 35), ("cold", 35), ("ctor", 10), ("small", 5), ("object", 6),
      ("del", 10), ("copy", 30), ("carray", 22), ("fobj", 8), ("num", 1000),
      ("apply", 57), ("apchain", 44), ("apfreetest", 3), ("mframe", 2), ("malloc", 18), ("mifree", 12),
      ("heartbeat", 2), ("panic", 6), ("incobj", 40), ("tget", 8), ("taskget", 8), ("rcrun", 4),
      ("mark", 49), ("markfail", 26), ("markcaught", 26),
      ("thunk", 24), ("thunkmt", 1), ("iowait", 12), ("own", 100), ("bk", 117), ("bkg", 8)] do
    if count k < n then bad := bad ++ [s!"only {count k} {k} records, expected {n}"]
  -- markings whose worklist grows three times, a lean_mark_persistent
  -- one that grows, a failed growth after an earlier one succeeded, and
  -- lean_mark_mt's resets at the boundary and of an overflowed count
  let markReqs := lines.filterMap fun l => match l.splitOn " " with
    | ["mark", call, _, _, _, reqs] => (parseList reqs hexVal).map (call, ·.length)
    | _ => none
  unless markReqs.any (·.2 ≥ 3) do bad := bad ++ ["no marking whose worklist grows three times"]
  unless markReqs.any fun (c, n) => c == "per" && n ≥ 1 do
    bad := bad ++ ["no lean_mark_persistent whose worklist grows"]
  unless lines.any (fun l => l.startsWith "markfail " && (l.splitOn " ")[3]? == some "2") do
    bad := bad ++ ["no failed second growth"]
  -- each growth of each marking that grows, failed in its own record:
  -- for a `mark` record of CALL and NODES making r requests, `markfail`
  -- records of the same CALL and NODES failing each of 1..r
  -- and caught in its own record
  let fails := lines.filterMap fun l => match l.splitOn " " with
    | ["markfail", call, nodes, k, _, _] => k.toNat?.map ((call, nodes), ·)
    | _ => none
  let caughts := lines.filterMap fun l => match l.splitOn " " with
    | ["markcaught", call, nodes, k, _, _, _, _] => k.toNat?.map ((call, nodes), ·)
    | _ => none
  for l in lines do
    match l.splitOn " " with
    | ["mark", call, nodes, _, _, reqs] =>
      if let some rs := parseList reqs hexVal then
        for k in List.range rs.length do
          unless fails.contains ((call, nodes), k + 1) do
            bad := bad ++ [s!"mark {call} {nodes.take 40}: growth {k + 1} never failed"]
          unless caughts.contains ((call, nodes), k + 1) do
            bad := bad ++ [s!"mark {call} {nodes.take 40}: growth {k + 1} never failed caught"]
    | _ => pure ()
  for rc in ["1610612735", "1610612736", "-2147483648"] do
    unless lines.any (·.startsWith s!"mark mt c.{rc}.") do
      bad := bad ++ [s!"no lean_mark_mt of a count {rc}"]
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
  -- constructors at `AllocCtorPre`'s bounds: the largest tag, field count
  -- and scalar size, each alone and all three together
  let ctorArgs : List (Nat × Nat × Nat) := lines.filterMap fun l => match l.splitOn " " with
    | ["ctor", tag, n, ssz, _, _, _] => do pure (← hexVal tag, ← hexVal n, ← hexVal ssz)
    | _ => none
  let atBound : List (String × (Nat × Nat × Nat → Bool)) :=
    [("the largest tag alone", fun (t, n, s) => t == Layout.maxCtorTag &&
        n < Layout.maxCtorNumObjs && s < Layout.maxCtorScalarsSize),
      ("the most fields alone", fun (t, n, s) => n == Layout.maxCtorNumObjs &&
        t < Layout.maxCtorTag && s < Layout.maxCtorScalarsSize),
      ("the largest scalar size alone", fun (t, n, s) => s == Layout.maxCtorScalarsSize &&
        t < Layout.maxCtorTag && n < Layout.maxCtorNumObjs),
      ("all three bounds", fun (t, n, s) => t == Layout.maxCtorTag && n == Layout.maxCtorNumObjs &&
        s == Layout.maxCtorScalarsSize)]
  for (what, p) in atBound do
    unless ctorArgs.any p do bad := bad ++ [s!"no constructor record at {what}"]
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
  -- milestone 5's other entry points: each export, the inline word
  -- paths' edges (an overflowing shift, a huge shift of zero, a huge
  -- right shift, a huge exponent of 1), big strings and both conversions
  for p in ["num n bsucc ", "num n bland ", "num n blor ", "num n bxor ", "num n bshiftl ",
      "num n bshiftr ", "num n pow ", "num n gcd ", "num i bneg ", "num n bdec ", "num n cstr ",
      "num i cstr ", "num n shiftl 4611686018427387904 1 m", "num n shiftl 0 18446744073709551616 s1",
      "num n bshiftr 5 18446744073709551616 s1", "num n pow 1 18446744073709551616 s3",
      "num n succ 9223372036854775807 - m", "num i bneg -2147483648 - m", "num n cstr 007 - s",
      "num i cstr -0 - s1 ", "num n land 5 1 s", "num n lor 5 1 s", "num n lxor 5 1 s",
      "num n shiftr 5 1 s", "thunk g thc 1 1 ", "thunk o thc 2 2 ", "thunk g thc -2147418112 1 ", "thunk o thc -2147418112 2 ",
      "num n shiftr 5 64 ",
      "num n gcd 110680464442257309696 184467440737095516160 m",
      "num n gcd 184467440737095516160 110680464442257309696 m", "num n shiftr 9223372036854775807 64 ", "num n bshiftr 18446744073709551616 64 ", "iowait t -2 -1 ", "iowait t -3 -2 ",
      "iowait s 2 - ", "iowait t 2 1 ", "iowait t 3 2 "] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  -- `LeanObjectModel.BigNumMore`: each entry point, a word product past
  -- the small range, a zero divisor, the modular power's three paths, a
  -- big hash, the scalar `Int` divisor of `-2^31`, the owned conversions'
  -- three outcomes (a freed and a kept operand, the operand itself), and
  -- the decimal literal's paths (none, at most 19 digits boxed and big,
  -- more digits big and boxed, the 4000-digit literal)
  for p in ["num n omul 18446744073709551615 18446744073709551615 m", "num n divx ", "num n bdivx ",
      "num n bdivx 340282366920938463463374607431768211456 0 s1 ", "num i divx -2147483648 -1 m",
      "num i bdivx ", "num n powmod 5 64:0 m", "num n powmod 5 3:1 s1 ", "num n powmod 5 3:7 s",
      "num n powmod 1267650600228229401496703205381 18446744073709551616:1267650600228229401496703205381 ",
      "num n log2 ", "num n tz 55340232221128654848 ", "num i tz -6 ", "num n size 18446744073709551616 - w10 ",
      "num n hash ", "num n bhash ", "num i nonneg ", "num i bnonneg -1267650600228229401496703205381 - b0 ",
      "num i btoint 18446744073709551615 - m", "num i bint -2147483648 - ", "num i inttoint ",
      "own toint 2147483648 - m", "own toint 9223372036854775808 1 m", "own btonat 9223372036854775807 1 s",
      "own btonat 9223372036854775807 2 s", "own tonat 18446744073709551616 2 m", "own tonat 5 - s",
      "own dec 313261 1 s1 F ", "own dec - 1 c", "own dec 39323233333732303336383534373735383038 1 c",
      "own dec 3138343436373434303733373039353531363135 2 c",
      "own dec 3030303030303030303030303030303030303030303035 1 c"] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  -- a literal past 2000 digits, the `_` not counted (`Big.ofDigitsDC`'s path)
  unless lines.any fun l => l.startsWith "own dec " &&
      match hexBytes (((l.splitOn " ")[2]?).getD "") with
      | some bs => (decimalLitValue bs).isSome && (bs.filter fun c => decide (IsDigit c)).length > 2000
      | none => false do
    bad := bad ++ ["no own dec record past 2000 digits"]
  -- the decimal paths' thresholds, by the inputs themselves: the parser's
  -- split past 1024 digits (unsigned, and signed after the `-`), the
  -- formatter's `decimalPows`/`chunksRec` path from 160 limbs
  let arg (l : String) := ((l.splitOn " ")[3]?).getD ""
  unless lines.any fun l => l.startsWith "num n cstr " && (arg l).length > 1024 do
    bad := bad ++ ["no num n cstr record past 1024 digits"]
  unless lines.any fun l => l.startsWith "num i cstr -" && (arg l).length > 1025 do
    bad := bad ++ ["no negative num i cstr record past 1024 digits"]
  unless lines.any fun l => l.startsWith "num n bdec " &&
      decimalValue (arg l).toUTF8.toList ≥ 2 ^ (64 * 160) do
    bad := bad ++ ["no num n bdec record of 160 limbs"]
  -- gcds that are their first operand, and their second
  for k in ["a0", "a1"] do
    unless lines.any fun l => l.startsWith "num n gcd " && ((l.splitOn " ")[5]?.any (·.endsWith s!":{k}")) do
      bad := bad ++ [s!"no gcd whose result is operand {k}"]
  -- and a gcd of one big object with itself, returning it
  unless lines.any fun l => l.startsWith "num n gcd " && ((l.splitOn " ")[5]?.any (·.startsWith "m")) &&
      ((l.splitOn " ")[5]?.any fun r => r.endsWith ":a0" || r.endsWith ":a1") &&
      match ((l.splitOn " ")[6]?.bind parseOps) with
      | some [(_, d0, _, _, _), (_, d1, _, _, _)] => d0 == d1
      | _ => false do
    bad := bad ++ ["no gcd of one object with itself"]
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
  -- tagged-scalar captures: saturated, under- and over-applied in one
  -- step; an under-application followed by saturation, over-application
  -- and another under-application; through lean_apply_m after an
  -- under-application, exclusive and shared
  for p in ["apchain k rec2 2 1 1 1 0 ", "apchain k rec3 3 2 1 1 0 ", "apchain k rec3 3 1 2 1 0 ", "apchain k ov2 2 1 1 2 0 ",
      "apchain k rec3 3 1 1 1 1 ", "apchain n rec3 3 0 2 1 2 ", "apchain k ov2 2 0 1 1 2 ",
      "apchain k rec3 3 0 2 1 1 ", "apchain n recm 12 1 1 1 10 ", "apchain n recm 12 0 2 1 11 ", "apchain n recm 12 2 1 1 f ",
      "apchain n ov2 2 0 1 1 11 "] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  -- a null `mi_malloc`, a zero-size one, both frees of a raw block; each
  -- panic entry point; `lean_inc` of multi-threaded, persistent and
  -- overflowing counts; completed thunks and tasks holding an object, at
  -- every kind of count; RC runs with cold drops and a surviving cycle
  for p in ["malloc ffffffffffffffff 0 - ", "malloc 0 ", "mifree f ", "mifree s ", "panic oom ",
      "panic overflow ", "panic internal ", "panic mulchecked ", "panic addchecked ",
      "panic allocobject ", "incobj -1 ", "incobj 0 ", "incobj 2147483647 ", "tget t 2 ",
      "tget t -1 ", "tget t 0 ", "taskget t 2 ", "taskget t -1 ", "taskget t 0 "] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  unless lines.any fun l => l.startsWith "malloc 0 " && (l.splitOn " ")[2]? != some "0" do
    bad := bad ++ ["no zero-size mi_malloc record"]
  for sz in [0x1, 0x7, 0x8, 0x18, 0x64, 0x400, 0x1000, 0x11170, 0x100000] do
    unless lines.any fun l => l.startsWith s!"malloc {hexs sz} " && (l.splitOn " ")[2]? != some "0" do
      bad := bad ++ [s!"no successful mi_malloc({sz}) record"]
  for p in [" c0/", " c1/"] do
    unless lines.any fun l => l.startsWith "rcrun " && (l.splitOn p).length > 1 do
      bad := bad ++ [s!"no rcrun step {p}"]
  unless lines.any (·.startsWith "rcrun c.1.0.n1,c.2.0.n2,c.1.0.n1 ") do
    bad := bad ++ ["no rcrun record of a cycle"]
  -- markings through both helpers: lean_mark_mt stopping at a shared and
  -- at a persistent child, freezing a large and an overflowed count, and
  -- on a shared root; lean_mark_persistent through a multi-threaded child
  -- and on a persistent root
  for p in ["mark mt c.1.0.n1.n2.s5,", "mark mt c.1.0.n1,c.-3.0.n2,", "mark mt c.1.0.n1,c.0.0.n2,",
      s!"mark mt c.{-Layout.rcStickyDrop}.", s!"mark mt c.{Layout.rcStuckSt}.", "mark mt c.-2.",
      "mark per c.1.0.n1.n2.n3,c.-2.", "mark per c.0.", "mark mt l.1.0.n1.s7,h.1.0.n2.n3,",
      "mark mt c.1.0.n1.n2.n3,h.1.0.z.n4,h.1.0.n5.z,r.1.0.z,", "mark mt r.1.0.n1,k.1.0.n2,",
      "mark per k.-1.0.n1,h."] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  -- the backing records: each path at each entry count, each graph
  -- call
  for (n, rc) in bkCases do
    let p := if (bkExpect n rc).any (·.1.arg == "-") then s!"bk {n} - " else s!"bk {n} "
    unless lines.any fun l => l.startsWith p &&
        ((l.splitOn " ")[2]?.bind fun d => (parseBk d).map (·.rc)) == (if p.endsWith " - " then none else some rc) do
      bad := bad ++ [s!"no bk {n} record at count {rc}"]
  for n in ["deepcopy", "deepcopy.held", "share", "share.held", "sharestate", "sharestate.held",
      "compact", "compact.held"] do
    unless lines.any (·.startsWith s!"bkg {n} ") do bad := bad ++ [s!"no record starting bkg {n} "]
  for p in ["bkgstate sharestate ", "bkgstate sharestate.held ", "bktask "] do
    unless lines.any (·.startsWith p) do bad := bad ++ [s!"no record starting {p}"]
  for w in ["1", "b", "ffffffffffffffff"] do
    unless lines.contains s!"incscalar {w}" do bad := bad ++ [s!"no incscalar {w} record"]
  return bad

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: contractcheck OUT"; return 2
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let bad := lines.filterMap checkLine ++ checkMallocs lines ++ coverage lines
  for b in bad do IO.eprintln s!"contractcheck: {b}"
  let n := (lines.filter (· != "")).length
  IO.println s!"contractcheck: {n} runtime calls, {bad.length} failures"
  return if bad.isEmpty && n > 0 then 0 else 1
