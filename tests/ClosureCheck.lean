/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.CallCheck

/-!
# `closurecheck`: compiled closures' calls against the operation rules

`closurecheck [--panics] TRACE` reads the trace `fixtures/closures.c`
writes of calls of compiled closures' code (the operation rules' third stage) and
checks each call against the operation rules (`CallRules.lean`), by
replaying it on `CallCheck.CS`:
- the entry: the objects the arguments and the driver's kept objects
  reach decode, each `ObjAt` its dumped bytes with the runtime's extent,
  they are a closed and disjoint heap (`EncodesList`), and every argument
  that is not a tagged scalar is one of them; each
  count is single-threaded or persistent, and a single-threaded one
  covers the references the entry assumes (the
  call's tokens, the references from the entry objects, and the
  driver's own), so the handoff supplied the ownership the replay
  starts from; the caller's reserved blocks (an exclusive over-applied
  closure's, which `apply_oversat` keeps allocated through the first
  body call) each decode as a closure of their size with count 1, apart
  from the entry's storage, and are the view's pending blocks
  (`OverCall`'s retired block); the entry state is `CallCheck.entryCS`
  (`CallState.entry` of the arguments, the objects' blocks as the
  allocator's, the reserved blocks pending);
- each traced operation becomes the step `CallCheck.Act` it is
  (`lean_inc_ref_n` a `retain`; a `lean_dec_ref` (`lean_dec`, and the
  compiler's `lean_dec_ref_known`, logged as one) a `drop`, or a
  `dropFree` when the replayed count is exhausted, whose deleted objects
  must be exactly the blocks the allocator freed inside it, each with
  its block's size when the free gives one; `lean_del_object` a `free`
  of exactly its block; `lean_alloc_ctor` and `lean_alloc_closure` an
  `alloc`); an allocation helper's writes into its new block become an
  `init` of the bytes the snapshot after it shows there, and no block
  changes otherwise but through the stores; a block becomes an object (`publish`) when an
  operation names it or the call returns, the blocks it refers to first
  (a cycle among them is rejected);
- each store is replayed where it happens, with the value the trace
  logs: into a block as an `init` of that slot (a block's slots must
  each have been stored into since its allocation before it is
  published), into a constructor the call holds exclusively (a reused
  one: `lean_ctor_set` at one of its fields, `lean_ctor_set_tag`) as an
  in-place `write`; a reference the call drops, or stores into a
  reused constructor, without a token for it, one it took out of such an object's field without a
  count change (`ExpandResetReuse`'s reuse), is first moved out of the
  one slot holding it by a `write` of a tagged scalar there, the
  convention `CallRules.lean` gives: until the code sets that slot, its
  observed bytes must still be the old word, its object still
  exclusive, and it must be set before the return;
- every operation has a snapshot right before and after it, and a
  return or end right before it, and is the call's last record (a
  terminal panic followed only by the snapshot at the process's exit,
  which must show the tracked bytes unchanged); at
  every snapshot the replayed state's bytes are the observed ones at
  every tracked byte (the entry objects', the reserved blocks' and the
  allocated blocks'), but a slot whose reference the code moved out and
  has not set yet, which must still hold its old word (the replay has
  the tagged scalar it projects there), every tracked
  region is in it, and only the bytes the entry dump did not read
  (a closure's padding) may be unread; so the observed run, at those
  bytes, is the replayed one;
- the replay is accepted step by step (`CallCheck.CS.run`), which is a
  `LegalRun` (`CallCheck.CS.run_sound`); a return of `r` then holds
  exactly the reference to `r` and no block (`CallCheck.retB`), so the
  call satisfies `CallPost` for the replayed states
  (`CallCheck.callPost_ok_of_check`), and the runtime must then free
  each reserved block, with its size, right after the return
  (`FreeRetired`); an end (out of memory at a positive size, the
  allocator's refused request equal to the helper's, or, with `--panics`, a terminal panic: a trace that
  stops at a `panic` but for the snapshot at the process's exit, which
  shows the tracked bytes unchanged) satisfies it as an abort, and no
  call follows it
  (`CallCheck.callPost_abort_of_check`).
An allocation or free by the runtime inside the call that no traced
helper accounts for, a panic that returns, or any other record is
rejected. Each accepted call's steps are printed with
what each is of (`steps:`), for scripts/closures.sh to compare with the
fixtures' expected ones.
-/

open LeanObjectModel CallCheck

namespace ClosureCheck

def hexVal (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

/-- Hex bytes, `--` for one not read (as `fixturecheck`'s). -/
def hexBytes (s : String) : Option (Array (Option UInt8)) := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := #[]
  for i in [0:cs.size / 2] do
    if cs[2*i]! == '-' && cs[2*i+1]! == '-' then out := out.push none; continue
    let some v := hexVal (String.ofList [cs[2*i]!, cs[2*i+1]!]) | return none
    out := out.push (some (UInt8.ofNat v))
  return some out

/-- A dumped object or block. -/
structure DObj where
  addr : Nat
  size : Nat
  scalars : Nat
  bytes : Array (Option UInt8)

/-- The dumped bytes of `objs`, and nothing else. -/
def reader (objs : List DObj) : ByteReader := fun a =>
  objs.findSome? fun o => if o.addr ≤ a ∧ a < o.addr + o.bytes.size then (o.bytes[a - o.addr]?).join else none

/-- Decode an object from its bytes, as the runtime lays it out (as
`fixturecheck`'s `decode`, for the kinds a closure fixture passes or
allocates). -/
def decode (o : DObj) : Option Obj := do
  let slice (a b : Nat) : Option (List UInt8) :=
    if a ≤ b ∧ b ≤ o.bytes.size then (o.bytes.extract a b).toList.mapM id else none
  let le (off n : Nat) : Option Nat := (slice off (off + n)).map ofLeBytes
  let rc32 ← le 0 4
  let rc : Int := if rc32 < 2 ^ 31 then rc32 else (rc32 : Int) - 2 ^ 32
  let hdr : ObjHdr := ⟨rc, ← le 4 2, ← le 6 1, ← le 7 1⟩
  if hdr.tag ≤ Layout.maxCtorTag then
    let n := hdr.other
    let objs ← (List.range n).mapM fun i => le (8 + 8 * i) 8
    let sc ← slice (8 + 8 * n) (8 + 8 * n + o.scalars)
    return (hdr, .ctor objs sc)
  else if hdr.tag = Layout.tagArray then
    let size ← le 8 8
    if o.bytes.size < 24 + 8 * size then none
    let elems ← (List.range size).mapM fun i => le (24 + 8 * i) 8
    return (hdr, .array (← le 16 8) elems)
  else if hdr.tag = Layout.tagScalarArray then
    let size ← le 8 8
    if o.bytes.size < 24 + size * hdr.elemSize then none
    return (hdr, .sarray (← le 16 8) (← slice 24 (24 + size * hdr.elemSize)))
  else if hdr.tag = Layout.tagString then
    let size ← le 8 8
    if size = 0 then none
    return (hdr, .string (← le 16 8) (← le 24 8) (← slice 32 (32 + size - 1)))
  else if hdr.tag = Layout.tagClosure then
    let n ← le 18 2
    return (hdr, .closure (← le 8 8) (← le 16 2) (← (List.range n).mapM fun i => le (24 + 8 * i) 8))
  else none

/-- A record of a call. -/
inductive Ev where
  | snap (mem : List (Nat × Array (Option UInt8)))
  | inc (a n : Nat)
  /-- A drop, and the blocks freed inside it (address, and the size a
  sized free passed). -/
  | dec (a : Nat) (freed : List (Nat × Option Nat))
  /-- `lean_del_object`, and the blocks freed inside it. -/
  | free (a : Nat) (freed : List (Nat × Option Nat))
  | alloc (p n ss : Nat)
  /-- A store of `len` bytes at offset `off` of `a` (8: a slot, 1: the
  tag), of the value `v`, by a helper of the kind `kind` (`ctor`,
  `closure`, `tag`). -/
  | store (a off len v : Nat) (kind : String)
  | hidden (what : String)
  | panic
  | panicAlloc (p : Nat)
  | panicFree (p : Nat)
  | panicReturned
  | ret (r : Nat)
  /-- The allocator refused a request of `n` bytes inside an allocation
  helper requesting `req`. -/
  | oom (req n : Nat)
  deriving Inhabited

def Ev.isSnap : Ev → Bool
  | .snap _ => true
  | _ => false

/-- A traced call. -/
structure Call where
  fixture : String
  fn : String
  args : List Nat := []
  keeps : List Nat := []
  objs : List DObj := []
  /-- The caller's reserved blocks during the call (an over-applied
  exclusive closure's). -/
  reserved : List DObj := []
  evs : Array Ev := #[]
  /-- The reserved blocks the runtime freed after the call, with the size
  it passed (`none`: an unsized free). -/
  released : List (Nat × Option Nat) := []

def parse (text : String) : Except String (List Call) := do
  let mut calls : Array Call := #[]
  let mut fixture := ""
  let push (calls : Array Call) (f : Call → Except String Call) : Except String (Array Call) := do
    let some c := calls.back? | throw "a record outside a call"
    return calls.pop.push (← f c)
  let ev (calls : Array Call) (e : Ev) : Except String (Array Call) :=
    push calls fun c => pure { c with evs := c.evs.push e }
  for line in text.splitOn "\n" do
    let bad : Except String Unit := throw s!"bad line {line.take 60}"
    match line.splitOn " " with
    | ["fixture", n] => fixture := n
    | ["call", fn] => calls := calls.push { fixture, fn }
    | ["arg", w] =>
      let some w := hexVal w | bad
      calls ← push calls fun c =>
        if c.evs.isEmpty && c.objs.isEmpty && c.keeps.isEmpty then pure { c with args := c.args ++ [w] }
        else throw s!"an argument after the entry objects: {line}"
    | ["keep", w] =>
      let some w := hexVal w | bad
      calls ← push calls fun c => if c.evs.isEmpty && c.objs.isEmpty then pure { c with keeps := c.keeps ++ [w] }
        else throw s!"a kept object after the entry objects: {line}"
    | ["obj", a, n, ss, bs] =>
      let (some a, some n, some ss, some bs) := (hexVal a, hexVal n, hexVal ss, hexBytes bs) | bad
      calls ← push calls fun c => if c.evs.isEmpty then pure { c with objs := c.objs ++ [⟨a, n, ss, bs⟩] }
        else throw s!"an entry object after an operation: {line.take 40}"
    | ["snap"] => calls ← ev calls (.snap [])
    | ["mem", a, bs] =>
      let (some a, some bs) := (hexVal a, hexBytes bs) | bad
      calls ← push calls fun c => match c.evs.back? with
        | some (.snap m) => pure { c with evs := c.evs.pop.push (.snap (m ++ [(a, bs)])) }
        | _ => throw s!"a mem record outside a snapshot: {line.take 40}"
    | ["op", "inc", a, n] =>
      let (some a, some n) := (hexVal a, hexVal n) | bad
      calls ← ev calls (.inc a n)
    | ["op", "dec", a] => let some a := hexVal a | bad
                          calls ← ev calls (.dec a [])
    | ["op", "free", a] => let some a := hexVal a | bad
                           calls ← ev calls (.free a [])
    | ["op", "freed", p, n] =>
      let some p := hexVal p | bad
      let n ← if n == "-" then pure none else match hexVal n with
        | some n => pure (some n) | none => throw s!"bad line {line.take 60}"
      calls ← push calls fun c => match c.evs.back? with
        | some (.dec a fs) => pure { c with evs := c.evs.pop.push (.dec a (fs ++ [(p, n)])) }
        | some (.free a fs) => pure { c with evs := c.evs.pop.push (.free a (fs ++ [(p, n)])) }
        | _ => throw s!"a free outside a drop: {line.take 40}"
    | ["op", "alloc", p, n, ss] =>
      let (some p, some n, some ss) := (hexVal p, hexVal n, hexVal ss) | bad
      calls ← ev calls (.alloc p n ss)
    | ["op", "store", a, off, v, k] =>
      let (some a, some off, some v) := (hexVal a, hexVal off, hexVal v) | bad
      unless k == "ctor" || k == "closure" do bad
      calls ← ev calls (.store a off 8 v k)
    | ["op", "tag", a, t] =>
      let (some a, some t) := (hexVal a, hexVal t) | bad
      calls ← ev calls (.store a 7 1 t "tag")
    | "op" :: "hidden" :: rest => calls ← ev calls (.hidden (" ".intercalate rest))
    | ["panic"] => calls ← ev calls .panic
    | ["op", "panic", "alloc", p, _] => let some p := hexVal p | bad
                                        calls ← ev calls (.panicAlloc p)
    | ["op", "panic", "free", p] => let some p := hexVal p | bad
                                    calls ← ev calls (.panicFree p)
    | ["op", "panic", "returned"] => calls ← ev calls .panicReturned
    | ["ret", r] => let some r := hexVal r | bad
                    calls ← ev calls (.ret r)
    | ["end", "oom", req, n] =>
      let (some req, some n) := (hexVal req, hexVal n) | bad
      calls ← ev calls (.oom req n)
    | ["reserved", a, n, bs] =>
      let (some a, some n, some bs) := (hexVal a, hexVal n, hexBytes bs) | bad
      calls ← push calls fun c => if c.evs.isEmpty then pure { c with reserved := c.reserved ++ [⟨a, n, 0, bs⟩] }
        else throw s!"a reserved block after an operation: {line.take 40}"
    | ["released", a, n] =>
      let some a := hexVal a | bad
      let n ← if n == "-" then pure none else match hexVal n with
        | some n => pure (some n) | none => throw s!"bad line {line.take 60}"
      calls ← push calls fun c => match c.evs.back? with
        | some (.ret _) => pure { c with released := c.released ++ [(a, n)] }
        | _ => throw s!"a release not right after a return: {line.take 40}"
    | [""] => pure ()
    | _ => throw s!"unparsed line {line.take 60}"
  return calls.toList

/-- The replay of a call so far: the state, the steps taken (latest
first), the blocks' scalar-area sizes, the tracked regions with the
bytes the entry dump read of each (`none` for a block, all of whose
bytes are read), and the blocks allocated. -/
structure Replay where
  c : CS
  acts : List Act := []
  ss : List (Nat × Nat) := []
  regions : List (Nat × Nat × Option (Array (Option UInt8))) := []
  fresh : List Nat := []
  /-- The stores, for the call's signature: address, offset, length,
  value. -/
  allStores : List (Nat × Nat × Nat × Nat) := []
  /-- The slots stored into since each block's allocation. -/
  inits : List (Nat × Nat) := []
  /-- The slots of objects the call holds exclusively whose references
  it took out without a count change (written a tagged scalar in the
  replay) and has not set since, with the word they still hold. -/
  moved : List (Nat × Nat × Nat) := []

abbrev M := StateT Replay (Except String)

def step (a : Act) (what : String) : M Unit := do
  let r ← get
  match r.c.step a with
  | some c' => set { r with c := c', acts := a :: r.acts }
  | none => throw s!"{what}: the rules reject {repr a}"

def isRaw (p : Nat) : M (Option Nat) := do
  return ((← get).c.raw.find? (·.1 = p)).map (·.2)

/-- Publish the block at `p` as the object its bytes hold, the blocks it
refers to first (`path`: the blocks being published, a cycle among which
no publication order builds). -/
partial def publish (p : Nat) (what : String) (path : List Nat := []) : M Unit := do
  let some n ← isRaw p | return
  if p ∈ path then throw s!"{what}: the blocks {path} refer to each other"
  let r ← get
  let ss := (r.ss.lookup p).getD 0
  let bytes := (List.range n).toArray.map fun i => r.c.bytes (p + i)
  let some o := decode ⟨p, n, ss, bytes⟩ | throw s!"{what}: the block at {p} decodes to no object"
  -- every reference slot was stored into: an allocation leaves them unset
  let slots : List Nat := match o.2 with
    | .ctor objs _ => (List.range objs.length).map (8 + 8 * ·)
    | .closure _ _ fixed => (List.range fixed.length).map (24 + 8 * ·)
    | _ => []
  for off in slots do
    unless r.inits.contains (p, off) do
      throw s!"{what}: the slot at offset {off} of the block at {p} is published without a store into it"
  for q in o.2.refs do
    publish q what (p :: path)
  step (.publish p o) s!"{what}: publish at {p}"

/-- What may have changed a block since the last snapshot. -/
inductive Writable where
  /-- nothing (a count helper) -/
  | none
  /-- the code's stores, at their slots -/
  | stores
  /-- anything inside the block (the helper that allocated it) -/
  | any

/-- Bring the blocks to the snapshot's bytes (`init`), those `writable`
allows (the code's stores are replayed as they happen), and compare
every tracked byte: each region is in the snapshot with its size, and a
byte is unread only where the entry dump did not read it; a slot moved
out and not yet set holds its old word, its object still exclusive. Right after a count helper no block
may have changed, and right after an allocation only the new one (the
helper's own writes). -/
def snapshot (mem : List (Nat × Array (Option UInt8))) (writable : Nat → Writable) (what : String) :
    M Unit := do
  let r ← get
  for (a, n, dumped) in r.regions do
    let some bs := mem.lookup a | throw s!"{what}: the snapshot omits the region at {a}"
    if bs.size != n then throw s!"{what}: the snapshot has {bs.size} bytes at {a}, not {n}"
    for i in [0:n] do
      if bs[i]!.isNone ∧ (dumped.map (·[i]!.isSome)).getD true then
        throw s!"{what}: byte {a + i} of a tracked region not read"
  unless (mem.map (·.1)).Nodup do throw s!"{what}: a region twice in the snapshot"
  for (p, n) in r.c.raw do
    let some bs := mem.lookup p | throw s!"{what}: the snapshot omits the block at {p}"
    let some bs := (bs.toList.mapM id) | throw s!"{what}: a byte of the block at {p} not read"
    if bs.length != n then throw s!"{what}: the block at {p} has {bs.length} bytes, not {n}"
    let cur := (← get).c.bytes
    let changed := (List.range n).filter fun i => cur (p + i) != bs[i]?
    unless changed.isEmpty do
      match writable p with
      | .none => throw s!"{what}: the block at {p} changed inside a helper that may not write it"
      | .stores =>
        -- between helpers the code writes a block only through its
        -- stores, which the replay has made
        throw s!"{what}: byte {changed.head!} of the block at {p} changed without a store into it"
      | .any => pure ()
      step (.init p bs) s!"{what}: init at {p}"
  let c := (← get).c
  let moved := (← get).moved
  -- a slot moved out still holds its old word, in an object still held
  -- exclusively
  for (x, off, w) in moved do
    let some o := c.heap.lookup x | throw s!"{what}: the object at {x} with a slot moved out is gone"
    unless o.1.rc = 1 do throw s!"{what}: the object at {x} with a slot moved out is no longer exclusive"
    let some obs := mem.lookup x | throw s!"{what}: the snapshot omits the object at {x}"
    unless (List.range 8).all (fun i => obs[off + i]?.join == some (leBytes 8 w)[i]!) do
      throw s!"{what}: the slot at offset {off} of {x}, moved out, does not hold its old word"
  for (a, bs) in mem do
    unless r.regions.any (·.1 = a) do throw s!"{what}: the snapshot has an untracked region at {a}"
    for i in [0:bs.size] do
      if moved.any fun (q, off, _) => q = a ∧ off ≤ i ∧ i < off + 8 then continue
      if let some v := bs[i]! then
        if c.bytes (a + i) != some v then
          throw s!"{what}: byte {a + i} is {v}, the replayed state's {c.bytes (a + i)}"

/-- A reference the code drops or stores without holding a token for
it: one it took out of a constructor it holds exclusively without a
count change (a reused object's field, `ExpandResetReuse`). The replay
first writes a tagged scalar into that slot, which moves the reference
to the call (the projection `CallRules.lean` describes); the slot's
observed bytes keep the old word until the code sets it. The slot must
be the only one of such an object holding the reference: which one the
code took it from is not traced. -/
def moveOut (a : Nat) (what : String) : M Unit := do
  let c := (← get).c
  if decide (IsScalar a) ∨ 0 < heldFn c.held a then return
  let cands := c.heap.flatMap fun (x, o) => match o.2 with
    | .ctor objs sc =>
      if o.1.rc = 1 ∧ 0 < heldFn c.held x then
        ((List.range objs.length).filter (objs[·]? = some a)).map fun i => (x, o, objs, sc, i)
      else []
    | _ => []
  let (x, o, objs, sc, i) ← match cands with
    | [] => return
    | [k] => pure k
    | _ => throw s!"{what}: {a} could have been taken out of {cands.length} slots"
  let off := 8 + 8 * i
  let mut bs : List UInt8 := []
  for k in [0:o.extent] do
    let some v := c.bytes (x + k) | throw s!"{what}: byte {x + k} of the object at {x} not known"
    bs := bs ++ [v]
  let bs' := bs.take off ++ leBytes 8 1 ++ bs.drop (off + 8)
  step (.write x bs' (o.1, .ctor (objs.set i 1) sc)) s!"{what}: the slot at offset {off} of {x} moved out"
  modify fun r => { r with moved := (x, off, a) :: r.moved }

/-- The replayed bytes of `n` bytes at `a`, with `len` bytes of the word
`v` at `off`. -/
def withWord (a n off len v : Nat) (what : String) : M (List UInt8) := do
  let c := (← get).c
  let mut bs : List UInt8 := []
  for k in [0:n] do
    let some b := c.bytes (a + k) | throw s!"{what}: byte {a + k} not known"
    bs := bs ++ [b]
  return bs.take off ++ leBytes len v ++ bs.drop (off + len)

/-- The blocks a drop or free freed, as the allocator saw them, are the
objects the replay freed (`gone`), each freed with its block's size when
the free passes one; they are no longer tracked. -/
def checkFreed (gone : List Nat) (freed : List (Nat × Option Nat)) (blocks : List (Nat × Nat)) (what : String) :
    M Unit := do
  let fs := freed.map (·.1)
  unless fs.Nodup ∧ fs.all (· ∈ gone) ∧ gone.all (· ∈ fs) do
    throw s!"{what}: the allocator freed {fs}, the replayed step {gone}"
  for (p, n) in freed do
    if let some n := n then
      unless (p, n) ∈ blocks do throw s!"{what}: the block at {p} freed with the size {n}"
  modify fun r => { r with regions := r.regions.filter (·.1 ∉ gone),
                           moved := r.moved.filter (·.1 ∉ gone) }

/-- How a call ended. -/
inductive Ending where
  | ret (r : Nat)
  | abort (why : CallEnd)

/-- A `panic` at index `k` is terminal: only the snapshot taken at the
process's exit follows it (the runtime made no allocation or free inside
the call as it reported it, and did not return). -/
def terminalPanic (evs : Array Ev) (k : Nat) : Bool := k + 2 = evs.size ∧ evs[k + 1]!.isSnap

def replay (panics : Bool) (cl : Call) : M Ending := do
  let evs := cl.evs
  for k in [0:evs.size] do
    let e := evs[k]!
    let what := s!"{cl.fixture} {cl.fn} record {k + 1}"
    let after := k > 0 && evs[k - 1]!.isSnap
    let before := k + 1 < evs.size && evs[k + 1]!.isSnap
    let last := k + 1 = evs.size
    let needs (b : Bool) (s : String) : M Unit := unless b do throw s!"{what}: {s}"
    match e with
    | .snap m =>
      let prev := if k = 0 then none else some evs[k - 1]!
      let writable : Nat → Writable := match prev with
        | some (.inc ..) | some (.dec ..) | some (.free ..) | some .panic => fun _ => .none
        | some (.alloc p ..) => fun q => if q = p then .any else .none
        | _ => fun _ => .stores
      snapshot m writable what
    | .inc a n =>
      needs (after && before) "an operation without a snapshot before and after it"
      publish a what; step (.retain a n) what
    | .dec a freed =>
      needs (after && before) "an operation without a snapshot before and after it"
      publish a what
      moveOut a what
      let c := (← get).c
      let some o := c.heap.lookup a | throw s!"{what}: a drop of {a}, which is no object of the call"
      if decRef o.1.rc = none then
        step (.dropFree a) what
        let c' := (← get).c
        checkFreed ((c.heap.map (·.1)).filter fun q => !(c'.heap.any (·.1 = q))) freed c.blocks what
      else
        unless freed.isEmpty do throw s!"{what}: the allocator freed {freed.map (·.1)}, the replayed step []"
        step (.drop a) what
    | .free a freed =>
      needs (after && before) "an operation without a snapshot before and after it"
      publish a what
      let c := (← get).c
      step (.free a) what
      checkFreed [a] freed c.blocks what
    | .alloc p n ss =>
      needs (after && before) "an operation without a snapshot before and after it"
      step (.alloc p n) what
      modify fun r => { r with ss := (p, ss) :: r.ss, regions := r.regions ++ [(p, n, none)],
                               fresh := p :: r.fresh, inits := r.inits.filter (·.1 ≠ p) }
    | .store a off len v kind =>
      match ← isRaw a with
      | some n =>
        let slot := kind = "ctor" ∧ 8 ≤ off ∨ kind = "closure" ∧ 24 ≤ off ∨ kind = "tag" ∧ off = 7
        unless slot ∧ off + len ≤ n do throw s!"{what}: a store at offset {off} of the {n}-byte block at {a}"
        step (.init a (← withWord a n off len v what)) s!"{what}: the store at {a}"
        modify fun r => { r with inits := (a, off) :: r.inits }
      | none =>
        -- an object the call holds exclusively: a reused constructor
        if kind ≠ "tag" then moveOut v what
        let c := (← get).c
        let some o := c.heap.lookup a | throw s!"{what}: a store into {a}, which is no block or object of the call"
        unless 0 < heldFn c.held a do
          throw s!"{what}: a store into {a}, which the call does not hold"
        unless o.1.rc = 1 do
          throw s!"{what}: a store into {a}, which is shared"
        let .ctor objs sc := o.2 | throw s!"{what}: a store into {a}, which is not a constructor"
        let o' ← if kind = "tag" then pure ({ o.1 with tag := v }, o.2)
          else if kind = "ctor" ∧ 8 ≤ off ∧ off % 8 = 0 ∧ off < 8 + 8 * objs.length then
            pure (o.1, .ctor (objs.set ((off - 8) / 8) v) sc)
          else throw s!"{what}: a store at offset {off} of the constructor at {a}, not one of its fields"
        step (.write a (← withWord a o.extent off len v what) o') s!"{what}: the store at {a}"
        modify fun r => { r with moved := r.moved.filter fun (q, f, _) => !(q = a ∧ f = off) }
      modify fun r => { r with allStores := (a, off, len, v) :: r.allStores }
    | .hidden w => throw s!"{what}: the runtime's {w} inside the call"
    | .panic =>
      needs after "a panic without a snapshot before it"
      unless terminalPanic evs k do
        throw s!"{what}: a panic followed by more than the snapshot at the exit (it returned, or the runtime acted inside the call)"
      unless panics do throw s!"{what}: a terminal panic under a policy without panics"
      -- the exit's snapshot: nothing changed since the one before the panic
      if let .snap m := evs[k + 1]! then snapshot m (fun _ => .none) s!"{what} (at the exit)"
      return .abort .panic
    | .panicAlloc _ | .panicFree _ => throw s!"{what}: the runtime's allocation or free inside the call as it reports a panic"
    | .panicReturned => throw s!"{what}: a panic that returns runs lean_panic_fn inside the call"
    | .ret r =>
      needs (after && last) "a return without a snapshot before it, or not the call's last record"
      while true do
        let some (p, _) := (← get).c.raw.head? | break
        publish p what
      unless (← get).moved.isEmpty do
        throw s!"{what}: the slots {(← get).moved} moved out of objects and never set"
      unless retB (← get).c r do
        throw s!"{what}: the return of {r} does not hold exactly its reference with no block"
      return .ret r
    | .oom req n =>
      -- (lean_internal_panic_out_of_memory leaves through `_exit`: no
      -- snapshot at the exit can be taken)
      needs (after && last) "an end without a snapshot before it, or not the call's last record"
      unless 0 < n do throw s!"{what}: out of memory at a request of 0 bytes"
      unless req = n do throw s!"{what}: the allocator refused {n} bytes, the helper requested {req}"
      unless n ≤ oomMax A do throw s!"{what}: out of memory at {n} bytes, past the largest block (a size rejection)"
      return .abort (.outOfMemory n)
  throw s!"{cl.fixture} {cl.fn}: the call did not end"

/-- Check one call; the steps of the accepted replay, and their targets
(an argument's index, `new` for a block of the call, or `other`). -/
def checkCall (panics : Bool) (cl : Call) : Except String (Ending × List Act × List String) := do
  let rd := reader (cl.objs ++ cl.reserved)
  -- every dumped byte is a coordinate of the replay's profile
  -- (`ByteReader.Within`, part of `AllocView.WF A`)
  for o in cl.objs ++ cl.reserved do
    unless o.addr + o.bytes.size ≤ A.top do
      throw s!"{cl.fixture} {cl.fn}: the bytes dumped at {o.addr} reach past the profile's top"
  let mut heap : List (Nat × Obj) := []
  for o in cl.objs do
    let some obj := decode o | throw s!"{cl.fixture} {cl.fn}: cannot decode the entry object at {o.addr}"
    unless decide (ObjAt A rd o.addr obj) do
      throw s!"{cl.fixture} {cl.fn}: the entry object at {o.addr} is not ObjAt its bytes"
    unless obj.extent = o.size do
      throw s!"{cl.fixture} {cl.fn}: extent {obj.extent} but lean_object_byte_size {o.size} at {o.addr}"
    heap := heap ++ [(o.addr, obj)]
  unless (heap.map (·.1)).Nodup do throw s!"{cl.fixture} {cl.fn}: an entry object twice"
  -- the entry heap is closed and disjoint, so `Encodes` holds of it
  -- (`encodes_ofList_iff`)
  unless decide (EncodesList A heap rd) do
    throw s!"{cl.fixture} {cl.fn}: the entry objects are not a closed, disjoint heap"
  for w in cl.args ++ cl.keeps do
    unless decide (IsScalar w) ∨ heap.any (·.1 = w) do
      throw s!"{cl.fixture} {cl.fn}: the argument or kept object {w} is not a dumped object"
  -- The handoff supplied the ownership the entry state assumes: a
  -- single-threaded count covers the call's tokens, the references from
  -- the entry objects and the driver's own.
  for (a, o) in heap do
    if o.1.rc < 0 then
      throw s!"{cl.fixture} {cl.fn}: a multi-threaded count at {a}, outside the fixtures' domain"
    if 0 < o.1.rc then
      let need := argRefs cl.args a + (heap.map fun q => q.2.2.refs.count a).sum + cl.keeps.count a
      unless need ≤ o.1.rc.toNat do
        throw s!"{cl.fixture} {cl.fn}: the count {o.1.rc} at {a} is below the {need} references the entry assumes"
  let blocks := heap.map fun (a, o) => (a, o.extent)
  -- A reserved block is live at the call: an exclusive closure's bytes,
  -- of its extent, apart from the objects and from each other.
  let mut pending : List (Nat × Nat) := []
  for b in cl.reserved do
    let some o := decode b | throw s!"{cl.fixture} {cl.fn}: the reserved block at {b.addr} decodes to no object"
    let isClosure : Bool := match o.2 with | .closure .. => true | _ => false
    unless isClosure ∧ o.1.rc = 1 ∧ o.extent = b.size do
      throw s!"{cl.fixture} {cl.fn}: the reserved block at {b.addr} is not a live exclusive closure of its size"
    unless decide (ObjAddrOK A b.addr b.size) do
      throw s!"{cl.fixture} {cl.fn}: the reserved block at {b.addr} is not at an object address of the profile"
    unless apartB ⟨heap, pending, blocks, rd, [], []⟩ b.addr b.size do
      throw s!"{cl.fixture} {cl.fn}: the reserved block at {b.addr} overlaps the entry's storage"
    pending := pending ++ [(b.addr, b.size)]
  let c0 := entryCS cl.args heap pending blocks rd
  let (ending, r) ← (replay panics cl).run
    { c := c0, regions := (cl.objs ++ cl.reserved).map fun o => (o.addr, o.bytes.size, some o.bytes) }
  let acts := r.acts.reverse
  -- The hypotheses of `callPost_ok_of_check` / `callPost_abort_of_check`,
  -- decided on the whole run from the entry state.
  let some cs := c0.run acts | throw s!"{cl.fixture} {cl.fn}: the run is not accepted from the entry"
  match ending with
  | .ret r =>
    unless retB (lastOr c0 cs) r do throw s!"{cl.fixture} {cl.fn}: the run does not end as a return"
    -- each reserved block, its bytes unchanged at every snapshot (it is
    -- a tracked region the replay does not write), freed after the call
    -- with its size
    unless cl.released.map (fun (a, n) => (a, n.getD 0)) == pending ∧ cl.released.all (·.2.isSome) do
      throw s!"{cl.fixture} {cl.fn}: the reserved blocks {pending} are released as {cl.released}"
  | .abort _ =>
    unless cl.released.isEmpty do throw s!"{cl.fixture} {cl.fn}: a release after an abort"
  let target (a : Nat) : String :=
    match cl.args.idxOf? a, cl.keeps.idxOf? a, (cl.objs.map (·.addr)).idxOf? a with
    | some i, _, _ => s!"@{i}"
    | none, some i, _ => s!"@k{i}"
    | none, none, some i => if a ∈ r.fresh then "@new" else s!"@o{i}"
    | none, none, none => if decide (IsScalar a) then s!"#{a}" else if a ∈ r.fresh then "@new" else "@other"
  let stores := r.allStores.reverse.map fun (p, off, len, v) =>
    if len = 1 then s!"tag{target p}={v}" else s!"store{target p}+{off}={target v}"
  let sig := (· ++ stores) <| acts.map fun
    | .retain a n => s!"retain{target a}x{n}" | .drop a => s!"drop{target a}" | .alloc _ n => s!"alloc{n}"
    | .init .. => "init" | .publish p _ => s!"publish{target p}"
    | .dropFree a => s!"dropFree{target a}" | .write a .. => s!"write{target a}" | .free a => s!"free{target a}"
  return (ending, acts, sig)

def kind : Act → String
  | .retain .. => "retain" | .drop .. => "drop" | .alloc .. => "alloc" | .init .. => "init"
  | .publish .. => "publish" | .dropFree .. => "freeing drop" | .write .. => "write" | .free .. => "free"

end ClosureCheck

open ClosureCheck in
def main (args : List String) : IO UInt32 := do
  let (panics, path) ← match args with
    | ["--panics", p] => pure (true, p)
    | [p] => pure (false, p)
    | _ => IO.eprintln "usage: closurecheck [--panics] TRACE"; return 2
  let calls ← match parse (← IO.FS.readFile path) with
    | .ok cs => pure cs
    | .error e => IO.eprintln s!"closurecheck: {e}"; return 1
  let mut bad := 0
  let mut rets := 0
  let mut aborts := 0
  let mut counts : List (String × Nat) := []
  let mut ended := false
  for cl in calls do
    if ended then
      IO.eprintln s!"closurecheck: {cl.fixture} {cl.fn}: a call after one that ended the process"
      bad := bad + 1
    match checkCall panics cl with
    | .error e => IO.eprintln s!"closurecheck: {e}"; bad := bad + 1
    | .ok (ending, acts, sig) =>
      match ending with
      | .ret _ => rets := rets + 1
      | .abort why =>
        aborts := aborts + 1
        ended := true
        IO.println s!"closurecheck: {cl.fixture} {cl.fn} ends in {match why with
          | .outOfMemory n => s!"out of memory at {n} bytes" | .sizeRejected n => s!"a size rejection at {n} bytes" | .internal => "internal" | .panic => "a panic"}"
      for a in acts do
        counts := match counts.lookup (kind a) with
          | some n => (kind a, n + 1) :: counts.filter (·.1 != kind a)
          | none => (kind a, 1) :: counts
      IO.println s!"steps: {cl.fixture} {cl.fn}: {" ".intercalate sig}"
  if calls.isEmpty then IO.eprintln "closurecheck: no calls"; bad := bad + 1
  let ops := ", ".intercalate (["retain", "drop", "freeing drop", "alloc", "init", "publish", "write",
    "free"].map fun k =>
    s!"{(counts.lookup k).getD 0} {k}")
  IO.println s!"closurecheck: {calls.length} calls ({rets} returns, {aborts} aborts), steps: {ops}, {bad} failures"
  return if bad = 0 then 0 else 1
