/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.CallCheck

/-!
# `closurecheck`: compiled closures' calls against the operation rules

`closurecheck [--panics] TRACE` reads the trace `fixtures/closures.c`
writes of calls of compiled closures' code (decision 26 b′, stage 3) and
checks each call against the operation rules (`CallRules.lean`), by
replaying it on `CallCheck.CS`:
- the entry: the objects the arguments reach decode, each `ObjAt` its
  dumped bytes with the runtime's extent, and every argument that is not
  a tagged scalar is one of them; the entry state is
  `CallCheck.entryCS` (`CallState.entry` of the arguments, the objects'
  blocks as the allocator's, no pending block);
- each traced operation becomes the step `CallCheck.Act` it is
  (`lean_inc_ref_n` a `retain`, a `lean_dec_ref` that does not free a
  `drop`, `lean_alloc_ctor` and `lean_alloc_closure` an `alloc`); the
  code's writes into its blocks become `init` steps of the bytes a
  snapshot shows there; a block becomes an object (`publish`) when an
  operation names it or the call returns, the blocks it refers to first;
- at every snapshot, before and after each operation, the replayed
  state's bytes are the observed ones at every tracked byte (the entry
  objects' and the blocks'), so the observed run, at those bytes, is the
  replayed one; and every tracked region is in the snapshot;
- the replay is accepted step by step (`CallCheck.CS.run`), which is a
  `LegalRun` (`CallCheck.CS.run_sound`); a return of `r` then holds
  exactly the reference to `r` and no block (`CallCheck.retB`), so the
  call satisfies `CallPost` for the replayed states
  (`CallCheck.callPost_ok_of_check`); an end (out of memory at a
  positive size, or, with `--panics`, a terminal panic: a trace that
  stops after a `panic`) satisfies it as an abort
  (`CallCheck.callPost_abort_of_check`).
A freeing drop, an allocation or free by the runtime inside the call,
or any other record is rejected.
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
    let elems ← (List.range size).mapM fun i => le (24 + 8 * i) 8
    return (hdr, .array (← le 16 8) elems)
  else if hdr.tag = Layout.tagScalarArray then
    let size ← le 8 8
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
  | dec (a : Nat)
  | decFree (a : Nat)
  | alloc (p n ss : Nat)
  | hidden (what : String)
  | panic
  | ret (r : Nat)
  | oom (n : Nat)

/-- A traced call. -/
structure Call where
  fixture : String
  fn : String
  args : List Nat := []
  objs : List DObj := []
  evs : Array Ev := #[]

def parse (text : String) : Except String (List Call) := do
  let mut calls : Array Call := #[]
  let mut fixture := ""
  let push (calls : Array Call) (f : Call → Except String Call) : Except String (Array Call) := do
    let some c := calls.back? | throw "a record outside a call"
    return calls.pop.push (← f c)
  for line in text.splitOn "\n" do
    match line.splitOn " " with
    | ["fixture", n] => fixture := n
    | ["call", fn] => calls := calls.push { fixture, fn }
    | ["arg", w] =>
      let some w := hexVal w | throw s!"bad line {line}"
      calls ← push calls fun c => if c.evs.isEmpty && c.objs.isEmpty then pure { c with args := c.args ++ [w] }
        else throw s!"an argument after the entry objects: {line}"
    | ["obj", a, n, ss, bs] =>
      let (some a, some n, some ss, some bs) := (hexVal a, hexVal n, hexVal ss, hexBytes bs)
        | throw s!"bad line {line.take 40}"
      calls ← push calls fun c => if c.evs.isEmpty then pure { c with objs := c.objs ++ [⟨a, n, ss, bs⟩] }
        else throw s!"an entry object after an operation: {line.take 40}"
    | ["snap"] => calls ← push calls fun c => pure { c with evs := c.evs.push (.snap []) }
    | ["mem", a, bs] =>
      let (some a, some bs) := (hexVal a, hexBytes bs) | throw s!"bad line {line.take 40}"
      calls ← push calls fun c => match c.evs.back? with
        | some (.snap m) => pure { c with evs := c.evs.pop.push (.snap (m ++ [(a, bs)])) }
        | _ => throw s!"a mem record outside a snapshot: {line.take 40}"
    | ["op", "inc", a, n] =>
      let (some a, some n) := (hexVal a, hexVal n) | throw s!"bad line {line}"
      calls ← push calls fun c => pure { c with evs := c.evs.push (.inc a n) }
    | ["op", "dec", a] =>
      let some a := hexVal a | throw s!"bad line {line}"
      calls ← push calls fun c => pure { c with evs := c.evs.push (.dec a) }
    | ["op", "dec", a, "free"] =>
      let some a := hexVal a | throw s!"bad line {line}"
      calls ← push calls fun c => pure { c with evs := c.evs.push (.decFree a) }
    | ["op", "alloc", p, n, ss] =>
      let (some p, some n, some ss) := (hexVal p, hexVal n, hexVal ss) | throw s!"bad line {line}"
      calls ← push calls fun c => pure { c with evs := c.evs.push (.alloc p n ss) }
    | "op" :: "hidden" :: rest =>
      calls ← push calls fun c => pure { c with evs := c.evs.push (.hidden (" ".intercalate rest)) }
    | ["panic"] => calls ← push calls fun c => pure { c with evs := c.evs.push .panic }
    | ["ret", r] =>
      let some r := hexVal r | throw s!"bad line {line}"
      calls ← push calls fun c => pure { c with evs := c.evs.push (.ret r) }
    | ["end", "oom", n] =>
      let some n := hexVal n | throw s!"bad line {line}"
      calls ← push calls fun c => pure { c with evs := c.evs.push (.oom n) }
    | [""] => pure ()
    | _ => throw s!"unparsed line {line.take 60}"
  return calls.toList

/-- The replay of a call so far: the state, the steps taken (latest
first), the blocks' scalar-area sizes and the tracked regions. -/
structure Replay where
  c : CS
  acts : List Act := []
  ss : List (Nat × Nat) := []
  regions : List (Nat × Nat) := []

abbrev M := StateT Replay (Except String)

def step (a : Act) (what : String) : M Unit := do
  let r ← get
  match r.c.step a with
  | some c' => set { r with c := c', acts := a :: r.acts }
  | none => throw s!"{what}: the rules reject {repr a}"

def isRaw (p : Nat) : M (Option Nat) := do
  return ((← get).c.raw.find? (·.1 = p)).map (·.2)

/-- Publish the block at `p` as the object its bytes hold, the blocks it
refers to first. -/
partial def publish (p : Nat) (what : String) : M Unit := do
  let some n ← isRaw p | return
  let r ← get
  let ss := (r.ss.lookup p).getD 0
  let bytes := (List.range n).toArray.map fun i => r.c.bytes (p + i)
  let some o := decode ⟨p, n, ss, bytes⟩ | throw s!"{what}: the block at {p} decodes to no object"
  for q in o.2.refs do
    if q ≠ p then publish q what
  step (.publish p o) s!"{what}: publish at {p}"

/-- Bring the blocks to the snapshot's bytes (`init`), and compare every
tracked byte. -/
def snapshot (mem : List (Nat × Array (Option UInt8))) (what : String) : M Unit := do
  let r ← get
  for (a, n) in r.regions do
    let some bs := mem.lookup a | throw s!"{what}: the snapshot omits the region at {a}"
    if bs.size != n then throw s!"{what}: the snapshot has {bs.size} bytes at {a}, not {n}"
  for (p, n) in r.c.raw do
    let some bs := mem.lookup p | throw s!"{what}: the snapshot omits the block at {p}"
    let some bs := (bs.toList.mapM id) | throw s!"{what}: a byte of the block at {p} not read"
    if bs.length != n then throw s!"{what}: the block at {p} has {bs.length} bytes, not {n}"
    let cur := (← get).c.bytes
    if (List.range n).any fun i => cur (p + i) != bs[i]? then
      step (.init p bs) s!"{what}: init at {p}"
  let c := (← get).c
  for (a, bs) in mem do
    unless r.regions.any (·.1 = a) do throw s!"{what}: the snapshot has an untracked region at {a}"
    for i in [0:bs.size] do
      if let some v := bs[i]! then
        if c.bytes (a + i) != some v then
          throw s!"{what}: byte {a + i} is {v}, the replayed state's {c.bytes (a + i)}"

/-- How a call ended. -/
inductive Ending where
  | ret (r : Nat)
  | abort (why : CallEnd)

def replay (panics : Bool) (cl : Call) : M Ending := do
  let mut sawPanic := false
  let mut k := 0
  for e in cl.evs do
    k := k + 1
    let what := s!"{cl.fixture} {cl.fn} record {k}"
    -- A terminal panic: the trace stops at the `panic`, but for the
    -- runtime's own allocations and frees as it prints and exits.
    if sawPanic ∧ panics ∧ (cl.evs.extract (k - 1)).all (· matches .hidden _) then
      return .abort .panic
    match e with
    | .snap m => snapshot m what
    | .inc a n => publish a what; step (.retain a n) what
    | .dec a => publish a what; step (.drop a) what
    | .decFree a => throw s!"{what}: a drop that frees {a} is not replayed"
    | .alloc p n ss =>
      step (.alloc p n) what
      modify fun r => { r with ss := (p, ss) :: r.ss, regions := r.regions ++ [(p, n)] }
    | .hidden w => throw s!"{what}: the runtime's {w} inside the call"
    | .panic => sawPanic := true
    | .ret r =>
      while true do
        let some (p, _) := (← get).c.raw.head? | break
        publish p what
      unless retB (← get).c r do
        throw s!"{what}: the return of {r} does not hold exactly its reference with no block"
      return .ret r
    | .oom n =>
      unless 0 < n do throw s!"{what}: out of memory at a request of 0 bytes"
      return .abort (.outOfMemory n)
  if sawPanic ∧ panics then return .abort .panic
  throw s!"{cl.fixture} {cl.fn}: the call did not end"

/-- Check one call; the steps of the accepted replay. -/
def checkCall (panics : Bool) (cl : Call) : Except String (Ending × List Act) := do
  let rd := reader cl.objs
  let mut heap : List (Nat × Obj) := []
  for o in cl.objs do
    let some obj := decode o | throw s!"{cl.fixture} {cl.fn}: cannot decode the entry object at {o.addr}"
    unless decide (ObjAt rd o.addr obj) do
      throw s!"{cl.fixture} {cl.fn}: the entry object at {o.addr} is not ObjAt its bytes"
    unless obj.extent = o.size do
      throw s!"{cl.fixture} {cl.fn}: extent {obj.extent} but lean_object_byte_size {o.size} at {o.addr}"
    heap := heap ++ [(o.addr, obj)]
  unless (heap.map (·.1)).Nodup do throw s!"{cl.fixture} {cl.fn}: an entry object twice"
  for w in cl.args do
    unless decide (IsScalar w) ∨ heap.any (·.1 = w) do
      throw s!"{cl.fixture} {cl.fn}: the argument {w} is not a dumped object"
  let blocks := heap.map fun (a, o) => (a, o.extent)
  let c0 := entryCS cl.args heap blocks rd
  let (ending, r) ← (replay panics cl).run
    { c := c0, regions := cl.objs.map fun o => (o.addr, o.bytes.size) }
  let acts := r.acts.reverse
  -- The hypotheses of `callPost_ok_of_check` / `callPost_abort_of_check`,
  -- decided on the whole run from the entry state.
  let some cs := c0.run acts | throw s!"{cl.fixture} {cl.fn}: the run is not accepted from the entry"
  match ending with
  | .ret r =>
    unless retB (lastOr c0 cs) r do throw s!"{cl.fixture} {cl.fn}: the run does not end as a return"
  | .abort _ => pure ()
  return (ending, acts)

def kind : Act → String
  | .retain .. => "retain" | .drop .. => "drop" | .alloc .. => "alloc" | .init .. => "init"
  | .publish .. => "publish"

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
  for cl in calls do
    match checkCall panics cl with
    | .error e => IO.eprintln s!"closurecheck: {e}"; bad := bad + 1
    | .ok (ending, acts) =>
      match ending with
      | .ret _ => rets := rets + 1
      | .abort why =>
        aborts := aborts + 1
        IO.println s!"closurecheck: {cl.fixture} {cl.fn} ends in {match why with
          | .outOfMemory n => s!"out of memory at {n} bytes" | .internal => "internal" | .panic => "a panic"}"
      for a in acts do
        counts := match counts.lookup (kind a) with
          | some n => (kind a, n + 1) :: counts.filter (·.1 != kind a)
          | none => (kind a, 1) :: counts
      IO.println s!"closurecheck: {cl.fixture} {cl.fn}: {acts.length} steps"
  if calls.isEmpty then IO.eprintln "closurecheck: no calls"; bad := bad + 1
  let ops := ", ".intercalate (["retain", "drop", "alloc", "init", "publish"].map fun k =>
    s!"{(counts.lookup k).getD 0} {k}")
  IO.println s!"closurecheck: {calls.length} calls ({rets} returns, {aborts} aborts), steps: {ops}, {bad} failures"
  return if bad = 0 then 0 else 1
