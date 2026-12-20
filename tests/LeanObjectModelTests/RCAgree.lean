/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RCModel
import LeanObjectModelTests.RCChecks

/-!
# The RC predicates against Lean's own RC model

PLAN.md's *Testing* asks that `RCSound` and the `lean_dec_ref_cold`
contract agree with Lean's own RC model (`tests/verif/Verif/runtime/RC.lean`,
copied verbatim as `RCModel`) on its states. That model's state is one
object's count: `run` folds a sequence of `lean_inc_ref_n` and
`lean_dec_ref` adjustments (`Op`) over it, `none` once the object is
freed, and `runIdeal` folds the same sequence over a count that cannot
overflow.

This differential check generates heaps (sharing, cycles, self-loops,
single- and multi-threaded, persistent, sticky-band, frozen and
overflowed counts, counts next to `INT_MAX` and to the drop threshold),
external references, some of them borrowed, and sequences of steps on
them: `lean_inc_ref_n`, `lean_dec_ref`, `lean_dec_ref_cold`, and a call
with a borrowed parameter that keeps it or not. Each step runs on two
sides.

- *The package*: the step as the contracts give it (`IncRefN`, `DropBy`
  with `decRef` or `decRefCold`, the deletion `delLoop` gives with its
  survivors at `decN`), on the heap. The heaps before and after are
  checked against `RCSoundMT`, the step against `RCBalanced`, a freeing
  drop against `Deletion`, a drop against `DropPre` (`DecRefColdPre` for
  a cold one, on the view whose allocator blocks are the nodes), and a
  borrowed call against `BorrowedLive`, each by a Boolean check proved
  to imply the predicate (`LeanObjectModelTests.RCChecks`,
  `dropPre_nodes`, `decRefColdPre_nodes`).
- *Lean's model*: each object's count, from its initial `m_rc`, runs the
  `Op`s it has received under `RCModel.run`: an increment's `.inc n`, a
  drop's `.dec` (on `lean_dec_ref_cold`'s domain, `rc == 1` or negative,
  the model's `decRef` is its `decRefCold`), and one `.dec` for each
  reference held by an object the model frees, to the least fixpoint
  (`leanFrees`). That lift of the one-object model to a heap is the
  deletion rule only (a freed object drops each of its references); it
  uses none of the package's deletion definitions, and the references
  are the generator's, not `ObjBody.refs`.

They must agree after every step: the same objects freed; each live
object's count the same `m_rc`; `rcKind`'s class the model's
(`RCModelTest.kindAgrees`); and where the count is tracked, the
package's logical count, the model's `refCountNat` and its `runIdeal`
equal, and equal to the object's references plus the slack it was
generated with. Those references are the model side's own: from the
objects the model keeps (the generator's references) and outside the
heap (as the steps took and dropped them), which must also be the
package's `ext`. The model's own `tracks` holds throughout.

`tests/RCAgree.lean` is the executable; `--mutate` runs the package side
with a mutated primitive, which the agreement must report
(`scripts/check.sh`).
-/

open LeanObjectModel RCChecks

namespace RCAgree

/-! ## The generator -/

/-- xorshift64* state. -/
abbrev Gen := StateM UInt64

def next : Gen UInt64 := do
  let mut x ← get
  x := x ^^^ (x >>> 12)
  x := x ^^^ (x <<< 25)
  x := x ^^^ (x >>> 27)
  set x
  return x * 0x2545F4914F6CDD1D

def below (n : Nat) : Gen Nat := do
  if n = 0 then return 0
  return (← next).toNat % n

def pick {α : Type} [Inhabited α] (l : List α) : Gen α := do
  return l[← below l.length]!

/-- A generated object's kind of count. -/
inductive Kind where
  | st | stBig | mt | mtEdge | persistent | band | frozen | stuckSt
  deriving BEq, Repr, Inhabited

def Kind.shared : Kind → Bool
  | .mt | .mtEdge | .band | .frozen => true
  | _ => false

/-- A generated case: each node's object, its references (node indices,
in field order, the generator's own record), the external references
held and the ones this invocation owns, and the slack of a tracked
count above its references. -/
structure Case where
  objs : Array Obj
  children : Array (List Nat)
  ext : Array Nat
  own : Array Nat
  slack : Array Nat

def logicalOf (rc : Int) : Option Nat := (rcKind rc).logical

def genCase : Gen Case := do
  let n := 1 + (← below 6)
  -- half the graphs acyclic (references only to later nodes, so a drop
  -- of node 0 can cascade), half arbitrary (cycles and self-loops)
  let acyclic := (← below 2) == 0
  let mut children : Array (List Nat) := #[]
  for i in List.range n do
    let k ← pick [0, 1, 1, 2, 2, 3]
    let mut cs := []
    for _ in List.range k do
      if acyclic then
        if i + 1 < n then cs := cs ++ [i + 1 + (← below (n - i - 1))]
      else cs := cs ++ [← below n]
    children := children.push cs
  let mut kinds : Array Kind := #[]
  for _ in List.range n do
    kinds := kinds.push (← pick [.st, .st, .st, .st, .st, .st, .stBig, .mt, .mt, .mt, .mtEdge,
      .persistent, .band, .frozen, .stuckSt])
  -- a shared object's children are shared: single-threaded ones become `mt`
  for _ in List.range n do
    for i in List.range n do
      if kinds[i]!.shared then
        for c in children[i]! do
          if kinds[c]! == .st || kinds[c]! == .stBig then kinds := kinds.set! c .mt
          -- `lean_mark_mt` freezes an overflowed single-threaded count
          if kinds[c]! == .stuckSt then kinds := kinds.set! c .frozen
  let mut ext : Array Nat := #[]
  let mut own : Array Nat := #[]
  for i in List.range n do
    let e ← if acyclic && i == 0 then pick [1, 1, 2] else pick [0, 0, 1, 1, 1, 2]
    ext := ext.push e
    own := own.push (if e > 0 && (← below 4) == 0 then e - 1 else e)
  let indeg (c : Nat) : Nat := (children.toList.map fun cs => cs.count c).sum
  let mut objs : Array Obj := #[]
  let mut slack : Array Nat := #[]
  for i in List.range n do
    let base := indeg i + ext[i]!
    let sl ← pick [0, 0, 0, 0, 0, 0, 0, 1, 2]
    let exact : Int := max 1 (base + sl)
    let rc : Int ← match kinds[i]! with
      | .st => pure exact
      | .stBig => do pure (Layout.intMax - (← below 3))
      | .mt => pure (-exact)
      | .mtEdge => do pure (Layout.rcStickyDrop + 1 + (← below 2))
      | .persistent => pure 0
      | .band => pick [Layout.rcStickyDrop, Layout.rcStickyDrop - 1, Layout.rcSticky + 1]
      | .frozen => pick [Layout.rcSticky, Layout.rcSticky - 1, Layout.rcStuckSt + 1]
      | .stuckSt => pick [Layout.rcStuckSt, Layout.rcStuckSt - 1, -2 ^ 31]
    slack := slack.push (match logicalOf rc with | some m => m - base | none => 0)
    let fs := children[i]!.map nodeAddr
    let shape ← below 6
    let ctor (ws : List Nat) : Obj :=
      (⟨rc, align8 (Layout.ctorObjsOff + 8 * ws.length), ws.length, 0⟩, .ctor ws [])
    let o : Obj :=
      if shape == 0 then (⟨rc, 0, 0, Layout.tagArray⟩, .array (fs.length + 1) fs)
      -- a thunk: forced (`m_value`, null `m_closure`), unforced (null
      -- `m_value`, `m_closure`), or both slots set
      else if shape == 1 && fs.length == 1 then
        (⟨rc, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 (if rc % 2 == 0 then fs ++ [0] else 0 :: fs))
      else if shape == 1 && fs.length == 2 then
        (⟨rc, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 fs)
      -- a boxed scalar among the fields, which is no reference
      else if shape == 2 then ctor (box 3 :: fs)
      else ctor fs
    objs := objs.push o
  return ⟨objs, children, ext, own, slack⟩

/-- One step. `borrow k keep`: a call with `k` as its borrowed parameter
(and a boxed scalar), which returns it owned after a `lean_inc` when
`keep`, and otherwise does no RC. -/
inductive Step where
  | inc (k n : Nat)
  | dec (k : Nat)
  | cold (k : Nat)
  | borrow (k : Nat) (keep : Bool)
  deriving Repr, BEq, Inhabited

def incAmounts : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 0xffff, 0x10000, 0x10001, 0x7fffffff,
   0x80000000, 0xffffffff, 0x100000000, 0x100000001]

/-- A step on the live nodes `live` (index, count), from the references
`own`: a drop only of an owned reference, a cold one only on
`lean_dec_ref_cold`'s domain. -/
def genStep (live : List (Nat × Int)) (ext own : Array Nat) : Gen Step := do
  -- mostly a node whose count is still tracked, so that drops free
  let tracked := live.filter fun (_, r) => (logicalOf r).isSome
  let (k, rc) ← if !tracked.isEmpty && (← below 4) != 0 then pick tracked else pick live
  let owned := live.filter fun (i, r) => own[i]! > 0 &&
    ((logicalOf r).isSome || tracked.all fun (j, _) => own[j]! == 0)
  match ← below 10 with
  | 0 | 1 | 2 | 3 | 4 =>
    if own[k]! > 0 then return .dec k
    if !owned.isEmpty then return .dec (← pick owned).1
    return .inc k (← pick incAmounts)
  | 5 | 6 =>
    if own[k]! > 0 && (rc == 1 || rc < 0) then return .cold k
    let cs := owned.filter fun (_, r) => r == 1 || r < 0
    if !cs.isEmpty then return .cold (← pick cs).1
    return .inc k (← pick incAmounts)
  | 7 | 8 => return .inc k (← pick incAmounts)
  | _ =>
    if ext[k]! > 0 then return .borrow k (← pick [false, true])
    return .inc k 1

/-! ## The package side -/

/-- A mutated primitive of the package side, for the self-test. -/
inductive Mutation where
  | none
  /-- `lean_dec_ref_cold` without its `lean_is_never_freed` test -/
  | coldSticky
  /-- a multi-threaded drop that decrements the stored count -/
  | mtDec
  /-- `lean_inc_ref_huge_n` without its single-threaded saturation -/
  | incWrap
  /-- the deletion drops one reference too few from the survivors -/
  | delSkip
  /-- the deletion drops one reference to each survivor it refers to,
  however many fields of its freed objects refer to it -/
  | delDedup
  /-- the deletion frees everything the root reaches -/
  | delReach
  deriving BEq, Repr, Inhabited

/-- The mutations, each with the steps (a regular expression on the
step's name) on which its disagreement must be reported. -/
def Mutation.all : List (String × Mutation × String) :=
  [("cold-sticky", .coldSticky, "cold"), ("mt-dec", .mtDec, "dec"), ("inc-wrap", .incWrap, "inc"),
   ("del-skip", .delSkip, "dec|cold"), ("del-dedup", .delDedup, "dec|cold"),
   ("del-reach", .delReach, "dec|cold")]

def pIncRefN (m : Mutation) (rc : Int) (n : Nat) : Int :=
  if m == .incWrap && n > Layout.rcIncMax && 0 < rc then wrap32 (rc + n) else incRefN rc n

def pDecRefCold (m : Mutation) (rc : Int) : Option Int :=
  if m == .coldSticky then
    if rc ≠ 1 then (if 0 ≤ rc then some rc else if rc ≠ -1 then some (rc + 1) else none) else none
  else decRefCold rc

def pDecRef (m : Mutation) (rc : Int) : Option Int :=
  if m == .mtDec && rc < -1 && Layout.rcStickyDrop < rc then some (rc - 1)
  else decRef rc

/-- The nodes reachable from `a`, in a breadth-first order. -/
def reach (H : LeanHeap) : Nat → List Nat → List Nat → List Nat
  | 0, seen, _ | _, seen, [] => seen
  | fuel + 1, seen, c :: cs =>
    if seen.contains c then reach H fuel seen cs
    else reach H fuel (seen ++ [c]) (cs ++ ((H c).map (·.2.refs)).getD [])

/-- The package's step: the heap after (as live nodes), the freed
addresses in order, and the references consumed and produced. -/
structure PStep where
  live' : List (Nat × Obj)
  F : List Nat
  consumed : Nat → Nat
  produced : Nat → Nat
  fuel : Nat

def pStep (m : Mutation) (live : List (Nat × Obj)) (st : Step) : Except String PStep := do
  let H := (nodeHeap live).1
  let fuel := live.length + 1
  let setAt (k : Nat) (rc : Int) :=
    live.map fun (i, p) => if i == k then (i, ({ p.1 with rc }, p.2)) else (i, p)
  let one (k : Nat) : Nat → Nat := fun c => if c = nodeAddr k then 1 else 0
  let zero : Nat → Nat := fun _ => 0
  let get (k : Nat) : Except String Obj :=
    match live.find? (·.1 == k) with
    | some (_, o) => pure o
    | none => throw s!"node {k} is not live"
  match st with
  | .inc k n =>
    let o ← get k
    let nf : Nat → Nat := fun c => if c = nodeAddr k then n else 0
    return ⟨setAt k (pIncRefN m o.1.rc n), [], zero, nf, fuel⟩
  | .borrow k keep =>
    let o ← get k
    if keep then return ⟨setAt k (pIncRefN m o.1.rc 1), [], zero, one k, fuel⟩
    return ⟨live, [], zero, zero, fuel⟩
  | .dec k | .cold k =>
    let o ← get k
    let f := match st with | .cold _ => pDecRefCold m | _ => pDecRef m
    match f o.1.rc with
    | some rc' => return ⟨setAt k rc', [], one k, zero, fuel⟩
    | none =>
      let a := nodeAddr k
      let cnt₀ : Nat → Int := fun c => ((H c).map (·.1.rc)).getD 0
      let some F := (if m == .delReach then
          some (reach H ((live.map fun p => p.2.2.refs.length).sum + fuel) [] [a])
        else delLoop H fuel cnt₀ a []) | throw "no deletion"
      let drops (c : Nat) : Nat :=
        if m == .delDedup then min 1 (edgesFrom H F c)
        else if m == .delSkip then edgesFrom H F c - 1
        else edgesFrom H F c
      let mut live' := []
      for (i, p) in live do
        if F.contains (nodeAddr i) then continue
        let some rc' := decN p.1.rc (drops (nodeAddr i))
          | throw s!"node {i} survives the deletion with no count"
        live' := live' ++ [(i, ({ p.1 with rc := rc' }, p.2))]
      return ⟨live', F, one k, zero, fuel⟩

/-- An array indexed by node, as a function on node addresses. -/
def arrFn (n : Nat) (arr : Array Nat) (a : Nat) : Nat :=
  ((List.range n).find? (nodeAddr · == a)).elim 0 (arr.getD · 0)

theorem arrFn_zero {n : Nat} {arr : Array Nat} {a : Nat}
    (h : a ∉ (List.range n).map nodeAddr) : arrFn n arr a = 0 := by
  have : (List.range n).find? (nodeAddr · == a) = none := by
    rw [List.find?_eq_none]
    intro x hx hxa
    exact h (List.mem_map.2 ⟨x, hx, by simpa using hxa⟩)
  simp [arrFn, this]

/-- The view of the live nodes: each an allocator block of its extent. -/
def nodeView (live : List (Nat × Obj)) : AllocView :=
  ⟨(nodeHeap live).1, [], live.map fun (i, o) => (nodeAddr i, o.extent)⟩

/-- The heap and view clauses of `DropBy`'s freeing arm: `deletionB`, and
the view after is the view's heap replaced and its blocks less the
freed ones. -/
def dropViewB (V V' : AllocView) (a : Nat) (F S S' : List Nat) (fuel : Nat) : Bool :=
  deletionB V.heap a F V'.heap S S' fuel && V'.pending == V.pending &&
  V'.blocks == V.blocks.filter (fun b => !F.contains b.1)

theorem dropView_of_B {V V' : AllocView} {a : Nat} {F S S' : List Nat} {fuel : Nat}
    (hS : Support V.heap S) (hS' : Support V'.heap S')
    (h : dropViewB V V' a F S S' fuel = true) :
    Deletion V.heap a F V'.heap ∧
      V' = { V with heap := V'.heap, blocks := V.blocks.filter fun b => b.1 ∉ F } := by
  simp only [dropViewB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hd, hp⟩, hb⟩ := h
  refine ⟨deletion_of_B hS hS' hd, ?_⟩
  obtain ⟨H', P', B'⟩ := V'
  simp only at hp hb ⊢
  subst hp hb
  congr 1

/-- `dropPreB` over the nodes is `DropPre`. -/
theorem dropPre_nodes {V : AllocView} {S : List Nat} {n : Nat} {ext : Nat → Nat}
    {own : Array Nat} {p : Nat} (hS : Support V.heap S)
    (h : dropPreB V S ((List.range n).map nodeAddr) ext (arrFn n own) p = true) :
    DropPre ext (arrFn n own) p V :=
  dropPre_of_B hS (fun _ hq => arrFn_zero hq) h

/-- `decRefColdPreB` over the nodes is `DecRefColdPre`. -/
theorem decRefColdPre_nodes {V : AllocView} {S : List Nat} {n : Nat} {ext : Nat → Nat}
    {own : Array Nat} {p : Nat} (hS : Support V.heap S)
    (h : decRefColdPreB V S ((List.range n).map nodeAddr) ext (arrFn n own) p = true) :
    DecRefColdPre ext (arrFn n own) p V :=
  decRefColdPre_of_B hS (fun _ hq => arrFn_zero hq) h

/-! ## Lean's model -/

/-- The objects Lean's model frees in a step: the least set `N` of the
objects not freed before (`freed`) whose counts the model's `run` frees,
once each has also received a `.dec` for each of its references from
`N` (`children`). `ops` are the adjustments each object has received,
the step's own included. Returns `N` and the adjustments with its
drops. -/
def leanFrees (rc0 : Array Int32) (children : Array (List Nat)) (freed : Array Bool)
    (ops : Array (List RCModel.Op)) : List Nat × Array (List RCModel.Op) := Id.run do
  let n := rc0.size
  let withDrops (N : List Nat) : Array (List RCModel.Op) :=
    (Array.range n).map fun c =>
      ops[c]! ++ List.replicate ((N.map fun d => children[d]!.count c).sum) .dec
  let frees (o : Array (List RCModel.Op)) : List Nat :=
    (List.range n).filter fun c => !freed[c]! && (RCModel.run (some rc0[c]!) o[c]!).isNone
  let mut N := frees ops
  for _ in List.range (n + 1) do
    let N' := frees (withDrops N)
    if N' == N then break
    N := N'
  return (N, withDrops N)

/-! ## One case -/

/-- What a run exercised. -/
structure Coverage where
  cases : Nat := 0
  steps : Nat := 0
  incs : Nat := 0
  hugeIncs : Nat := 0
  decs : Nat := 0
  colds : Nat := 0
  coldFrees : Nat := 0
  borrows : Nat := 0
  frees : Nat := 0
  multiFrees : Nat := 0
  sharedDrops : Nat := 0
  mtFinalDrops : Nat := 0
  saturations : Nat := 0
  neverFreedSteps : Nat := 0
  cycleLeaks : Nat := 0
  deriving Repr

def Coverage.fields (c : Coverage) : List (String × Nat) :=
  [("cases", c.cases), ("steps", c.steps), ("incs", c.incs), ("huge incs", c.hugeIncs),
   ("drops", c.decs), ("cold drops", c.colds), ("freeing cold drops", c.coldFrees),
   ("borrowed calls", c.borrows),
   ("freeing drops", c.frees), ("deletions freeing several", c.multiFrees),
   ("deletions dropping a shared object twice", c.sharedDrops),
   ("multi-threaded final drops", c.mtFinalDrops), ("saturations", c.saturations),
   ("steps on a never-freed count", c.neverFreedSteps),
   ("cycles left alive by the drops", c.cycleLeaks)]

/-- The node indices reachable from `todo` along `children`. -/
def reachIdx (children : Array (List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, seen, _ | _, seen, [] => seen
  | fuel + 1, seen, c :: cs =>
    if seen.contains c then reachIdx children fuel seen cs
    else reachIdx children fuel (seen ++ [c]) (cs ++ children.getD c [])

/-- Whether `c` is on a cycle of `children`. -/
def onCycle (children : Array (List Nat)) (c : Nat) : Bool :=
  (reachIdx children (children.size * (children.size + 4) + 1) [] (children.getD c [])).contains c

/-- Run a case of `nsteps` steps from the generator's state. The errors
are tagged `lean:` (disagreement with Lean's model), `prop:` (a step
outside the package's predicates) or `gen:`. -/
def runCaseWith (m : Mutation) (cs : Case) (script : Option (List Step)) (nsteps : Nat)
    (cov : Coverage) : Gen (Coverage × List String) := do
  let nsteps := (script.map List.length).getD nsteps
  let n := cs.objs.size
  let addrs := (List.range n).map nodeAddr
  let rc0 : Array Int32 := cs.objs.map fun o => Int32.ofInt o.1.rc
  let mut live : List (Nat × Obj) := (List.range n).zip cs.objs.toList
  let mut ext := cs.ext
  let mut own := cs.own
  -- the model's own record of the references held outside the heap
  let mut extM := cs.ext
  let mut ops : Array (List RCModel.Op) := Array.replicate n []
  let mut freed : Array Bool := Array.replicate n false
  let mut cov := { cov with cases := cov.cases + 1 }
  let mut errs : List String := []
  -- the objects are well formed; the initial classification
  for i in List.range n do
    unless decide cs.objs[i]!.WF do errs := errs ++ [s!"gen: node {i} is not Obj.WF"]
    -- `ObjBody.refs` is the generator's references: no null slot, no
    -- boxed scalar, every repeated field
    unless cs.objs[i]!.2.refs == cs.children[i]!.map nodeAddr do
      errs := errs ++ [s!"prop: node {i}'s references {cs.objs[i]!.2.refs} are not its fields' objects"]
    unless RCModelTest.kindAgrees rc0[i]! do
      errs := errs ++ [s!"lean: node {i}'s count {rc0[i]!} classified unlike the model"]
  for t in List.range nsteps do
    if live.isEmpty || !errs.isEmpty then break
    let st ← match script with
      | some l => pure l[t]!
      | none => genStep (live.map fun (i, o) => (i, o.1.rc)) ext own
    let what := s!"step {t} {repr st}"
    cov := { cov with steps := cov.steps + 1 }
    let k := match st with | .inc k _ | .dec k | .cold k | .borrow k _ => k
    let a := nodeAddr k
    let (H, S) := nodeHeap live
    let extF := arrFn n ext
    let ownF := arrFn n own
    let some o := H a | do
      errs := errs ++ [s!"gen: {what}: node {k} is not live"]
      break
    let rc := o.1.rc
    if (logicalOf rc).isNone then cov := { cov with neverFreedSteps := cov.neverFreedSteps + 1 }
    -- the package side, and its predicates
    match st with
    | .inc _ n =>
      cov := { cov with incs := cov.incs + 1 }
      if n > Layout.rcIncMax then cov := { cov with hugeIncs := cov.hugeIncs + 1 }
    | .dec _ => cov := { cov with decs := cov.decs + 1 }
    | .cold _ => cov := { cov with colds := cov.colds + 1 }
    | .borrow _ _ =>
      cov := { cov with borrows := cov.borrows + 1 }
      unless borrowedLiveB H [.borrowed, .borrowed] [.obj a, .obj (box 3)] do
        errs := errs ++ [s!"prop: {what}: not BorrowedLive"]
    match st with
    | .dec _ =>
      unless dropPreB (nodeView live) S addrs extF ownF a do
        errs := errs ++ [s!"prop: {what}: outside DropPre"]
    | .cold _ =>
      unless decRefColdPreB (nodeView live) S addrs extF ownF a do
        errs := errs ++ [s!"prop: {what}: outside DecRefColdPre"]
    | _ => pure ()
    let r := pStep m live st
    if let .error e := r then
      errs := errs ++ [s!"prop: {what}: {e}"]
      break
    let .ok ps := r | break
    let (H', S') := nodeHeap ps.live'
    -- the references the step consumes and produces are the step's
    let (cM, pM) : Nat × Nat := match st with
      | .inc _ n => (0, n)
      | .dec _ | .cold _ => (1, 0)
      | .borrow _ keep => (0, if keep then 1 else 0)
    -- (and nothing at the borrowed call's boxed scalar, or at null)
    for c in box 3 :: 0 :: addrs do
      let want := if c = a then (cM, pM) else (0, 0)
      unless (ps.consumed c, ps.produced c) == want do
        errs := errs ++ [s!"lean: {what}: node {c / 4096 - 1} consumed and produced {(ps.consumed c, ps.produced c)}, the step {want}"]
    let ext' := (Array.range n).map fun i =>
      ext[i]! + ps.produced (nodeAddr i) - ps.consumed (nodeAddr i)
    let own' := (Array.range n).map fun i =>
      own[i]! + ps.produced (nodeAddr i) - ps.consumed (nodeAddr i)
    if let some e := checkAccounting what live ps.live' extF (arrFn n ext') ps.consumed
        ps.produced ps.F then
      errs := errs ++ [s!"prop: {e}"]
    unless ps.F.isEmpty do
      cov := { cov with frees := cov.frees + 1 }
      if st matches .cold _ then cov := { cov with coldFrees := cov.coldFrees + 1 }
      -- `DropBy`'s view: the freed objects' allocator blocks go
      unless dropViewB (nodeView live) (nodeView ps.live') a ps.F S S' ps.fuel do
        errs := errs ++ [s!"prop: {what}: the view after is not DropBy's"]
      if ps.F.length > 1 then cov := { cov with multiFrees := cov.multiFrees + 1 }
      if rc == -1 then cov := { cov with mtFinalDrops := cov.mtFinalDrops + 1 }
      if addrs.any (fun c => edgesFrom H ps.F c > 1) then
        cov := { cov with sharedDrops := cov.sharedDrops + 1 }
      unless deletionB H a ps.F H' S S' ps.fuel do
        errs := errs ++ [s!"prop: {what}: the deletion is not Deletion"]
    -- Lean's model
    let lop : List RCModel.Op := match st with
      | .inc _ n => [.inc (USize.ofNat n)]
      | .dec _ | .cold _ => [.dec]
      | .borrow _ keep => if keep then [.inc 1] else []
    if freed[k]! then errs := errs ++ [s!"lean: {what}: node {k} adjusted after the model freed it"]
    let ops1 := ops.modify k (· ++ lop)
    extM := extM.modify k fun e => match st with
      | .inc _ n => e + n
      | .dec _ | .cold _ => e - 1
      | .borrow _ keep => if keep then e + 1 else e
    let (N, ops2) := leanFrees rc0 cs.children freed ops1
    -- a freed object's references go to objects the model has not freed
    for d in N do
      for c in cs.children[d]! do
        if freed[c]! then
          errs := errs ++ [s!"lean: {what}: node {d} drops node {c}, which the model freed"]
    ops := ops2
    freed := freed.mapIdx fun i b => b || N.contains i
    -- the references to each object from the objects the model keeps
    let indegM (c : Nat) : Nat :=
      ((List.range n).filter (!freed[·]!) |>.map fun d => cs.children[d]!.count c).sum
    let pFreed := ((List.range n).filter fun i => ps.F.contains (nodeAddr i))
    unless pFreed.mergeSort (· ≤ ·) == N.mergeSort (· ≤ ·) do
      errs := errs ++ [s!"lean: {what}: the package frees {pFreed}, the model {N}"]
    for i in List.range n do
      let v := RCModel.run (some rc0[i]!) ops[i]!
      let ideal := RCModel.runIdeal (some (RCModel.refCountNat rc0[i]!)) ops[i]!
      unless RCModel.tracks v ideal do
        errs := errs ++ [s!"lean: {what}: node {i}: the model's run does not track its ideal"]
      match H' (nodeAddr i), v with
      | none, none => pure ()
      | some p, some r =>
        if p.1.rc != r.toInt then
          errs := errs ++ [s!"lean: {what}: node {i} count {p.1.rc}, the model {r}"]
        unless RCModelTest.kindAgrees r do
          errs := errs ++ [s!"lean: {what}: node {i}'s count {r} classified unlike the model"]
        if edgesFrom H' S' (nodeAddr i) != indegM i then
          errs := errs ++ [s!"lean: {what}: node {i} has {edgesFrom H' S' (nodeAddr i)} references in the heap, the model {indegM i}"]
        if let some lg := logicalOf p.1.rc then
          let refs := indegM i + extM[i]! + cs.slack[i]!
          unless lg == RCModel.refCountNat r && ideal == some lg && lg == refs do
            errs := errs ++ [s!"lean: {what}: node {i} logical {lg}, the model's {RCModel.refCountNat r} (ideal {ideal}), its references {refs}"]
        else if (logicalOf rc).isSome && i == k then
          cov := { cov with saturations := cov.saturations + 1 }
      | some _, none => errs := errs ++ [s!"lean: {what}: node {i} live, the model frees it"]
      | none, some _ => errs := errs ++ [s!"lean: {what}: node {i} freed, the model keeps it"]
      if !freed[i]! && ext'[i]! != extM[i]! then
        errs := errs ++ [s!"lean: {what}: node {i} held {ext'[i]!} times outside the heap, by the steps {extM[i]!}"]
    -- a cycle the drops left alive: the drop of the last outside
    -- reference to an object on a cycle with a tracked count leaves it live
    if (st matches .dec _ | .cold _) && ext'[k]! == 0 && onCycle cs.children k &&
        ((H' a).map fun p => (logicalOf p.1.rc).isSome).getD false then
      cov := { cov with cycleLeaks := cov.cycleLeaks + 1 }
    live := ps.live'
    ext := ext'
    own := own'
  return (cov, errs)

/-- A generated case of up to 16 steps. -/
def runCase (m : Mutation) (nsteps : Nat) (cov : Coverage) : Gen (Coverage × List String) := do
  runCaseWith m (← genCase) none nsteps cov

/-- A hand-made case: constructor nodes of counts `rcs` and references
`children`, each external reference owned. -/
def mkCase (rcs : List Int) (children : List (List Nat)) (ext : List Nat) : Case :=
  let indeg (c : Nat) : Nat := (children.map fun cs => cs.count c).sum
  let objs := (rcs.zip children).map fun (rc, cs) =>
    ((⟨rc, align8 (Layout.ctorObjsOff + 8 * cs.length), cs.length, 0⟩,
      .ctor (cs.map nodeAddr) []) : Obj)
  let slack := (List.range rcs.length).map fun i =>
    match logicalOf (rcs.getD i 0) with
    | some m => m - (indeg i + ext.getD i 0)
    | none => 0
  ⟨objs.toArray, children.toArray, ext.toArray, ext.toArray, slack.toArray⟩

/-- For each mutation, a case on which it gives a disagreement only it
gives, and that disagreement. -/
def witness : Mutation → Case × List Step × String
  -- a cold drop at the drop threshold: the count must not move
  | .coldSticky => (mkCase [Layout.rcStickyDrop] [[]] [1], [.cold 0],
      s!"node 0 count {Layout.rcStickyDrop + 1}, the model {Layout.rcStickyDrop}")
  -- a drop of a multi-threaded count of 3
  | .mtDec => (mkCase [-3] [[]] [3], [.dec 0], "node 0 count -4, the model -2")
  -- a huge increment past `INT_MAX`
  | .incWrap => (mkCase [5] [[]] [5], [.inc 0 0x7fffffff],
      s!"node 0 count {wrap32 (5 + 0x7fffffff)}, the model {Layout.rcStuckSt}")
  -- a root with three fields to one child, also held outside: the
  -- child survives at 1; one drop too few leaves it at 2, one drop at 3
  | .delSkip => (mkCase [1, 4] [[1, 1, 1], []] [1, 1], [.dec 0], "node 1 count 2, the model 1")
  | .delDedup => (mkCase [1, 4] [[1, 1, 1], []] [1, 1], [.dec 0], "node 1 count 3, the model 1")
  -- a root whose child is on a cycle the drop leaves alive
  | .delReach => (mkCase [1, 2, 1] [[1], [2], [1]] [1, 0, 0], [.dec 0],
      "the package frees [0, 1, 2], the model [0]")
  | .none => (mkCase [1] [[]] [1], [.dec 0], "")

/-- Run the witness of `w` under the mutation `m`: its errors. -/
def runWitness (m w : Mutation) : List String :=
  let (cs, steps, _) := witness w
  ((runCaseWith m cs (some steps) 0 {}).run' 1).2

-- Unmutated, every witness agrees; mutated, each gives its disagreement.
#guard Mutation.all.all fun (_, w, _) => (runWitness .none w).isEmpty
#guard Mutation.all.all fun (_, w, _) =>
  (runWitness w w).any fun e => (e.splitOn (witness w).2.2).length > 1

/-- Run `cases` cases from `seed`; the coverage and the first errors. -/
def runAll (m : Mutation) (seed : UInt64) (cases : Nat) : Coverage × List String := Id.run do
  let mut g := seed
  let mut cov : Coverage := {}
  let mut errs : List String := []
  for _ in List.range cases do
    let ((cov', es), g') := (runCase m 16 cov).run g
    g := g'
    cov := cov'
    errs := errs ++ es
    if errs.length ≥ 20 then break
  return (cov, errs)

-- A small run at build time; `rcagree` runs the full one.
#guard (runAll .none 1 50).2.isEmpty
#guard (runAll .delReach 1 200).2.any fun e =>
  e.startsWith "lean: step " && ((e.splitOn "RCAgree.Step.dec ").length > 1 ||
    (e.splitOn "RCAgree.Step.cold ").length > 1)

end RCAgree
