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
them: `lean_inc_ref_n`, `lean_dec_ref`, `lean_dec_ref_cold`, a call
with a borrowed parameter that keeps it or not, and the markings
`lean_mark_mt` and `lean_mark_persistent`, after which the other steps go
on. Each step runs on two sides.

- *The package*: the step as the contracts give it (`IncRefN`, `DropBy`
  with `decRef` or `decRefCold`, the deletion `delLoop` gives with its
  survivors at `decN`), on the heap. The heaps before and after are
  checked against `RCSoundMT`, the step against `RCBalanced`, a freeing
  drop against `Deletion`, a drop against `DropPre` (`DecRefColdPre` for
  a cold one, on the view whose allocator blocks are the nodes), and a
  borrowed call against `BorrowedLive`, each by a Boolean check proved
  to imply the predicate (`LeanObjectModelTests.RCChecks`,
  `dropPre_nodes`, `decRefColdPre_nodes`). A marking runs as `MarkMt` or
  `MarkPersistent` gives it: the counts of a marked list rewritten
  (`LeanHeap.markRc`, with `markMtRc` or 0), the list checked to be the
  contract's `MarkSet` (`markMt_of_B`, `markPersistent_of_B`). Its heaps
  are checked against `RCSoundMT` (not `RCBalanced`: it moves counts and
  no references), and the run counts the markings in the contracts'
  domains (`markPre_of_B`; `MarkMtPre` is `MarkPre`), in band
  (`markMtInBand_of_B`) and resetting a count. The traversal itself
  (`markWalkExec`, its worklist growing past the 16 inline slots on the
  large graphs, one case in eight) must end and leave the counts the
  contract's return gives; the run counts the markings whose worklist
  grows, where the contracts allow an abort (`markSpills_iff`).
- *Lean's model*: each object's count, from its initial `m_rc`, runs the
  `Op`s it has received under `RCModel.run`: an increment's `.inc n`, a
  drop's `.dec` (on `lean_dec_ref_cold`'s domain, `rc == 1` or negative,
  the model's `decRef` is its `decRefCold`), and one `.dec` for each
  reference held by an object the model frees, to the least fixpoint
  (`leanFrees`). That lift of the one-object model to a heap is the
  deletion rule only (a freed object drops each of its references); it
  uses none of the package's deletion definitions, and the references
  are the generator's, not `ObjBody.refs`. A marking rebases each
  object it visits at the count it leaves: the model's `markMtRc` for
  `lean_mark_mt`; for `lean_mark_persistent`, which the model does not
  cover, 0, its `isPersistent` count. The model does not say which
  objects a marking visits, so that walk (`leanMarks`) is written here
  over the generator's references and the model's counts (`isUnshared`,
  or not `isPersistent`), apart from the package's `markClosure`.

They must agree after every step: the same objects freed (and marked);
each live object's count the same `m_rc`; `rcKind`'s class the model's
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
  -- one graph in eight large, past the markings' 16 inline worklist
  -- slots: up to 40 nodes, node 0 with 17 to 40 fields
  let large := (← below 8) == 0
  let n ← if large then pure (18 + (← below 23)) else pure (1 + (← below 6))
  -- half the graphs acyclic (references only to later nodes, so a drop
  -- of node 0 can cascade), half arbitrary (cycles and self-loops)
  let acyclic := (← below 2) == 0
  let mut children : Array (List Nat) := #[]
  for i in List.range n do
    let k ← if large && i == 0 then pure (17 + (← below 24)) else pick [0, 1, 1, 2, 2, 3]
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
  /-- `lean_mark_mt` of node `k` -/
  | markMt (k : Nat)
  /-- `lean_mark_persistent` of node `k` -/
  | markPer (k : Nat)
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
  -- one step in 16 a marking: one in three of them
  -- `lean_mark_persistent`, from a node mostly still tracked, the others
  -- `lean_mark_mt`, mostly from an unshared node, which it marks
  if (← below 16) == 0 then
    -- on a large graph, mostly from node 0, the wide one
    let k := if live.length > 16 && live.any (·.1 == 0) && (← below 2) == 0 then 0 else k
    if (← below 3) == 0 then return .markPer k
    let unshared := live.filter fun (_, r) => isUnshared r
    if !unshared.isEmpty && (← below 4) != 0 then return .markMt (← pick unshared).1
    return .markMt k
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
  /-- `lean_mark_mt` marks its argument and walks no further -/
  | markShallow
  /-- `lean_mark_mt` leaves a count it would freeze unchanged -/
  | markKeep
  /-- `lean_mark_persistent` writes a count of 1 rather than 0 -/
  | perNonzero
  /-- `lean_mark_mt` lists an address past its argument's among those it
  marked, which holds no object, apart from every count, so that no
  count changes and the list still passes `markStepB` -/
  | markExtra
  /-- the markings' worklist never grows: a push into a full worklist is
  dropped (the runtime's walk with the inline slots only) -/
  | markInline
  /-- `lean_mark_mt` takes an overflowed single-threaded count for a
  shared one (`is_unshared` as `rc > 0`), so it neither resets it nor
  walks past it -/
  | markStuck
  deriving BEq, Repr, Inhabited

/-- The mutations, each with the steps (a regular expression on the
step's name) on which its disagreement must be reported. -/
def Mutation.all : List (String × Mutation × String) :=
  [("cold-sticky", .coldSticky, "cold"), ("mt-dec", .mtDec, "dec"), ("inc-wrap", .incWrap, "inc"),
   ("del-skip", .delSkip, "dec|cold"), ("del-dedup", .delDedup, "dec|cold"),
   ("del-reach", .delReach, "dec|cold"), ("mark-shallow", .markShallow, "markMt"),
   ("mark-keep", .markKeep, "markMt"), ("per-nonzero", .perNonzero, "markPer"),
   ("mark-extra", .markExtra, "markMt"), ("mark-inline", .markInline, "markMt|markPer"),
   ("mark-stuck", .markStuck, "markMt")]

def pIncRefN (m : Mutation) (rc : Int) (n : Nat) : Int :=
  if m == .incWrap && n > Layout.rcIncMax && 0 < rc then wrap32 (rc + n) else incRefN rc n

def pDecRefCold (m : Mutation) (rc : Int) : Option Int :=
  if m == .coldSticky then
    if rc ≠ 1 then (if 0 ≤ rc then some rc else if rc ≠ -1 then some (rc + 1) else none) else none
  else decRefCold rc

def pDecRef (m : Mutation) (rc : Int) : Option Int :=
  if m == .mtDec && rc < -1 && Layout.rcStickyDrop < rc then some (rc - 1)
  else decRef rc

/-- A marking's test and count: `lean_mark_mt`'s (`isUnshared`,
`markMtRc`) or `lean_mark_persistent`'s (`hasRc`, 0), as the contracts
`MarkMt` and `MarkPersistent` give them, or mutated. -/
def pMarkFns (m : Mutation) (per : Bool) : (Int → Bool) × (Int → Int) :=
  if per then (hasRc, fun _ => if m == .perNonzero then 1 else 0)
  else (if m == .markStuck then fun rc => decide (0 < rc) else isUnshared, fun rc => if m == .markKeep && (rc < 0 || -rc ≤ Layout.rcStickyDrop) then rc
    else markMtRc rc)

/-- `markWalkExec`'s loop with another push, for `markInline`'s one that
drops a push into a full worklist. -/
def walkWith (push : MarkWalk → Nat → MarkWalk) (P : Int → Bool) (f : Int → Int) :
    Nat → MarkWalk → Option MarkWalk
  | 0, _ => none
  | fuel + 1, s =>
    match s.todo with
    | [] => some s
    | x :: rest =>
      if IsScalar x then walkWith push P f fuel { s with todo := rest }
      else match s.heap x with
        | none => none
        | some o =>
          if P o.1.rc then
            walkWith push P f fuel (o.2.markPushList.foldl push
              { s with heap := s.heap.setRc x (f o.1.rc), todo := rest })
          else walkWith push P f fuel { s with todo := rest }

def pushInline (s : MarkWalk) (w : Nat) : MarkWalk :=
  if s.todo.length < s.cap then { s with todo := w :: s.todo } else s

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
  /-- a marking's marked addresses -/
  marked : List Nat
  /-- a marking's traversal run to its end (`markWalkExec`), from the
  heap before -/
  walk : Option MarkWalk := none

def pStep (m : Mutation) (n : Nat) (live : List (Nat × Obj)) (st : Step) : Except String PStep := do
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
    return ⟨setAt k (pIncRefN m o.1.rc n), [], zero, nf, fuel, [], none⟩
  | .borrow k keep =>
    let o ← get k
    if keep then return ⟨setAt k (pIncRefN m o.1.rc 1), [], zero, one k, fuel, [], none⟩
    return ⟨live, [], zero, zero, fuel, [], none⟩
  | .dec k | .cold k =>
    let o ← get k
    let f := match st with | .cold _ => pDecRefCold m | _ => pDecRef m
    match f o.1.rc with
    | some rc' => return ⟨setAt k rc', [], one k, zero, fuel, [], none⟩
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
      return ⟨live', F, one k, zero, fuel, [], none⟩
  | .markMt k | .markPer k =>
    let _ ← get k
    let (P, f) := pMarkFns m (st matches .markPer _)
    -- the marked list `markMt_of_B` and `markPersistent_of_B` take, or
    -- under `markShallow` the argument alone
    let M := if m == .markShallow && st matches .markMt _ then markStart P H (nodeAddr k)
      else markClosure P H fuel (markStart P H (nodeAddr k))
    let M := if m == .markExtra && st matches .markMt _ then M ++ [nodeAddr k + 8] else M
    -- the traversal itself, its worklist growing (`MarkWalk.push`) or,
    -- under `markInline`, not: then the package's marking is the walk's
    let wfuel := 2 + (live.map fun p => p.2.2.markPushList.length).sum
    let walk := if m == .markInline then walkWith pushInline P f wfuel (.start H (nodeAddr k))
      else markWalkExec P f wfuel (.start H (nodeAddr k))
    let H' := if m == .markInline then (walk.map (·.heap)).getD H else H.markRc M f
    -- the heap after as it is, at every node's address: a node it lost is
    -- missing, not restored, and one it brought back is there
    let live' := (List.range n).filterMap fun i => (H' (nodeAddr i)).map (i, ·)
    return ⟨live', [], zero, zero, fuel, M, walk⟩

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

/-! ### Markings

A marking runs as `MarkMt` or `MarkPersistent` gives it: the heap after
is the heap with the marked list's counts rewritten (`LeanHeap.markRc`),
for a list `markStepB` makes a `MarkSet`; the bytes are not modelled
here, and `markWrites_exists` gives a reader for them. -/

/-- The checks on a marked list `M`: no duplicates and closed
(`markSetCheck`), its counts' bytes apart. Alone they do not make `M` a
`MarkSet` (`[]` passes): with `M` the list `markClosure` computes from
`markStart`, which gives the root and reachability, they do
(`markWrites_of_B`'s premise `hM`, which `pStep` meets unmutated). -/
def markStepB (P : Int → Bool) (H : LeanHeap) (M : List Nat) : Bool :=
  markSetCheck P H M && decide (M.Pairwise fun c d => c + 4 ≤ d ∨ d + 4 ≤ c)

theorem markWrites_of_B {P : Int → Bool} {f : Int → Int} {V : AllocView} {rd : ByteReader}
    {a fuel : Nat} {M : List Nat} (hM : M = markClosure P V.heap fuel (markStart P V.heap a))
    (h : markStepB P V.heap M = true) :
    ∃ rd', MarkSet P V.heap a M ∧ MarkWrites M f V rd { V with heap := V.heap.markRc M f } rd' := by
  simp only [markStepB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rd', hw⟩ := markWrites_exists V rd f h.2
  subst hM
  exact ⟨rd', markSet_of_check h.1, hw⟩

/-- A marking of the list `markClosure` computes (`hM`) that `markStepB`
accepts is `lean_mark_mt`'s, by `MarkMt`. -/
theorem markMt_of_B {V : AllocView} {rd : ByteReader} {a fuel : Nat} {M : List Nat}
    (hM : M = markClosure isUnshared V.heap fuel (markStart isUnshared V.heap a))
    (h : markStepB isUnshared V.heap M = true) :
    ∃ rd', MarkMt a V rd (.ok ({ V with heap := V.heap.markRc M markMtRc }, rd')) := by
  obtain ⟨rd', hS, hw⟩ := markWrites_of_B (f := markMtRc) (rd := rd) hM h
  exact ⟨rd', MarkMt.of_ok ⟨M, hS, hw⟩⟩

/-- A marking of the list `markClosure` computes (`hM`) that `markStepB`
accepts is `lean_mark_persistent`'s, by
`MarkPersistent`. -/
theorem markPersistent_of_B {V : AllocView} {rd : ByteReader} {a fuel : Nat} {M : List Nat}
    (hM : M = markClosure hasRc V.heap fuel (markStart hasRc V.heap a))
    (h : markStepB hasRc V.heap M = true) :
    ∃ rd', MarkPersistent a V rd (.ok ({ V with heap := V.heap.markRc M fun _ => 0 }, rd')) := by
  obtain ⟨rd', hS, hw⟩ := markWrites_of_B (f := fun _ => 0) (rd := rd) hM h
  exact ⟨rd', MarkPersistent.of_ok ⟨M, hS, hw⟩⟩

/-- `MarkPre` on a marked list: the argument a scalar or live, no
external object marked. -/
def markPreB (H : LeanHeap) (a : Nat) (M : List Nat) : Bool :=
  (decide (IsScalar a) || (H a).isSome) &&
  M.all fun c => match H c with
    | some (_, .sealed .external _ _) => false
    | _ => true

theorem markPre_of_B {P : Int → Bool} {V : AllocView} {a : Nat} {M : List Nat}
    (hM : MarkSet P V.heap a M) (h : markPreB V.heap a M = true) : MarkPre P a V := by
  simp only [markPreB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨hl, hx⟩ := h
  refine ⟨hl, fun M' hM' => ?_⟩
  intro c hc o ho sz fs he
  have := hx c ((hM.mem_iff hM' c).mpr hc)
  obtain ⟨hd, b⟩ := o
  simp only at he
  subst he
  simp [ho] at this

/-- `MarkMtInBand` on a marked list, over the support `S`. -/
def markMtInBandB (H : LeanHeap) (S : List Nat) (ext : Nat → Nat) (M : List Nat) : Bool :=
  M.all fun c => match H c with
    | some o => decide (0 < o.1.rc ∧ Layout.rcStickyDrop < -o.1.rc ∧
        o.1.rc = edgesFrom H S c + ext c)
    | none => true

theorem markMtInBand_of_B {V : AllocView} {S : List Nat} {ext : Nat → Nat} {a : Nat}
    {M : List Nat} (hS : Support V.heap S) (hM : MarkSet isUnshared V.heap a M)
    (h : markMtInBandB V.heap S ext M = true) : MarkMtInBand ext a V := by
  simp only [markMtInBandB, List.all_eq_true] at h
  refine ⟨S, hS, fun M' hM' c hc o ho => ?_⟩
  have := h c ((hM.mem_iff hM' c).mpr hc)
  simp only [ho, decide_eq_true_eq] at this
  exact this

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

/-- The objects a marking visits on Lean's model's side. The model gives
only the count `lean_mark_mt` leaves on an object it visits
(`RCModel.markMtRc`) and says which objects it visits is not modelled, so
this is the walk object.cpp makes, written here over the generator's
references and the model's counts `cur` (`none` once freed): pop an
object, and if it is live, not yet marked and `pass`es, mark it and push
its references. -/
def leanMarks (cur : Array (Option Int32)) (children : Array (List Nat)) (pass : Int32 → Bool)
    (root : Nat) : List Nat := Id.run do
  let mut M : List Nat := []
  let mut todo : List Nat := [root]
  -- each object is marked once, and pushes at most its references
  for _ in List.range (1 + cur.size * (1 + (children.toList.map List.length).sum)) do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if !M.contains c && (cur[c]?.join.any pass) then
        M := M ++ [c]
        todo := children[c]! ++ todo
  return M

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
  markMts : Nat := 0
  markPers : Nat := 0
  markWalks : Nat := 0
  markStops : Nat := 0
  markFreezes : Nat := 0
  markMtDomain : Nat := 0
  markMtInBand : Nat := 0
  markResets : Nat := 0
  markMtSpills : Nat := 0
  markPerSpills : Nat := 0
  markPerDomain : Nat := 0
  adjustsAfterMt : Nat := 0
  adjustsAfterPer : Nat := 0
  deriving Repr

def Coverage.fields (c : Coverage) : List (String × Nat) :=
  [("cases", c.cases), ("steps", c.steps), ("incs", c.incs), ("huge incs", c.hugeIncs),
   ("drops", c.decs), ("cold drops", c.colds), ("freeing cold drops", c.coldFrees),
   ("borrowed calls", c.borrows),
   ("freeing drops", c.frees), ("deletions freeing several", c.multiFrees),
   ("deletions dropping a shared object twice", c.sharedDrops),
   ("multi-threaded final drops", c.mtFinalDrops), ("saturations", c.saturations),
   ("steps on a never-freed count", c.neverFreedSteps),
   ("cycles left alive by the drops", c.cycleLeaks), ("mt markings", c.markMts),
   ("persistent markings", c.markPers), ("markings of several objects", c.markWalks),
   ("markings stopped at an object they leave", c.markStops),
   ("lean_mark_mt calls freezing a count", c.markFreezes),
   ("mt markings marking in MarkMtPre's domain", c.markMtDomain),
   ("mt markings marking in band (MarkMtInBand)", c.markMtInBand),
   ("mt markings in MarkMtPre's domain resetting a count", c.markResets),
   ("mt markings whose worklist grows (MarkSpills)", c.markMtSpills),
   ("persistent markings whose worklist grows (MarkSpills)", c.markPerSpills),
   ("persistent markings marking in MarkPersistentPre's domain", c.markPerDomain),
   ("count adjustments after lean_mark_mt on an object it marked", c.adjustsAfterMt),
   ("count adjustments after lean_mark_persistent on an object it marked", c.adjustsAfterPer)]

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
  -- each object's count on the model's side is `run` of the adjustments
  -- `ops` it received since `base`, its count at the start or as the last
  -- marking left it; its ideal count, `runIdeal` of them from `ideal0`
  let mut base := rc0
  let mut ideal0 : Array (Option Nat) := rc0.map fun r => some (RCModel.refCountNat r)
  let mut ops : Array (List RCModel.Op) := Array.replicate n []
  let mut freed : Array Bool := Array.replicate n false
  -- the objects a marking marked: by `lean_mark_mt` (`some false`) or
  -- `lean_mark_persistent` (`some true`), the last one
  let mut marked : Array (Option Bool) := Array.replicate n none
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
    let k := match st with
      | .inc k _ | .dec k | .cold k | .borrow k _ | .markMt k | .markPer k => k
    let isMark := st matches .markMt _ | .markPer _
    let a := nodeAddr k
    let (H, S) := nodeHeap live
    let extF := arrFn n ext
    let ownF := arrFn n own
    let some o := H a | do
      errs := errs ++ [s!"gen: {what}: node {k} is not live"]
      break
    let rc := o.1.rc
    if (logicalOf rc).isNone then cov := { cov with neverFreedSteps := cov.neverFreedSteps + 1 }
    -- a later adjustment of a marked object's count
    if !(st matches .markMt _ | .markPer _ | .borrow _ false) then
      match marked[k]! with
      | some false => cov := { cov with adjustsAfterMt := cov.adjustsAfterMt + 1 }
      | some true => cov := { cov with adjustsAfterPer := cov.adjustsAfterPer + 1 }
      | none => pure ()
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
    | .markMt _ => cov := { cov with markMts := cov.markMts + 1 }
    | .markPer _ => cov := { cov with markPers := cov.markPers + 1 }
    match st with
    | .dec _ =>
      unless dropPreB (nodeView live) S addrs extF ownF a do
        errs := errs ++ [s!"prop: {what}: outside DropPre"]
    | .cold _ =>
      unless decRefColdPreB (nodeView live) S addrs extF ownF a do
        errs := errs ++ [s!"prop: {what}: outside DecRefColdPre"]
    | _ => pure ()
    let r := pStep m n live st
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
      | .markMt _ | .markPer _ => (0, 0)
    -- (and nothing at the borrowed call's boxed scalar, or at null)
    for c in box 3 :: 0 :: addrs do
      let want := if c = a then (cM, pM) else (0, 0)
      unless (ps.consumed c, ps.produced c) == want do
        errs := errs ++ [s!"lean: {what}: node {c / 4096 - 1} consumed and produced {(ps.consumed c, ps.produced c)}, the step {want}"]
    let ext' := (Array.range n).map fun i =>
      ext[i]! + ps.produced (nodeAddr i) - ps.consumed (nodeAddr i)
    let own' := (Array.range n).map fun i =>
      own[i]! + ps.produced (nodeAddr i) - ps.consumed (nodeAddr i)
    if isMark then
      -- a marking: `MarkMt` or `MarkPersistent` (`markMt_of_B`,
      -- `markPersistent_of_B`), `RCSoundMT` kept, and whether the call is
      -- in its domain (`markPre_of_B`, `markMtInBand_of_B`). It moves counts
      -- without moving references, so it is no `RCBalanced` step.
      let P := if st matches .markPer _ then hasRc else isUnshared
      unless markStepB P H ps.marked do
        errs := errs ++ [s!"prop: {what}: the marked list {ps.marked} fails markStepB (duplicated, not closed, or counts overlapping)"]
      -- a marking writes counts only: every object, its count aside, as
      -- it was
      for (i, p) in live do
        let same := (H' (nodeAddr i)).any fun p' =>
          decide (({ p'.1 with rc := 0 }, p'.2) = (({ p.1 with rc := 0 }, p.2) : Obj))
        unless same do errs := errs ++ [s!"prop: {what}: node {i} changed beyond its count"]
      unless rcSoundMTB H S extF && rcSoundMTB H' S' (arrFn n ext') do
        errs := errs ++ [s!"prop: {what}: the heap before or after is not RCSoundMT"]
      if ps.marked.length > 1 then cov := { cov with markWalks := cov.markWalks + 1 }
      if ps.marked.any fun c => ((H c).map (·.2.refs)).getD [] |>.any (!ps.marked.contains ·) then
        cov := { cov with markStops := cov.markStops + 1 }
      -- the traversal ends, and leaves the objects the contract's return
      -- gives (`markWalkExec_run`: it is a `MarkRun`)
      match ps.walk with
      | none => errs := errs ++ [s!"prop: {what}: the traversal does not end"]
      | some t =>
        for i in List.range n do
          -- the whole object, header and body, not only its count
          unless decide (t.heap (nodeAddr i) = H' (nodeAddr i)) do
            errs := errs ++ [s!"prop: {what}: the traversal leaves node {i} unlike the contract's return"]
        -- `markSpills_iff`: the contract allows an abort exactly then
        if !t.reqs.isEmpty then
          if st matches .markMt _ then cov := { cov with markMtSpills := cov.markMtSpills + 1 }
          else cov := { cov with markPerSpills := cov.markPerSpills + 1 }
      if st matches .markMt _ then
        if !ps.marked.isEmpty && markPreB H a ps.marked then
          cov := { cov with markMtDomain := cov.markMtDomain + 1 }
          if markMtInBandB H S extF ps.marked then cov := { cov with markMtInBand := cov.markMtInBand + 1 }
          if ps.marked.any fun c => ((H c).map fun p => markMtResets p.1.rc).getD false then
            cov := { cov with markResets := cov.markResets + 1 }
        if ps.marked.any fun c => ((H' c).map fun p => (logicalOf p.1.rc).isNone).getD false then
          cov := { cov with markFreezes := cov.markFreezes + 1 }
      else if !ps.marked.isEmpty && markPreB H a ps.marked then
        cov := { cov with markPerDomain := cov.markPerDomain + 1 }
      let per := st matches .markPer _
      marked := marked.mapIdx fun i b => if ps.marked.contains (nodeAddr i) then some per else b
    else if let some e := checkAccounting what live ps.live' extF (arrFn n ext') ps.consumed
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
      | .markMt _ | .markPer _ => []
    if freed[k]! then errs := errs ++ [s!"lean: {what}: node {k} adjusted after the model freed it"]
    let mut ops1 := ops.modify k (· ++ lop)
    extM := extM.modify k fun e => match st with
      | .inc _ n => e + n
      | .dec _ | .cold _ => e - 1
      | .borrow _ keep => if keep then e + 1 else e
      | .markMt _ | .markPer _ => e
    -- a marking rebases each object it visits at the count it leaves:
    -- `RCModel.markMtRc`, or for `lean_mark_persistent`, which the model
    -- does not cover, its persistent count 0 (`RCModel.isPersistent`)
    if isMark then
      let cur := (Array.range n).map fun i =>
        if freed[i]! then none else RCModel.run (some base[i]!) ops1[i]!
      let per := st matches .markPer _
      let MM := leanMarks cur cs.children (if per then (!RCModel.isPersistent ·) else RCModel.isUnshared) k
      -- the package's marked addresses themselves, so that one outside
      -- the heap shows
      unless ps.marked.mergeSort (· ≤ ·) == (MM.map nodeAddr).mergeSort (· ≤ ·) do
        errs := errs ++ [s!"lean: {what}: the package marks the addresses {ps.marked.mergeSort (· ≤ ·)}, the model {(MM.map nodeAddr).mergeSort (· ≤ ·)}"]
      for c in MM do
        let some v := cur[c]! | pure ()
        base := base.set! c (if per then 0 else RCModel.markMtRc v)
        ideal0 := ideal0.set! c (RCModel.runIdeal ideal0[c]! ops1[c]!)
        ops1 := ops1.set! c []
    let (N, ops2) := leanFrees base cs.children freed ops1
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
      let v := RCModel.run (some base[i]!) ops[i]!
      let ideal := RCModel.runIdeal ideal0[i]! ops[i]!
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
        else if (logicalOf rc).isSome && i == k && !isMark then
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
  -- a single-threaded root and its single-threaded child: both shared
  | .markShallow => (mkCase [1, 1] [[1], []] [1, 0], [.markMt 0], "node 1 count 1, the model -1")
  -- a count too large to negate above the sticky band: frozen
  | .markKeep => (mkCase [Layout.intMax] [[]] [1], [.markMt 0],
      s!"node 0 count {Layout.intMax}, the model {Layout.rcSticky}")
  -- a count of 2 made persistent
  | .perNonzero => (mkCase [2] [[]] [2], [.markPer 0], "node 0 count 1, the model 0")
  -- a lone root: its count marked right, and one address more listed
  | .markExtra => (mkCase [1] [[]] [1], [.markMt 0],
      "the package marks the addresses [4096, 4104], the model [4096]")
  -- an array-like root of 17 fields to 17 single-threaded children: the
  -- 17th push, the last child's, goes past the inline slots
  | .markInline => (mkCase (1 :: List.replicate 17 1) ((List.range 17).map (· + 1) :: List.replicate 17 [])
      (1 :: List.replicate 17 0), [.markMt 0], "node 17 count 1, the model -1")
  -- an overflowed single-threaded count: frozen
  | .markStuck => (mkCase [Layout.rcStuckSt] [[]] [1], [.markMt 0],
      s!"node 0 count {Layout.rcStuckSt}, the model {Layout.rcSticky}")
  | .none => (mkCase [1] [[]] [1], [.dec 0], "")

/-- Run the witness of `w` under the mutation `m`: its errors. -/
def runWitness (m w : Mutation) : List String :=
  let (cs, steps, _) := witness w
  ((runCaseWith m cs (some steps) 0 {}).run' 1).2

-- Unmutated, every witness agrees; mutated, each gives its disagreement.
#guard Mutation.all.all fun (_, w, _) => (runWitness .none w).isEmpty
#guard Mutation.all.all fun (_, w, _) =>
  (runWitness w w).any fun e => (e.splitOn (witness w).2.2).length > 1
-- `mark-extra`'s witness fails the marked-set comparison only
#guard (runWitness .markExtra .markExtra).length == 1

/-- A heap where `lean_mark_mt` must stop at a multi-threaded child with
an unshared grandchild behind it (outside the generator's heaps, whose
shared objects' children are shared or persistent). -/
def stopCase : Case := mkCase [1, -2, 1] [[1], [2], []] [1, 0, 0]

-- both sides mark the root alone, and agree
#guard (pStep .none 3 ((List.range 3).zip stopCase.objs.toList) (.markMt 0)).toOption.map
  (·.marked) == some [nodeAddr 0]
#guard leanMarks (stopCase.objs.map fun o => some (Int32.ofInt o.1.rc)) stopCase.children
  RCModel.isUnshared 0 == [0]
#guard ((runCaseWith .none stopCase (some [.markMt 0]) 0 {}).run' 1).2.isEmpty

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
