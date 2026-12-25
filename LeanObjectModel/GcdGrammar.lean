/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.DecGrammar
public import Init.Data.Nat.Big.Div

/-!
# The gcd call's trace grammar (OP3-5-WRITERS-GCD)

Trusted (docs/TRUST.md): the trace of a successful run of the pinned,
initialized 64-bit `lean_nat_gcd` export (`BigRuntime.c:10330-10435`,
`Big_gcd`, `Big/Div.c:2894-3011`), parametric in the tracked original
heap operand. Value mirrors and the Newton finish's branch read from the
toolchain's own definitions (in `LeanObjectModel/GcdFacts.lean`:
`gcdNewtonCore` with `newtonFinish a b` as its continuation is
`divModNewton`, `gcdNewtonCore_finish`; `gcdFinBranch` names the branch,
and dispatching on that label gives `newtonFinish`'s `Res`,
`gcdFinBranch_spec`);
the skeleton from the operands' values and a stream of finish choices,
each the actual estimate's branch, with structural fuel; the actions, the
cursor, the private edges and the trace on one `GRunS.SeqOn` spine at
`PhaseR × GcdCursor`.

Scope: the grammar matches successful executions of the pinned,
initialized 64-bit `lean_nat_gcd` export through its return, before the
boxed wrapper drops its arguments, in which the release tests on the
original heap operands read the current count (a stale read, which the
`m_rc` premise's relaxed loads allow and whose effect on a frozen count
`lean.h:667-676` bounds by the sticky band, is outside it:
RELAXRF-DROP, open). The arms are intended exact at the
states the embedding reaches; the theorems are the proof files'.
-/

@[expose] public section

namespace LeanObjectModel

/-! ## Value mirrors -/

/-- `bitLen` (`Big/Div.lean:217-224`) of a normalized value: `0` at `0`,
else one more than the top bit's index. -/
def gcdBitLen (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

/-- `divMod`'s dispatch (`Big/Div.lean:305-308`): Newton when the
divisor has at least 24576 bits and the dividend at least that many
more. -/
def gcdNewton (x y : Nat) : Prop := 24576 ≤ gcdBitLen y ∧ gcdBitLen y + 24576 ≤ gcdBitLen x

instance (x y : Nat) : Decidable (gcdNewton x y) := by unfold gcdNewton; infer_instance

/-- `divModBasecase`'s branch (`Big/Div.lean:203-212`), in its order. -/
inductive GcdBase where
  /-- `cmp a b == .lt`: `(empty, a)`, the dividend moved. -/
  | lt
  /-- a one-limb divisor: `divModSmall`. -/
  | small
  /-- Knuth, with the divisor's normalizing shift zero or not
  (`Big/Div.lean:194-201`). -/
  | knuth (shifted : Bool)
  /-- the size limit: `Res.oom`, outside successful returns. -/
  | sizeLimit
  deriving DecidableEq, Repr

/-- `divModBasecase`'s branch on values, `y ≠ 0` (the loop's head tests
it). The Knuth shift `63 - log2 (top limb)` is zero exactly when the
divisor's bit length is a multiple of 64. -/
def gcdBasecase (x y : Nat) : GcdBase :=
  if x < y then .lt
  else if decLimbs y = 1 then .small
  else if (decLimbs x + 1) * 8 ≤ decMaxBytes then .knuth (gcdBitLen y % 64 != 0)
  else .sizeLimit

/-- A Newton finish's branch, read at its guard cuts
(`Big/Div.c:2686-2729`): the size check failing (fallback to the
basecase), or passing with the product above the dividend (`down`) or
not (`up`). -/
inductive GcdFin where
  | fallback
  | down
  | up
  deriving DecidableEq, Repr

/-- The runtime's `BigNat` of a value within its bound
(`Lean.Runtime.Big.BigNat`, `Init/Data/Nat/Big/Basic.lean:69-72`): its
bytes `bigNatBytes`. -/
def gcdBig (n : Nat) : Option Lean.Runtime.Big.BigNat :=
  if h : (bigNatBytes n).length ≤ Lean.Runtime.Big.maxBytes + 1 then
    some ⟨⟨(bigNatBytes n).toArray⟩, by simp [ByteArray.size, bigNatBytes_length], by
      simpa [ByteArray.size] using h⟩
  else none

open Lean.Runtime.Big in
/-- `divModNewton`'s body (`Init/Data/Nat/Big/Div.lean:292-299`)
verbatim, its final `newtonFinish a b` call the continuation `k`:
`divModNewton a b = gcdNewtonCore a b (newtonFinish a b)`
(`gcdNewtonCore_finish`). -/
def gcdNewtonCore {α : Type} (a b : BigNat) (k : BigNat → Res α) : Res α := do
  let m := bitLen b
  let n := bitLen a
  let L := n - m + 1
  let x ← recip b L
  let s := if n > L + 64 then n - (L + 64) else 0
  k (shiftRight (← mul (shiftRight a s) x) (m + L - s))

open Lean.Runtime.Big in
/-- `newtonFinish`'s two tests (`Init/Data/Nat/Big/Div.lean:285-289`),
naming the branch taken, the product `mul q b` read by `.get` where
`newtonFinish` binds it: dispatching on the label, the multiplication's
bind kept in the `.down` and `.up` arms, gives `newtonFinish`'s `Res`
(`gcdFinBranch_spec`). -/
def gcdFinBranch (a b q : BigNat) : GcdFin :=
  if q.n + b.n ≤ a.n + 2 then
    if cmp (mul q b).get a == .gt then .down else .up
  else .fallback

/-- **The Newton finish's branch on the actual estimate** (trusted): the
branch `newtonFinish` takes on the estimate `divModNewton` computes, for
the runtime's `BigNat`s of `x` and `y`; `.fallback` off their bound
(unreachable: the operands are `Nat` objects, `gcdBig_isSome_of_isNat`, on
64-bit platforms) or where the estimate fails the size check. The branch
is read from the estimate's `.get` whatever its `ok`: a run in which the
estimate's `Res` fails ends before the guard, so no successful run reads
that branch. On a run that fits, `(2 * decLimbs x + 8) * 8 ≤ maxBytes`,
the branch is not `.fallback` (`gcdFinOf_ne_fallback`). The estimate's
operations (`Div.lean:232-261`, `Div.lean:292-299`) fail in their `Res`
only through `Res.oom` (`Basic.lean:255`; `outOfMemory`,
`Basic.lean:180`), each compiled to `lean_bignum_panic_out_of_memory`
(`Basic.c:1555`, `Basic.c:1612`, `Basic.c:2188`, `Basic.c:3348`,
`Mul.c:376`, `Mul.c:632`, `Mul.c:767`, `Mul.c:825`, `Mul.c:962`,
`Div.c:1890`), declared noreturn (`lean.h:460`) and panicking
(`object.cpp:1442-1444`); an allocation the allocator cannot satisfy
panics in the allocator instead (`lean_internal_panic_out_of_memory`:
`lean.h:541-562`, `mimalloc.cpp:39-52`, `object.cpp:354-377`). Each
panic ends the process (`object.cpp:95-103`). -/
def gcdFinOf (x y : Nat) : GcdFin :=
  match gcdBig x, gcdBig y with
  | some a, some b => (gcdNewtonCore a b fun q => pure (gcdFinBranch a b q)).get
  | _, _ => .fallback

/-! ## Origins and events -/

/-- Where a reference the loop moves came from: an original heap operand
(retained at entry), a converted scalar operand (`ofUInt64`), or the
loop's own arithmetic. -/
inductive GcdOrigin where
  | opA
  | opB
  | convA
  | convB
  | scratch
  deriving DecidableEq, Repr

/-- The skeleton's events, each naming the origin of the reference it
acts on where one matters. -/
inductive GcdEv where
  /-- the export's retain of a heap operand (`BigRuntime.c:10420` for
  `a`, `10398` for `b`). -/
  | retainOp (o : GcdOrigin)
  /-- a scalar operand's conversion, its returned reference bound. -/
  | convOp (o : GcdOrigin)
  /-- the state pair adopted (`Big/Div.c:3003-3005`). -/
  | adoptState
  /-- the old state retired and freed without dropping its fields
  (`lean_del_object`, `Big/Div.c:2927`; a free of the constructor alone,
  `lean.h:806-811`). -/
  | retireState
  | freeState
  /-- the loop's retain of the divisor (`Big/Div.c:2928`). -/
  | retainDiv (o : GcdOrigin)
  /-- a basecase drop of the divisor (`lt`: 1965; `small`: 1913; Knuth
  unshifted: 1682; shifted: 1624) or dividend (`small`: 1915; Knuth:
  1901). -/
  | dropDivisor (o : GcdOrigin) (b : GcdBase)
  | dropDividend (o : GcdOrigin) (b : GcdBase)
  /-- Newton's retain of the divisor for `recip` (`Big/Div.c:2740`). -/
  | retainNewton (o : GcdOrigin)
  /-- `recip`'s truncation drop (`Big/Div.c:2223`), its retain for the
  child (2088) and its drop after the child (2096). -/
  | recipTrunc (o : GcdOrigin)
  | recipRetain (o : GcdOrigin)
  | recipDrop (o : GcdOrigin)
  /-- `recip`'s base on a divisor of this origin (`Big/Div.c:2168`):
  the basecase's divisor drop. -/
  | recipBase (o : GcdOrigin) (shifted : Bool)
  /-- the finish's guard cuts and drops (`Big/Div.c:2686-2729`). -/
  | finGuard (f : GcdFin)
  | finDropX (o : GcdOrigin)
  | finDropY (o : GcdOrigin)
  /-- the basecase's `lt` result `(empty, X)` adopted, the dividend of
  origin `o` moved into its slot 1 (`Big/Div.c:1967-1970`). -/
  | publishMoved (o : GcdOrigin)
  /-- any other division's result, a scratch pair of scratch fields,
  published by the division's own private work. -/
  | publishScratch
  /-- the result retired at its exclusive unpack, the quotient dropped
  (`Big/Div.c:2936`), slot 0's pointer written (`Big/Div.c:2954`), re-adopted. -/
  | retireResult
  | dropQuot
  | initSlot0
  | readoptResult
  /-- the exit (`Big/Div.c:2974-2980`): the result's retain (`Big/Div.c:3008`, the
  call's own: no temporary event), the final state's teardown (3009:
  retired, slot 0 dropped, the slot-1 zero retired and linked, the pair
  then the zero freed). -/
  | retainResult (o : GcdOrigin)
  | retireFinal
  | dropFinal0 (o : GcdOrigin)
  | retireZero
  | linkZero
  | freeFinal
  | freeZero
  /-- the export's small result boxed, its reference dropped
  (`BigRuntime.c:10385`). -/
  | boxResult (o : GcdOrigin)
  deriving DecidableEq, Repr

/-- How a skeleton ends. -/
inductive GcdStatus where
  | done
  | outOfFuel
  | needsFinish
  | sizeLimit
  | badChoice
  deriving DecidableEq, Repr

/-- `recip`'s events on its incoming divisor of origin `o`, bit length
`m`, at precision `L` (`Big/Div.lean:232-261`): truncation drops it and
continues on scratch; the base (`L < 2048`) passes it to the basecase as
divisor; else a retain, the child at `L / 2 + 1`, and the drop after.
Structural on `fuel`. -/
def gcdRecipEvs (o : GcdOrigin) (m : Nat) : Nat → Nat → List GcdEv
  | 0, _ => []
  | fuel + 1, L =>
    if L + 64 < m then [.recipTrunc o]
    else if L < 2048 then [.recipBase o (m % 64 != 0)]
    else .recipRetain o :: gcdRecipEvs o m fuel (L / 2 + 1) ++ [.recipDrop o]

/-- One division's events on the dividend `x` (origin `ox`) and divisor
`y` (origin `oy`), with the finish choices `fin`: the events, the
status, the result's slot-1 origin, and the unused choices. -/
def gcdDivEvs (ox oy : GcdOrigin) (x y : Nat) (fin : List GcdFin) :
    List GcdEv × GcdStatus × GcdOrigin × List GcdFin :=
  let base (b : GcdBase) : List GcdEv × GcdStatus × GcdOrigin :=
    match b with
    | .lt => ([.dropDivisor oy .lt, .publishMoved ox], .done, ox)
    | .small => ([.dropDivisor oy .small, .dropDividend ox .small, .publishScratch], .done, .scratch)
    | .knuth sh =>
      ([.dropDivisor oy (.knuth sh), .dropDividend ox (.knuth sh), .publishScratch], .done, .scratch)
    | .sizeLimit => ([], .sizeLimit, .scratch)
  if gcdNewton x y then
    let pre := .retainNewton oy ::
      gcdRecipEvs oy (gcdBitLen y) 64 (gcdBitLen x - gcdBitLen y + 1)
    match fin with
    | [] => (pre, .needsFinish, .scratch, [])
    | f :: _ =>
    if f ≠ gcdFinOf x y then (pre, .badChoice, .scratch, []) else
    match fin with
    | [] => (pre, .needsFinish, .scratch, [])
    | .fallback :: rest =>
      let r := base (gcdBasecase x y)
      (pre ++ .finGuard .fallback :: r.1, r.2.1, r.2.2, rest)
    | .down :: rest =>
      (pre ++ [.finGuard .down, .finDropY oy, .finDropX ox, .publishScratch], .done, .scratch, rest)
    | .up :: rest =>
      (pre ++ [.finGuard .up, .finDropX ox, .finDropY oy, .publishScratch], .done, .scratch, rest)
  else
    let r := base (gcdBasecase x y)
    (r.1, r.2.1, r.2.2, fin)

/-- Euclid's loop (`Big/Div.lean:313-319`, `Big/Div.c:2894-2997`) from
the state `[x, y]` of origins `ox`, `oy`, then the exit's teardown;
structural on `fuel`, the iterations inspected. -/
def gcdLoop : Nat → Nat → GcdOrigin → Nat → GcdOrigin → List GcdFin → List GcdEv × GcdStatus
  | 0, _, _, _, _, _ => ([], .outOfFuel)
  | fuel + 1, x, ox, y, oy, fin =>
    if y = 0 then
      ([.retainResult ox, .retireFinal, .dropFinal0 ox, .retireZero, .linkZero, .freeFinal,
        .freeZero] ++ (if SmallNat x then [.boxResult ox] else []), .done)
    else
      let d := gcdDivEvs ox oy x y fin
      let head := [.retireState, .freeState, .retainDiv oy] ++ d.1
      if d.2.1 = .done then
        let rest := gcdLoop fuel y oy (x % y) d.2.2.1 d.2.2.2
        (head ++ [.retireResult, .dropQuot, .initSlot0, .readoptResult] ++
          rest.1, rest.2)
      else (head, d.2.1)

/-- **The gcd call's skeleton** (`lean_nat_gcd`, `BigRuntime.c:10330-10435`):
both scalar, nothing; else `a` then `b` retained (heap) or converted
(scalar), the state adopted, and the loop. The events depend on the
values alone: operand aliasing (`a = b`) is address equality in the
cursor's bindings (`GcdRoles`). Each finish choice must be the actual
estimate's branch (`gcdFinOf`), else `.badChoice`. -/
def gcdSkel (fuel xa xb : Nat) (fin : List GcdFin) : List GcdEv × GcdStatus :=
  if SmallNat xa ∧ SmallNat xb then ([], .done)
  else
    let oa : GcdOrigin := if SmallNat xa then .convA else .opA
    let ob : GcdOrigin := if SmallNat xb then .convB else .opB
    let ea : GcdEv := if SmallNat xa then .convOp oa else .retainOp oa
    let eb : GcdEv := if SmallNat xb then .convOp ob else .retainOp ob
    let l := gcdLoop fuel xa oa xb ob fin
    (ea :: eb :: .adoptState :: l.1, l.2)

/-! ## Actions -/

/-- The two operands of `lean_nat_gcd`. -/
inductive GcdSide where
  | a
  | b
  deriving DecidableEq, Repr

/-- The references an RC action names, by role (an address the cursor
binds, `GcdCursor.role`): the operands' resolved references before the
state adopts them, the division's dividend and divisor, the result's
quotient, the final state's slot 0 (the exit's retain), its moved
reference after the final retirement, and the reserved result. -/
inductive GcdRole where
  | refA
  | refB
  | divX
  | divY
  | quot
  | st0
  | fin0
  | resv
  deriving DecidableEq, Repr

/-- A retain's form: a whole increment at a positive count, one at a
count it leaves, a stale skip, or a split check and landing. -/
inductive GcdInc where
  | imm
  | skip
  | stale
  | check
  | land
  deriving DecidableEq, Repr

/-- A drop's form: a whole nonfreeing decrement, a freeing one of a
childless object at count 1, or a split release's check and nonfinal
landing. -/
inductive GcdDec where
  | whole
  | free
  | relCheck
  | relLand
  deriving DecidableEq, Repr

/-- **The gcd call's actions** (trusted). The RC family on a role;
the annotations `bindConv`, `bindRes` (no step of their own:
each is read at the cut of the next real action, `GcdAction`); and the
pair and raw-block actions. -/
inductive GcdAct where
  | inc (r : GcdRole) (k : GcdInc)
  | dec (r : GcdRole) (k : GcdDec)
  /-- a scalar operand's converted reference bound (annotation). -/
  | bindConv (side : GcdSide)
  /-- a scratch division result bound (annotation). -/
  | bindRes
  | adoptLtZero
  | adoptState
  | retireState
  | freeState
  | adoptResMoved
  | retireRes
  | initSlot0
  | readopt
  | retireFinal
  | retireZero
  | linkZero
  | freeFinal
  | freeZero
  deriving DecidableEq, Repr

/-- An annotation: no step of its own. -/
def GcdAct.annot : GcdAct → Bool
  | .bindConv _ | .bindRes => true
  | _ => false

/-- A retain of the role `r`'s expansions. -/
inductive GcdRetExp (r : GcdRole) : List GcdAct → Prop
  | imm : GcdRetExp r [.inc r .imm]
  | skip : GcdRetExp r [.inc r .skip]
  | stale : GcdRetExp r [.inc r .stale]
  | split : GcdRetExp r [.inc r .check, .inc r .land]

/-- A drop of the role `r`'s expansions. -/
inductive GcdDropExp (r : GcdRole) : List GcdAct → Prop
  | whole : GcdDropExp r [.dec r .whole]
  | free : GcdDropExp r [.dec r .free]
  | split : GcdDropExp r [.dec r .relCheck, .dec r .relLand]

/-- **An event's expansions** (trusted). `recipBase` has none: the
original divisor never reaches `recip`'s base untruncated. -/
inductive GcdEvExp : GcdEv → List GcdAct → Prop
  | retainA {acts : List GcdAct} : GcdRetExp .refA acts → GcdEvExp (.retainOp .opA) acts
  | retainB {acts : List GcdAct} : GcdRetExp .refB acts → GcdEvExp (.retainOp .opB) acts
  | convA : GcdEvExp (.convOp .convA) [.bindConv .a]
  | convB : GcdEvExp (.convOp .convB) [.bindConv .b]
  | adoptState : GcdEvExp .adoptState [.adoptState]
  | retireState : GcdEvExp .retireState [.retireState]
  | freeState : GcdEvExp .freeState [.freeState]
  | retainDiv {o : GcdOrigin} {acts : List GcdAct} : GcdRetExp .divY acts →
      GcdEvExp (.retainDiv o) acts
  | dropDivisor {o : GcdOrigin} {b : GcdBase} {acts : List GcdAct} : GcdDropExp .divY acts →
      GcdEvExp (.dropDivisor o b) acts
  | dropDividend {o : GcdOrigin} {b : GcdBase} {acts : List GcdAct} : GcdDropExp .divX acts →
      GcdEvExp (.dropDividend o b) acts
  | retainNewton {o : GcdOrigin} {acts : List GcdAct} : GcdRetExp .divY acts →
      GcdEvExp (.retainNewton o) acts
  | recipTrunc {o : GcdOrigin} {acts : List GcdAct} : GcdDropExp .divY acts →
      GcdEvExp (.recipTrunc o) acts
  | recipRetain {o : GcdOrigin} {acts : List GcdAct} : GcdRetExp .divY acts →
      GcdEvExp (.recipRetain o) acts
  | recipDrop {o : GcdOrigin} {acts : List GcdAct} : GcdDropExp .divY acts →
      GcdEvExp (.recipDrop o) acts
  | finGuard (f : GcdFin) : GcdEvExp (.finGuard f) []
  | finDropX {o : GcdOrigin} {acts : List GcdAct} : GcdDropExp .divX acts →
      GcdEvExp (.finDropX o) acts
  | finDropY {o : GcdOrigin} {acts : List GcdAct} : GcdDropExp .divY acts →
      GcdEvExp (.finDropY o) acts
  | publishMoved {o : GcdOrigin} : GcdEvExp (.publishMoved o) [.adoptLtZero, .adoptResMoved]
  | publishScratch : GcdEvExp .publishScratch [.bindRes]
  | retireResult : GcdEvExp .retireResult [.retireRes]
  | dropQuot {acts : List GcdAct} : GcdDropExp .quot acts → GcdEvExp .dropQuot acts
  | initSlot0 : GcdEvExp .initSlot0 [.initSlot0]
  | readoptResult : GcdEvExp .readoptResult [.readopt]
  | retainResult {o : GcdOrigin} {acts : List GcdAct} : GcdRetExp .st0 acts →
      GcdEvExp (.retainResult o) acts
  | retireFinal : GcdEvExp .retireFinal [.retireFinal]
  | dropFinal0 {o : GcdOrigin} {acts : List GcdAct} : GcdDropExp .fin0 acts →
      GcdEvExp (.dropFinal0 o) acts
  | retireZero : GcdEvExp .retireZero [.retireZero]
  | linkZero : GcdEvExp .linkZero [.linkZero]
  | freeFinal : GcdEvExp .freeFinal [.freeFinal]
  | freeZero : GcdEvExp .freeZero [.freeZero]
  | boxResult {o : GcdOrigin} {acts : List GcdAct} : GcdDropExp .resv acts →
      GcdEvExp (.boxResult o) acts

/-- A list of events expands, event by event (trusted). -/
inductive GcdEvsExp : List GcdEv → List GcdAct → Prop
  | nil : GcdEvsExp [] []
  | cons {e : GcdEv} {es : List GcdEv} {acts rest : List GcdAct} :
      GcdEvExp e acts → GcdEvsExp es rest → GcdEvsExp (e :: es) (acts ++ rest)

/-- **`word` expands a completed skeleton** of the operands' values
under the finish choices `fin` (trusted). -/
def GcdExpands (xa xb : Nat) (fin : List GcdFin) (word : List GcdAct) : Prop :=
  ∃ fuel evs, gcdSkel fuel xa xb fin = (evs, .done) ∧ GcdEvsExp evs word

/-! ## The cursor -/

/-- The operands: the words `a`, `b` the export receives, their
values, and the tracked side. -/
structure GcdArgs where
  a : Nat
  b : Nat
  xa : Nat
  xb : Nat
  side : GcdSide

/-- The tracked original heap operand, if the tracked side is one. -/
def GcdArgs.target (g : GcdArgs) : Option Nat :=
  match g.side with
  | .a => if SmallNat g.xa then none else some g.a
  | .b => if SmallNat g.xb then none else some g.b

/-- The original operands that are objects (heap `Nat`s): borrowed by
the call, kept by everything but their own RC actions. -/
def GcdArgs.heapOps (g : GcdArgs) : List Nat :=
  (if SmallNat g.xa then [] else [g.a]) ++ (if SmallNat g.xb then [] else [g.b])

/-- A pair of the call's, live at `q` with its two fields, or retired
to its raw block `(q, extent)`. -/
inductive GcdPair where
  | live (q f₀ f₁ : Nat)
  | retired (q extent : Nat)
  deriving DecidableEq, Repr

/-- The final zero: live, or retired to its raw block. -/
inductive GcdBlk where
  | live (z : Nat)
  | retired (z extent : Nat)
  deriving DecidableEq, Repr

/-- **The cursor** (trusted): the remaining actions and the bindings:
the operands' resolved references (`ra`, `rb`, until the state adopts
them), the state pair, the division's `X` and `Y`, the result pair and,
after its retirement, its quotient and remainder, the final state's
moved slot 0 (`fin0`), the final zero, the reserved result. -/
structure GcdCursor where
  rest : List GcdAct
  ra : Option Nat
  rb : Option Nat
  st : Option GcdPair
  x : Option Nat
  y : Option Nat
  vals : Option (Nat × Nat)
  ltZero : Option Nat
  res : Option GcdPair
  quot : Option Nat
  rem : Option Nat
  fin0 : Option Nat
  zero : Option GcdBlk
  resv : Option Nat

/-- A run's start: `word` to do, nothing bound. -/
def GcdCursor.start (word : List GcdAct) : GcdCursor :=
  { rest := word, ra := none, rb := none, st := none, x := none, y := none, vals := none,
    ltZero := none, res := none, quot := none, rem := none, fin0 := none, zero := none,
    resv := none }

/-- A run's end: nothing to do, nothing bound but the reserved result. -/
def GcdCursor.final (ro : Option Nat) : GcdCursor := { GcdCursor.start [] with resv := ro }

/-- A live pair's addresses: the block and its fields. -/
def GcdPair.liveAddrs : Option GcdPair → List Nat
  | some (.live q f₀ f₁) => [q, f₀, f₁]
  | _ => []

/-- A retired pair's raw block. -/
def GcdPair.block : Option GcdPair → List (Nat × Nat)
  | some (.retired q e) => [(q, e)]
  | _ => []

/-- **The live objects the cursor binds** (trusted). -/
def GcdCursor.liveAddrs (cur : GcdCursor) : List Nat :=
  cur.ra.toList ++ cur.rb.toList ++ GcdPair.liveAddrs cur.st ++ cur.x.toList ++ cur.y.toList ++
    cur.ltZero.toList ++ GcdPair.liveAddrs cur.res ++ cur.quot.toList ++ cur.rem.toList ++ cur.fin0.toList ++
    (match cur.zero with | some (.live z) => [z] | _ => []) ++ cur.resv.toList

/-- **The raw blocks the cursor binds** (trusted): retired pairs and
the retired zero, each the call's token until its free. -/
def GcdCursor.rawBlocks (cur : GcdCursor) : List (Nat × Nat) :=
  GcdPair.block cur.st ++ GcdPair.block cur.res ++
    (match cur.zero with | some (.retired z e) => [(z, e)] | _ => [])

/-- Every address the cursor binds, with the heap operands. -/
def GcdCursor.addrs (g : GcdArgs) (cur : GcdCursor) : List Nat :=
  g.heapOps ++ cur.liveAddrs ++ cur.rawBlocks.map Prod.fst

/-- The role's bound address. -/
def GcdCursor.role (cur : GcdCursor) : GcdRole → Option Nat
  | .refA => cur.ra
  | .refB => cur.rb
  | .divX => cur.x
  | .divY => cur.y
  | .quot => cur.quot
  | .st0 => match cur.st with | some (.live _ f₀ _) => some f₀ | _ => none
  | .fin0 => cur.fin0
  | .resv => cur.resv

/-- The blocks the cursor binds: the pairs' and the zero's, live or
retired. -/
def GcdCursor.blocks (cur : GcdCursor) : List Nat :=
  (match cur.st with | some (.live q _ _) | some (.retired q _) => [q] | none => []) ++
    (match cur.res with | some (.live q _ _) | some (.retired q _) => [q] | none => []) ++
    (match cur.zero with | some (.live z) | some (.retired z _) => [z] | none => [])

/-- The references the cursor binds: the heap operands and every bound
reference that is not a block. -/
def GcdCursor.refs (g : GcdArgs) (cur : GcdCursor) : List Nat :=
  g.heapOps ++ cur.ra.toList ++ cur.rb.toList ++
    (match cur.st with | some (.live _ f₀ f₁) => [f₀, f₁] | _ => []) ++ cur.x.toList ++
    cur.y.toList ++ cur.ltZero.toList ++ (match cur.res with | some (.live _ f₀ f₁) => [f₀, f₁] | _ => []) ++
    cur.quot.toList ++ cur.rem.toList ++ cur.fin0.toList ++ cur.resv.toList

/-- **The cursor's roles** (trusted): every bound address an object
address; the pair blocks and the zero (live or retired) pairwise
distinct and apart from every bound reference. Operand aliasing
(`a = b`) and repeated slot identities are allowed. -/
def GcdRoles (g : GcdArgs) (cur : GcdCursor) : Prop :=
  (∀ b ∈ cur.addrs g, ¬ IsScalar b) ∧ cur.blocks.Nodup ∧ ∀ q ∈ cur.blocks, q ∉ cur.refs g

/-- The heap operands and the cursor's live objects other than `ex`
kept (trusted). -/
def GcdKeepsBut (g : GcdArgs) (cur : GcdCursor) (ex : List Nat) (c p : Nat → Nat)
    (s s' : RunState) : Prop :=
  ∀ b ∈ g.heapOps ++ cur.liveAddrs, b ∉ ex → DecKeeps c p s s' b

/-- The cursor's raw blocks other than `ex` kept (trusted): still the
call's tokens, still pending, their bytes unchanged. -/
def GcdRawKept (cur : GcdCursor) (ex : List (Nat × Nat)) (s s' : RunState) : Prop :=
  ∀ blk ∈ cur.rawBlocks, blk ∉ ex →
    s'.g.raw.count blk = s.g.raw.count blk ∧
    s'.g.V.pending.count blk = s.g.V.pending.count blk ∧
    (s'.mineTok blk ↔ s.mineTok blk) ∧ ∀ x, blk.1 ≤ x → x < blk.1 + blk.2 → s'.g.rd x = s.g.rd x

/-- A big `Nat` object of value `v` at `w`: its bytes `v`'s, whatever
the value's size (a converted scalar is an object too). -/
def GcdVal (H : LeanHeap) (w v : Nat) : Prop := IsBigNum H w (bigNatBytes v)

/-! ## Annotations -/

/-- **An annotation read at a cut** (trusted), binding as it says:
- `bindConv side`: the side's converted reference (`ofUInt64`'s result,
  private), an object of the operand's value apart from every binding,
  the call's;
- `bindRes`: a scratch result pair of the call's, apart from every
  binding with its fields, the quotient and remainder of the division's
  values (`vals`, bound at the state's retirement).
Both are value-checked handoffs: they certify the bound object's value
and apartness, not which private step produced it; the pair's
exclusivity is the matched `retireRes`'s. -/
def GcdAnnot (g : GcdArgs) (s : RunState) (cur : GcdCursor) : GcdAct → GcdCursor → Prop
  | .bindConv .a, cur₁ =>
    cur.ra = none ∧ ∃ z, z ∉ cur.addrs g ∧ GcdVal s.g.V.heap z g.xa ∧ 1 ≤ s.mine z ∧
      cur₁ = { cur with ra := some z }
  | .bindConv .b, cur₁ =>
    cur.rb = none ∧ ∃ z, z ∉ cur.addrs g ∧ GcdVal s.g.V.heap z g.xb ∧ 1 ≤ s.mine z ∧
      cur₁ = { cur with rb := some z }
  | .bindRes, cur₁ =>
    cur.res = none ∧ ∃ q f₀ f₁ h vx vy, cur.vals = some (vx, vy) ∧ q ∉ cur.addrs g ∧
      f₀ ∉ cur.addrs g ∧ f₁ ∉ cur.addrs g ∧ q ≠ f₀ ∧ q ≠ f₁ ∧ 1 ≤ s.mine q ∧
      s.g.V.heap q = some (h, .ctor [f₀, f₁] []) ∧ h.tag = 0 ∧
      GcdVal s.g.V.heap f₀ (vx / vy) ∧ GcdVal s.g.V.heap f₁ (vx % vy) ∧
      cur₁ = { cur with res := some (.live q f₀ f₁) }
  | _, _ => False

/-- Annotations in order, each at the same cut. -/
def GcdAnnots (g : GcdArgs) (s : RunState) : List GcdAct → GcdCursor → GcdCursor → Prop
  | [], cur, cur₁ => cur₁ = cur
  | an :: ans, cur, cur₁ => ∃ cur₂, GcdAnnot g s cur an cur₂ ∧ GcdAnnots g s ans cur₂ cur₁

/-! ## One action -/

/-- A role's binding after an RC action on it: a retain of an
operand's resolves it, the exit's retain reserves the result, a drop
ends the dividend's, the quotient's, the moved slot 0's and the
reservation's (the divisor's slot reference outlives its drops). -/
def GcdCursor.afterRc (g : GcdArgs) (cur : GcdCursor) (b : Nat) (inc : Bool) : GcdRole → GcdCursor
  | .refA => if inc then { cur with ra := some g.a } else cur
  | .refB => if inc then { cur with rb := some g.b } else cur
  | .st0 => if inc then { cur with resv := some b } else cur
  | .divX => if inc then cur else { cur with x := none }
  | .quot => if inc then cur else { cur with quot := none }
  | .fin0 => if inc then cur else { cur with fin0 := none }
  | .resv => if inc then cur else { cur with resv := none }
  | .divY => cur

/-- The address an RC action names: an operand's original word for its
resolving retain, else the role's binding. -/
def GcdCursor.rcAddr (g : GcdArgs) (cur : GcdCursor) : GcdRole → Option Nat
  | .refA => if cur.ra = none then some g.a else none
  | .refB => if cur.rb = none then some g.b else none
  | r => cur.role r

/-- **An RC action's operational content** on the address `b`
(trusted): as `DecActOp`'s retains and drops of `a`, at any address,
and a freeing drop of a childless object at count 1 (`lean_dec`'s
freeing path, a block of its extent). -/
def GcdIncOp (A : AddrProfile) (tid b : Nat) (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState)
    (φ' : PhaseR) : GcdInc → Prop
  | .imm => φ = .idle ∧ φ' = .idle ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single b q) ∧
      EnvPrimX A c p s.g s'.g ∧ (∃ o, s.g.V.heap b = some o ∧ 0 < o.1.rc) ∧
      IncRefN b 1 s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .skip => φ = .idle ∧ φ' = .idle ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single b q) ∧
      EnvPrimX A c p s.g s'.g ∧ (∃ o, s.g.V.heap b = some o ∧ (o.1.rc = 0 ∨ o.1.rc ≤ Layout.rcSticky)) ∧
      IncRefN b 1 s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .stale => φ = .idle ∧ φ' = .idle ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single b q) ∧
      StaleSkip A b 1 s.g s'.g
  | .check => φ = .idle ∧ φ' = .idle ∧ PendStepX A c p s.g s'.g ∧
      s'.g.pend = .staleCheck tid b :: s.g.pend
  | .land => φ = .idle ∧ φ' = .idle ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single b q) ∧
      CheckedLand A tid b 1 s.g s'.g

/-- A drop's operational content on `b` (trusted): a split release's
phase labelled a temporary's exactly when `b` is the tracked operand. -/
def GcdDecOp (A : AddrProfile) (tid : Nat) (g : GcdArgs) (b : Nat) (hf : Nat → Nat) (W : List Nat) (φ : PhaseR)
    (c p : Nat → Nat) (s s' : RunState) (φ' : PhaseR) : GcdDec → Prop
  | .whole => φ = .idle ∧ φ' = .idle ∧ (∀ q, c q = single b q) ∧ (∀ q, p q = 0) ∧
      EnvPrimX A c p s.g s'.g ∧
      ∃ o rc', s.g.V.heap b = some o ∧ decRef o.1.rc = some rc' ∧ (1 < o.1.rc ∨ rc' = o.1.rc) ∧
        s'.g.V.heap = s.g.V.heap.setRc b rc'
  | .free => φ = .idle ∧ φ' = .idle ∧ (∀ q, c q = single b q) ∧ (∀ q, p q = 0) ∧
      EnvPrimX A c p s.g s'.g ∧
      ∃ o, s.g.V.heap b = some o ∧ o.1.rc = 1 ∧ o.2.refs = [] ∧ s'.g.V.heap b = none ∧
        s'.g.L = s.g.L ∧ AllocBacked s.g.V b o ∧ DecRef b s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .relCheck => ∃ rcT, φ = .idle ∧ φ' = .rel b rcT (decide (g.target = some b)) ∧
      OwnRel A tid hf W (.check b rcT) c p s s'
  | .relLand => ∃ rcT, φ = .rel b rcT (decide (g.target = some b)) ∧ φ' = .idle ∧
      OwnRel A tid hf W (.commit b) c p s s'

/-- **The operational content of one action** (trusted), between the
cursors `cur` (after the cut's annotations) and `cur'`, whose `rest` is
`GcdAction`'s. Every arm keeps the heap operands and the live bindings
other than its operands (`GcdKeepsBut`) and the raw blocks other than
its own (`GcdRawKept`); RC arms name one address and leave the rest to
their primitive's exact effect.
- `adoptState`: the pair `(ra, rb)` adopted fresh (`Big/Div.c:3003-3005`);
- `retireState`/`retireRes`/`retireFinal`: the live pair retired at its
  exclusive unpack, its block the call's token, its fields bound (the
  division's `X`, `Y`; the quotient and remainder; the moved slot 0 and
  the zero);
- `freeState`/`freeFinal`: its block freed (`lean_del_object`,
  `Big/Div.c:2927`, which frees the constructor without dropping its
  fields, `lean.h:806-811`; `lean_dec_ref_cold`'s free,
  object.cpp:433-440);
  the block's membership in the raw blocks is not asked here, the
  cursor invariant supplying it (`GcdInvCore.retired`);
- `adoptLtZero`: the `lt` result's slot 0 adopted fresh, an empty
  one-byte scalar array (`lean_byte_array_replicate(0, 0)`,
  object.cpp:2319-2325);
- `adoptResMoved`: `(z, X)` adopted fresh (`Big/Div.c:1967-1970`),
  both references moved;
- `initSlot0`: the retired result's slot-0 word written with `Y`
  (`Big/Div.c:2954`), its token's; a plain store on the exclusive
  branch (`lean_ctor_set`, `Big/Div.c:2952-2954`, the slot's store
  alone, `lean.h:902-905`), so no pending operation and no marking
  changed;
- `readopt`: the block re-adopted as the new state `(Y, rem)`;
- `retireZero`/`linkZero`/`freeZero`: the final zero retired, its
  header word's low 48 bits set to the null link (object.cpp:317-351),
  freed after the pair (`freeZero`: the deletion loop's scalar-array
  arm, object.cpp:402-404; the block's membership in the raw
  blocks not asked, the cursor invariant supplying it,
  `GcdInvCore.retired`); the link is plain stores (`set_next`'s
  `memcpy`s, object.cpp:317-327, by `push_back`, object.cpp:329-332,
  onto the deletion loop's worklist, empty at its start and popped after
  the pair, object.cpp:478-484), so no pending operation and no marking
  changed. -/
def GcdActOp (A : AddrProfile) (tid : Nat) (hf : Nat → Nat) (g : GcdArgs) (W : List Nat)
    (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState) (φ' : PhaseR) (cur cur' : GcdCursor) :
    GcdAct → Prop
  | .inc r k => ∃ b, cur.rcAddr g r = some b ∧ GcdIncOp A tid b φ c p s s' φ' k ∧
      cur' = { (if k = .check then cur else cur.afterRc g b true r) with rest := cur'.rest }
  | .dec r k => ∃ b, cur.role r = some b ∧ GcdDecOp A tid g b hf W φ c p s s' φ' k ∧
      cur' = { (if k = .relCheck then cur else cur.afterRc g b false r) with rest := cur'.rest }
  | .adoptState => φ = .idle ∧ φ' = .idle ∧ cur.st = none ∧ GcdRawKept cur [] s s' ∧
      ∃ q ra rb h, cur.ra = some ra ∧ cur.rb = some rb ∧ q ∉ cur.addrs g ∧
        GcdKeepsBut g cur [ra, rb] c p s s' ∧ DecAdopts A c p s s' q (h, .ctor [ra, rb] []) ∧
        h.tag = 0 ∧
        cur' = { cur with rest := cur'.rest, ra := none, rb := none, st := some (.live q ra rb) }
  | .retireState => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ GcdRawKept cur [] s s' ∧
      cur.x = none ∧ cur.y = none ∧
      ∃ q f₀ f₁ o, cur.st = some (.live q f₀ f₁) ∧ s.g.V.heap q = some o ∧ o.1.tag = 0 ∧
        o.2 = .ctor [f₀, f₁] [] ∧ s'.g.V.heap q = none ∧ s'.mineTok (q, o.extent) ∧
        GcdKeepsBut g cur [q, f₀, f₁] c p s s' ∧
        ∃ vx vy, GcdVal s.g.V.heap f₀ vx ∧ GcdVal s.g.V.heap f₁ vy ∧
        cur' = { cur with rest := cur'.rest, st := some (.retired q o.extent), x := some f₀,
                          y := some f₁, vals := some (vx, vy) }
  | .freeState => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ (∀ q, c q = 0) ∧
      (∀ q, p q = 0) ∧ s'.g.resv = s.g.resv ∧ GcdKeepsBut g cur [] c p s s' ∧
      ∃ q e, cur.st = some (.retired q e) ∧ GcdRawKept cur [(q, e)] s s' ∧
        s'.g.raw = s.g.raw.erase (q, e) ∧ s'.g.V = { s.g.V with pending := s.g.V.pending.erase (q, e) } ∧
        cur' = { cur with rest := cur'.rest, st := none }
  | .adoptLtZero => φ = .idle ∧ φ' = .idle ∧ cur.ltZero = none ∧ GcdRawKept cur [] s s' ∧
      GcdKeepsBut g cur [] c p s s' ∧
      ∃ z h, z ∉ cur.addrs g ∧ DecAdopts A c p s s' z (h, .sarray 0 []) ∧ h.other = 1 ∧
        h.tag = Layout.tagScalarArray ∧ cur' = { cur with rest := cur'.rest, ltZero := some z }
  | .adoptResMoved => φ = .idle ∧ φ' = .idle ∧ cur.res = none ∧ GcdRawKept cur [] s s' ∧
      ∃ q z x h, cur.x = some x ∧ cur.ltZero = some z ∧ q ∉ cur.addrs g ∧
        GcdKeepsBut g cur [x, z] c p s s' ∧
        DecAdopts A c p s s' q (h, .ctor [z, x] []) ∧ h.tag = 0 ∧
        cur' = { cur with rest := cur'.rest, x := none, ltZero := none, res := some (.live q z x) }
  | .retireRes => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ GcdRawKept cur [] s s' ∧
      cur.quot = none ∧ cur.rem = none ∧
      ∃ q f₀ f₁ o, cur.res = some (.live q f₀ f₁) ∧ s.g.V.heap q = some o ∧ o.1.tag = 0 ∧
        o.2 = .ctor [f₀, f₁] [] ∧ s'.g.V.heap q = none ∧ s'.mineTok (q, o.extent) ∧
        GcdKeepsBut g cur [q, f₀, f₁] c p s s' ∧
        cur' = { cur with rest := cur'.rest, res := some (.retired q o.extent), quot := some f₀,
                          rem := some f₁ }
  | .initSlot0 => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ GcdKeepsBut g cur [] c p s s' ∧
      ∃ q e y, cur.res = some (.retired q e) ∧ cur.y = some y ∧ s.mineTok (q, e) ∧
        (q, e) ∈ s.g.raw ∧ GcdRawKept cur [(q, e)] s s' ∧ s'.mineTok = s.mineTok ∧
        WritesOnly s.g.rd s'.g.rd (q + Layout.ctorObjsOff) 8 ∧
        WordAt s'.g.rd (q + Layout.ctorObjsOff) y ∧ s'.g.V = s.g.V ∧
        s'.g.pend = s.g.pend ∧ s'.g.marks = s.g.marks ∧
        cur' = { cur with rest := cur'.rest }
  | .readopt => φ = .idle ∧ φ' = .idle ∧ cur.st = none ∧ cur.x = none ∧ cur.quot = none ∧
      ∃ q e y r h, cur.res = some (.retired q e) ∧ cur.y = some y ∧ cur.rem = some r ∧
        GcdRawKept cur [(q, e)] s s' ∧ GcdKeepsBut g cur [y, r] c p s s' ∧
        DecAdopts A c p s s' q (h, .ctor [y, r] []) ∧ h.tag = 0 ∧ Obj.extent (h, ObjBody.ctor [y, r] []) = e ∧
        cur' = { cur with rest := cur'.rest, st := some (.live q y r), y := none, vals := none,
                          res := none, rem := none }
  | .retireFinal => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ GcdRawKept cur [] s s' ∧
      cur.fin0 = none ∧ cur.zero = none ∧
      ∃ q f₀ f₁ o, cur.st = some (.live q f₀ f₁) ∧ s.g.V.heap q = some o ∧ o.1.tag = 0 ∧
        o.2 = .ctor [f₀, f₁] [] ∧ s'.g.V.heap q = none ∧ s'.mineTok (q, o.extent) ∧
        GcdKeepsBut g cur [q, f₀, f₁] c p s s' ∧
        cur' = { cur with rest := cur'.rest, st := some (.retired q o.extent), fin0 := some f₀,
                          zero := some (.live f₁) }
  | .retireZero => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ GcdRawKept cur [] s s' ∧
      ∃ z o cap d, cur.zero = some (.live z) ∧ s.g.V.heap z = some o ∧ o.2 = .sarray cap d ∧
        s'.g.V.heap z = none ∧ s'.mineTok (z, o.extent) ∧ GcdKeepsBut g cur [z] c p s s' ∧
        cur' = { cur with rest := cur'.rest, zero := some (.retired z o.extent) }
  | .linkZero => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ GcdKeepsBut g cur [] c p s s' ∧
      ∃ z e w, cur.zero = some (.retired z e) ∧ s.mineTok (z, e) ∧ (z, e) ∈ s.g.raw ∧
        GcdRawKept cur [(z, e)] s s' ∧ s'.mineTok = s.mineTok ∧ WritesOnly s.g.rd s'.g.rd z 8 ∧
        WordAt s.g.rd z w ∧ WordAt s'.g.rd z (w / 2 ^ 48 * 2 ^ 48) ∧ s'.g.V = s.g.V ∧
        s'.g.pend = s.g.pend ∧ s'.g.marks = s.g.marks ∧
        cur' = { cur with rest := cur'.rest }
  | .freeFinal => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ (∀ q, c q = 0) ∧
      (∀ q, p q = 0) ∧ s'.g.resv = s.g.resv ∧ GcdKeepsBut g cur [] c p s s' ∧
      ∃ q e, cur.st = some (.retired q e) ∧ GcdRawKept cur [(q, e)] s s' ∧
        s'.g.raw = s.g.raw.erase (q, e) ∧ s'.g.V = { s.g.V with pending := s.g.V.pending.erase (q, e) } ∧
        cur' = { cur with rest := cur'.rest, st := none }
  | .freeZero => φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ (∀ q, c q = 0) ∧
      (∀ q, p q = 0) ∧ s'.g.resv = s.g.resv ∧ GcdKeepsBut g cur [] c p s s' ∧ cur.st = none ∧
      ∃ z e, cur.zero = some (.retired z e) ∧ GcdRawKept cur [(z, e)] s s' ∧
        s'.g.raw = s.g.raw.erase (z, e) ∧ s'.g.V = { s.g.V with pending := s.g.V.pending.erase (z, e) } ∧
        cur' = { cur with rest := cur'.rest, zero := none }
  | _ => False

/-- **One action, exactly** (trusted): the cut's annotations, then the
next real action with its operational content. -/
def GcdAction (A : AddrProfile) (tid : Nat) (hf : Nat → Nat) (g : GcdArgs) (W : List Nat)
    (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState) (φ' : PhaseR) (cur cur' : GcdCursor) : Prop :=
  ∃ pre act cur₁, cur.rest = pre ++ act :: cur'.rest ∧ act.annot = false ∧
    GcdAnnots g s pre cur cur₁ ∧ GcdActOp A tid hf g W φ c p s s' φ' cur₁ cur' act

/-! ## Private edges -/

/-- **The forms of a private edge** (trusted): `DecPrivForm`'s, and the
copy of the persistent empty scalar array (`ByteArray.extract`'s
destination `ByteArray.empty`, `ByteArray/Basic.c:628-639`,
object.cpp:2249-2281, object.cpp:2337-2351), consuming the reference its load
supplies (a unit increment at count 0, `DecPrivForm`'s). -/
def GcdPrivForm (A : AddrProfile) (Q₀ : Nat → Prop) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  DecPrivForm A Q₀ c p s s' ∨
  (EnvPrimX A c p s.g s'.g ∧ ∃ (E : RuntimeEnv A) (x cap r : Nat) (h : ObjHdr),
    s.g.V.heap x = some (h, .sarray 0 []) ∧ h.rc = 0 ∧ (∀ q, c q = single x q) ∧
    (∀ q, p q = single r q) ∧ CopySarray E x cap s.g.V s.g.rd (.ok (r, s'.g.V, s'.g.rd)))

/-- **A private own edge** (trusted): at an allowed cut (no split
retain or release open), a closed form, no writer edge, no pending
operation changed, the heap operands and live bindings kept, every
field naming one by source and physical index unchanged, the raw blocks
kept. -/
def GcdPriv (A : AddrProfile) (Q₀ : Nat → Prop) (tid : Nat) (g : GcdArgs) (W : List Nat)
    (cur : GcdCursor) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  (∀ r rest, cur.rest ≠ .inc r .land :: rest ∧ cur.rest ≠ .dec r .relLand :: rest) ∧
  GcdPrivForm A Q₀ c p s s' ∧ ¬ WriterEdge tid W s s' ∧ s'.g.pend = s.g.pend ∧
  GcdKeepsBut g cur [] c p s s' ∧ GcdRawKept cur [] s s' ∧
  ∀ b ∈ g.heapOps ++ cur.liveAddrs, ∀ (y i : Nat),
    ((s'.g.V.heap y).bind fun o => o.2.fields[i]?) = some b ↔
    ((s.g.V.heap y).bind fun o => o.2.fields[i]?) = some b

/-! ## The trace -/

/-- **One own edge's cursor move** (trusted). -/
def GcdStep (A : AddrProfile) (Q₀ : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (g : GcdArgs)
    (W : List Nat) (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState) (φ' : PhaseR)
    (cur cur' : GcdCursor) : Prop :=
  GcdRoles g cur ∧ (GcdAction A tid hf g W φ c p s s' φ' cur cur' ∨
    (φ = .idle ∧ φ' = .idle ∧ cur' = cur ∧ GcdPriv A Q₀ tid g W cur c p s s'))

/-- **The gcd call's own edge** (trusted). -/
def GcdOwnE (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat)
    (g : GcdArgs) (W : List Nat) (x : PhaseR × GcdCursor) (c p : Nat → Nat) (s s' : RunState)
    (x' : PhaseR × GcdCursor) : Prop :=
  OwnE_R A Ψ Q₀ Q tid hf W x.1 c p s s' x'.1 ∧ GcdStep A Q₀ tid hf g W x.1 c p s s' x'.1 x.2 x'.2

/-- **The other threads' edge** (trusted): `EnvE_R`'s, the cursor kept. -/
def GcdEnvE (tid : Nat) (W : List Nat) (x : PhaseR × GcdCursor) (c p : Nat → Nat)
    (s s' : RunState) (x' : PhaseR × GcdCursor) : Prop :=
  EnvE_R tid W x.1 c p s s' x'.1 ∧ x'.2 = x.2

/-- **The entry** (trusted): no release or checked increment of the
call's in flight, the operands `Nat`s of their values. -/
def GcdEntry (tid : Nat) (g : GcdArgs) (s₀ : RunState) : Prop :=
  ClosedEntry tid s₀.g ∧ (∀ b, .staleCheck tid b ∉ s₀.g.pend) ∧
    IsNat s₀.g.V.heap g.a g.xa ∧ IsNat s₀.g.V.heap g.b g.xb

/-- **The result** (trusted): `r` the `Nat` `gcd xa xb` at the end; a
heap result the reserved reference, a small one boxed with no
reservation left. -/
def GcdReturn (g : GcdArgs) (s₀ : RunState) (tr : List RunStep) (ro : Option Nat) (r : Nat) :
    Prop :=
  IsNat (RunStep.last s₀ tr).g.V.heap r (Nat.gcd g.xa g.xb) ∧
    (if SmallNat (Nat.gcd g.xa g.xb) then ro = none else ro = some r)

/-- **The gcd call's trace** (trusted): from the entry, a word expanding
a completed skeleton under the choices `fin`, one `GRunS.SeqOn` spine at
`PhaseR × GcdCursor` from `.idle` with the whole word and no writer of
the call's to `.idle` with nothing left and nothing bound but the
reservation, and the result. -/
def GcdTraceOn (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (g : GcdArgs) (r : Nat) (s₀ : RunState) (tr : List RunStep)
    (fin : List GcdFin) (word : List GcdAct) : Prop :=
  GcdEntry tid g s₀ ∧ GcdExpands g.xa g.xb fin word ∧
  ∃ ro, GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (GcdOwnE A Ψ Q₀ Q tid hf g) (GcdEnvE tid) Q
      (fun _ => False) tid hf [] (.idle, GcdCursor.start word) s₀ tr (.idle, GcdCursor.final ro) ∧
    GcdReturn g s₀ tr ro r

end LeanObjectModel
