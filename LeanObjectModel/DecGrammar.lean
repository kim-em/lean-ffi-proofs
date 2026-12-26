/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.TempRunOn
public import LeanObjectModel.Repr.Objects

/-!
# The decimal split path's trace grammar (OP3-5-WRITERS-DEC)

`Nat.repr` of a big `Nat` `x` with at least `decimalSplitDigits` (160)
64-bit limbs (`a.n`: the constant is named for digits, `Div.lean:347-348`,
`Div.lean:380`) runs `Lean.Runtime.Big.toDecimal`'s split path
(`src/Init/Data/Nat/Big/Div.lean:344-383` at the pinned toolchain,
`scripts/runtime_audit.pins`): the power table `decimalPows`, then
`chunksRec` over it, splitting by `divMod` down to `chunksPadded` leaves,
each a `chunksLoop` and a zero fill (`Array.replicate`, `lean_mk_array`),
then `renderDecimal`. The argument `a` is borrowed (`@&`); the export
wrapper retains it once (`BigRuntime.lean:453-454`, its generated C
`BigRuntime.c:8063-8073`) and passes that reference down the recursion.

This file is the trusted reading of that execution, in three layers:
- **Value mirrors** (`decLimbs`, `decMaxBytes`, `decPows`, `decGuard`,
  `decChunks`): the runtime's arithmetic decisions as functions of the
  value, each one audit cell citing the Lean line it mirrors.
- **The skeleton** (`DecEv`, `decRecSkel`, `decSkel`): from the value
  alone, the ordered events of the call on `a`, on the pairs that carry
  `a`, on the zero object of a zero quotient, on the root accumulator, and
  each leaf's fill. Every other operation of the call is private
  (`DecPriv`). Both arms of `divMod` (basecase and Newton,
  `Div.lean:305-308`) consume the dividend exactly once, so the skeleton
  does not depend on which runs.
- **The trace** (`DecAct`, `DecExpands`, `DecAction`, `DecPriv`,
  `DecStep`, `DecTraceOn`): the skeleton's events expanded to model
  edges (a retain is a whole increment, a stale skip or a split check and
  landing; a drop a whole decrement or a split release; a fill its
  adoption, start, stores and finish), each edge matched exactly
  (`DecAction`) on the identities the cursor (`DecCursor`) binds, the
  private edges a closed list with an effect frame, the whole one
  `GRunS.SeqOn` spine at `PhaseR × DecCursor`.

Scope (docs/TRUST.md, STATUS.md): successful returns only; the
argument's release tests read the current count (the relaxed-read
reading of a stale test stays the open item it is); both of
`Nat.reprFast`'s once cells initialized at the call's entry (state 1;
it never reverts): the callee's own `Nat.reprFast` calls on its chunks
(`Basic.c:4260`, `Basic.c:4320`, through `renderDecimal`) then read
them warm, and they are the only once cells the callee reaches. A
caller whose cell is cold enters `lean_obj_once_cold`
(`object.cpp:2597-2605`), which, unless its recheck under the cell's
lock finds another caller's initialization published, runs the
initializer and marks the result persistent: for the first cell a boxed
128, which the marking skips, but for the second `natPow 2 64`'s heap
result, which no `DecPriv` form admits. The trace includes the nested
calls' heap effects (their table and `USize` branches); their warm
reads and scalar comparisons are no heap step. The run of
`lean_nat_big_to_decimal` alone, from its entry: excluded from the
first version (STATUS.md, DEC-RENDER-COLD and its follow-ups), with no
trace of it, are the outer `Nat.reprFast`'s own code around the call
(`l_Nat_reprFast` and its boxed wrapper, `Repr.c:1867-1910`),
that is its two `lean_obj_once` reads, warm or cold, its two
comparisons (the second, at a heap argument, of two heap operands,
`object.cpp:1471-1475`, retains and drops `a`,
`BigRuntime.c:9394-9449`), its table branch, its `USize` branch and
the wrapper's drop of its argument; and, with no grammar of its own,
the callee's branch below `decSplitDigits` limbs (its end state is
`NatBigToDecimal`'s, its run in `TempRunS`'s scope). The `Q₀` parameter is the domain the call's own
edges read against: `Q₀ = Q` for a shared argument, `Q₀ = fun b => Q b ∧
b ≠ a` reading `a` as lent to the call (`Q ∖ {a}`).

The arms are intended exact only at the states the embedding reaches:
states of the discipline that are laid out (but for the call's bound
fill destination, between its adoption and its writer's start, whose
size word is already its length), with well-formed tokens (`DisciplineS
∧ DecLaid ∧ TokensOK`, `DecCutWF`), together with the cursor's invariant
`DecInv` (not trusted; proved carried along the run), which includes the
bound zero's shape (`DecInv.zeroShape`: an empty scalar array, `.sarray
0 []`, of tag `Layout.tagScalarArray` and `other = 1`) and the bound
fill destination's capacity and size word, both its length
(`DecInv.fillShape`, from its adoption to its writer's finish). At other
states they may admit steps the runtime does not take. A private edge
(`DecPriv`) is exact only on its tracked frame: `a` and the cursor's
live objects (`DecKeepsBut`, no exception), every field naming one of
them by source and physical index, and a retired pair's raw block
(`DecRetiredKept`). Outside that frame, at the states the embedding
reaches too, it is constrained only by the closed forms (`DecPrivForm`),
`DecPriv`'s cut, no writer edge and no pending operation changed, and
the own-edge rules (`OwnE_R`): an allocator step may allocate, write and
free a raw block, adopt an encoded object, or retire an exclusive one to
a raw block, that the path does not; a unit increment or a live or whole
decrement may name any other object, so a balanced retain and drop of
one leaves the cursor and the ledger at `a` unchanged, and a whole
decrement may free it and what its deletion releases; an in-place update
may rewrite another object in any way its form allows, not only the
pinned routines' writes; and a copy (an exclusive full array's growth, a
string's at a capacity the primitive admits) may replace any other such
object by a fresh one, freeing the array or dropping the string. A split
check (`incCheck`) is `PendStepX.staleCheck`'s: the model records that
the check passed in its band, not which earlier count it read. The
theorems start from a matched trace at `Q₀ = Q`. `DecTraceOn.embed_disc`
(the embedding) and `DecTraceOn.sign` (its residue: the logged skips
ordered, the skipped retains `i` at most the skipped drops `d`, the
residue's ledger at `a` exactly `d - i`) assume `DisciplineS` at the
empty writer index, `Q a` and `s₀.mine a = 0`, and no layout or token
premise. `DecTraceOn.embed` assumes also `DecLaid` at the start cursor
and `TokensOK`, and concludes `DecCutWF` before and after every edge
(`DecCuts`). `DecRoles` is a precondition of each own edge (`DecStep`);
`DecInv` is the proof's, maintained separately; the other threads' edges
keep the cursor.

The definitions are trusted (docs/TRUST.md).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Value mirrors -/

/-- **The limb count of a value** (trusted, docs/TRUST.md): `BigNat.n` of
a normalized `BigNat` (`Big/Basic.lean:93`), the number of 64-bit
digits, `digitCount`. -/
def decLimbs (x : Nat) : Nat := digitCount x

/-- **The byte bound** (trusted, docs/TRUST.md): `maxBytes` on the 64-bit
target (`Big/Basic.lean:50-51`), `Layout.bigMaxBytes`. -/
def decMaxBytes : Nat := Layout.bigMaxBytes

/-- **The split threshold** (trusted, docs/TRUST.md): `decimalSplitDigits`
(`Big/Div.lean:347-348`). -/
def decSplitDigits : Nat := 160

/-- **The power table** (trusted, docs/TRUST.md): `decimalPows n fuel acc`
(`Big/Div.lean:350-356`) on values, `acc` nonempty, squaring the last
power while its square has at most `n` limbs by the runtime's test. -/
def decPows (n : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    let p := acc.getLastD 0
    if 2 * decLimbs p ≤ n ∧ (2 * decLimbs p + 1) * 8 ≤ decMaxBytes then
      decPows n fuel (acc ++ [p * p])
    else acc

/-- **The split guard at level `i + 1`** (trusted, docs/TRUST.md):
`chunksRec`'s `i < pows.size ∧ decimalBasecaseDigits ≤ a.n ∧
(a.n + 3) * 8 ≤ maxBytes` (`Big/Div.lean:373`). -/
def decGuard (pows : List Nat) (i x : Nat) : Prop :=
  i < pows.length ∧ 64 ≤ decLimbs x ∧ (decLimbs x + 3) * 8 ≤ decMaxBytes

instance (pows : List Nat) (i x : Nat) : Decidable (decGuard pows i x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The chunks `chunksLoop` pushes** (trusted, docs/TRUST.md;
`Big/Basic.lean:681-690`): none for 0; else one, a second iff the
quotient by `10^18` is nonzero or the remainder at least `10^9`, then the
quotient's. -/
def decChunks (x : Nat) : Nat :=
  if h : x = 0 then 0 else
    1 + (if x / 10 ^ 18 ≠ 0 ∨ 10 ^ 9 ≤ x % 10 ^ 18 then 1 else 0) + decChunks (x / 10 ^ 18)
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-! ## The skeleton -/

/-- Where the call retains `a` (trusted, docs/TRUST.md): the export
wrapper's retain (`BigRuntime.c:8063-8073`), or the remainder projection
of a zero quotient's pair (`Div.c:3404-3439`). -/
inductive DecRetSite where
  | export
  | remProj
  deriving DecidableEq, Repr

/-- Where the call drops `a` (trusted, docs/TRUST.md): a nonzero
quotient's consumed dividend (`Div.c:1899-1902`; Newton's,
`Div.c:2719` and `Div.c:2729`), a tracked leaf's drop after its first
`divModSmall` (`Basic.c:4119-4122`), or a zero quotient's pair destructor's
slot 1 (`object.cpp:340-351`, `object.cpp:433-439`). -/
inductive DecDropSite where
  | dividend
  | leaf
  | pairSlot1
  deriving DecidableEq, Repr

/-- The pairs that carry `a` (trusted, docs/TRUST.md): a zero quotient's
`(zero, a)` (`Div.c:1964-1971` at `a < b`, `Div.c:1973-1982` at a
short divisor or dividend) and a tracked leaf's loop state
`(a, acc)` (`Basic.c:4204-4207`). -/
inductive DecPairSite where
  | basecaseLt
  | chunksLoop
  deriving DecidableEq, Repr

/-- **The skeleton's events** (trusted, docs/TRUST.md): the module
docstring. -/
inductive DecEv where
  | retainA (site : DecRetSite)
  | dropA (site : DecDropSite)
  | allocAcc
  | allocZero
  | adoptPair (site : DecPairSite)
  | retainZero
  | dropZeroSlot
  | dropZeroProj
  | retirePair (site : DecPairSite)
  | freePair (site : DecPairSite)
  | fill (n : Nat)
  deriving DecidableEq, Repr

/-- **`chunksRec`'s skeleton** (trusted, docs/TRUST.md;
`Big/Div.lean:358-377`, `Big/Basic.lean:681-690`), from the value `x` at
level `i`, the padding length `len` and the accumulator size `acc`,
`tracked` when `x`'s object is the call's reference to `a`: its events
and the accumulator size after.
- A leaf (level 0, or the guard failing): `chunksPadded`, its fill of
  `(acc + len) - (acc + decChunks x)` zeros (emitted at 0 too:
  `lean_mk_array` runs), preceded, when tracked, by the loop state's pair
  `(a, acc)` adopted, retired, freed and `a` dropped after the first
  `divModSmall`.
- A zero quotient: tracked, the pair `(zero, a)` (its zero allocated
  first), the zero retained, `a` retained as the remainder, the pair
  retired, its slot 0 then slot 1 dropped, its block freed, the projected
  zero dropped; then the remainder at level `i`, still tracked.
- A nonzero quotient: tracked, the dividend dropped by `divMod`; then the
  remainder at level `i` padded to `2^i`, and the quotient at level `i`
  padded to `len - 2^i` from the remainder's accumulator. -/
def decRecSkel (pows : List Nat) : Nat → Nat → Nat → Nat → Bool → List DecEv × Nat
  | 0, x, len, acc, tracked => decLeaf x len acc tracked
  | i + 1, x, len, acc, tracked =>
    if decGuard pows i x then
      let d := pows.getD i 0
      if x / d = 0 then
        let rest := decRecSkel pows i (x % d) len acc tracked
        if tracked then
          ([.allocZero, .adoptPair .basecaseLt, .retainZero, .retainA .remProj,
            .retirePair .basecaseLt, .dropZeroSlot, .dropA .pairSlot1, .freePair .basecaseLt,
            .dropZeroProj] ++ rest.1, rest.2)
        else rest
      else
        let lo := decRecSkel pows i (x % d) (2 ^ i) acc false
        let hi := decRecSkel pows i (x / d) (len - 2 ^ i) lo.2 false
        ((if tracked then [.dropA .dividend] else []) ++ lo.1 ++ hi.1, hi.2)
    else decLeaf x len acc tracked
where
  /-- A leaf's events and accumulator size after (`chunksPadded`). -/
  decLeaf (x len acc : Nat) (tracked : Bool) : List DecEv × Nat :=
    let after := acc + decChunks x
    let n := (acc + len) - after
    ((if tracked then [.adoptPair .chunksLoop, .retirePair .chunksLoop, .freePair .chunksLoop,
        .dropA .leaf] else []) ++ [.fill n], after + n)

/-- **The split path's skeleton** (trusted, docs/TRUST.md;
`Big/Div.lean:379-383`): the export's retain, the root accumulator
(`lean_mk_empty_array_with_capacity(0)`, `Div.c:3474-3478`), then
`chunksRec` from the top level of the power table seeded with `10^9`,
fuel 64. -/
def decSkel (x : Nat) : List DecEv :=
  let pows := decPows (decLimbs x) 64 [10 ^ 9]
  .retainA .export :: .allocAcc :: (decRecSkel pows pows.length x 0 0 true).1

/-! ## Actions and the cursor -/

/-- **One model edge of the skeleton** (trusted, docs/TRUST.md): the
module docstring; matched by `DecAction`. -/
inductive DecAct where
  | incImm
  | incSkip
  | incStale
  | incCheck
  | incLand
  | decWhole (site : DecDropSite)
  | relCheck (site : DecDropSite)
  | relLand
  | accAlloc
  | zeroAlloc
  | adoptPair (site : DecPairSite)
  | retirePair
  | freePair
  | zeroInc
  | zeroDecSlot
  | zeroDecProj
  | fillAlloc (n : Nat)
  | fillStart
  | fillStore
  | fillFinish
  deriving DecidableEq, Repr

/-- **An event's expansions** (trusted, docs/TRUST.md): a retain of `a`
is a whole increment at a positive count, a whole increment at an
untracked count (persistent or frozen), a stale skip, or a split check and
landing; a drop of `a` a whole decrement or a split release; a fill its
adoption, start, exactly `n` stores and finish; every other event one
action. -/
inductive DecEvExp : DecEv → List DecAct → Prop
  | retImm (site : DecRetSite) : DecEvExp (.retainA site) [.incImm]
  | retSkip (site : DecRetSite) : DecEvExp (.retainA site) [.incSkip]
  | retStale (site : DecRetSite) : DecEvExp (.retainA site) [.incStale]
  | retSplit (site : DecRetSite) : DecEvExp (.retainA site) [.incCheck, .incLand]
  | dropWhole (site : DecDropSite) : DecEvExp (.dropA site) [.decWhole site]
  | dropSplit (site : DecDropSite) : DecEvExp (.dropA site) [.relCheck site, .relLand]
  | allocAcc : DecEvExp .allocAcc [.accAlloc]
  | allocZero : DecEvExp .allocZero [.zeroAlloc]
  | adoptPair (site : DecPairSite) : DecEvExp (.adoptPair site) [.adoptPair site]
  | retainZero : DecEvExp .retainZero [.zeroInc]
  | dropZeroSlot : DecEvExp .dropZeroSlot [.zeroDecSlot]
  | dropZeroProj : DecEvExp .dropZeroProj [.zeroDecProj]
  | retirePair (site : DecPairSite) : DecEvExp (.retirePair site) [.retirePair]
  | freePair (site : DecPairSite) : DecEvExp (.freePair site) [.freePair]
  | fill (n : Nat) :
      DecEvExp (.fill n) (.fillAlloc n :: .fillStart :: List.replicate n .fillStore ++ [.fillFinish])

/-- **A list of events expands to a list of actions** (trusted,
docs/TRUST.md): event by event, `DecEvExp`, in order. -/
inductive DecEvsExp : List DecEv → List DecAct → Prop
  | nil : DecEvsExp [] []
  | cons {e : DecEv} {es : List DecEv} {acts rest : List DecAct} :
      DecEvExp e acts → DecEvsExp es rest → DecEvsExp (e :: es) (acts ++ rest)

/-- **`word` expands the skeleton of `x`** (trusted, docs/TRUST.md). -/
def DecExpands (x : Nat) (word : List DecAct) : Prop := DecEvsExp (decSkel x) word

/-- A pair of the call's that carries `a`, live at `q` with its other
field `mate` (the zero at `.basecaseLt`, the root accumulator at
`.chunksLoop`), or retired to its raw block `(q, extent)` (trusted,
docs/TRUST.md). -/
inductive DecPair where
  | live (site : DecPairSite) (q mate : Nat)
  | retired (site : DecPairSite) (q extent : Nat)
  deriving DecidableEq, Repr

/-- **A pair's fields by its site** (trusted, docs/TRUST.md): `(zero, a)`
at `.basecaseLt` (`Div.c:1967-1970`, `Div.c:1979-1982`), `(a, acc)` at `.chunksLoop`
(`Basic.c:4204-4207`). -/
def DecPairSite.fields (a mate : Nat) : DecPairSite → List Nat
  | .basecaseLt => [mate, a]
  | .chunksLoop => [a, mate]

/-- A leaf's fill destination, adopted at size `n`, or started with
`done` stores made (trusted, docs/TRUST.md). -/
inductive DecFill where
  | allocated (dst n : Nat)
  | started (dst n done : Nat)
  deriving DecidableEq, Repr

/-- **The cursor** (trusted, docs/TRUST.md): the remaining actions, and the
identities they bind: the root accumulator (from its adoption until a
tracked leaf's pair takes it or the tracked dividend is consumed), the
pair carrying `a`, the zero of a zero quotient (from its adoption until
its projection's drop frees it), the fill destination. -/
structure DecCursor where
  rest : List DecAct
  acc : Option Nat
  pair : Option DecPair
  zero : Option Nat
  fill : Option DecFill

/-- The cursor of a run: `word` to do, nothing bound. -/
def DecCursor.start (word : List DecAct) : DecCursor := ⟨word, none, none, none, none⟩

/-- The live objects the cursor binds (trusted, docs/TRUST.md): the root
accumulator, a live pair (with the accumulator it holds at `.chunksLoop`;
at `.basecaseLt` its mate is the bound zero), the zero, the fill
destination. -/
def DecCursor.liveAddrs (cur : DecCursor) : List Nat :=
  cur.acc.toList ++
    (match cur.pair with
      | some (.live .basecaseLt q _) => [q]
      | some (.live .chunksLoop q m) => [q, m]
      | _ => []) ++ cur.zero.toList ++
    (match cur.fill with | some (.allocated d _) => [d] | some (.started d _ _) => [d] | none => [])

/-- Every address the cursor binds (trusted, docs/TRUST.md): the live
objects and a retired pair's block. -/
def DecCursor.addrs (cur : DecCursor) : List Nat :=
  cur.liveAddrs ++ (match cur.pair with | some (.retired _ q _) => [q] | _ => [])

/-- **The cursor's roles apart** (trusted, docs/TRUST.md): `a` and every
address the cursor binds pairwise distinct object (non-scalar) addresses,
and a live `.basecaseLt` pair's mate the bound zero. -/
def DecRoles (a : Nat) (cur : DecCursor) : Prop :=
  (a :: cur.addrs).Nodup ∧ (∀ b ∈ a :: cur.addrs, ¬ IsScalar b) ∧
    ∀ q m, cur.pair = some (.live .basecaseLt q m) → cur.zero = some m

/-- An object left alone by an edge (trusted, docs/TRUST.md): neither
consumed nor produced, its heap entry, its block's bytes, the call's and
the threads' holdings of it, and the ledger's entries on it unchanged. -/
def DecKeeps (c p : Nat → Nat) (s s' : RunState) (q : Nat) : Prop :=
  c q = 0 ∧ p q = 0 ∧ s'.g.V.heap q = s.g.V.heap q ∧ s'.mine q = s.mine q ∧
    s'.g.held q = s.g.held q ∧
    (∀ o, s.g.V.heap q = some o → ∀ x, q ≤ x → x < q + o.extent → s'.g.rd x = s.g.rd x) ∧
    s'.g.L.filter (fun e => decide (e.target = q)) = s.g.L.filter (fun e => decide (e.target = q))

/-- `a` and the cursor's live objects other than `ex` kept (trusted,
docs/TRUST.md): what an edge does not name, it leaves alone. -/
def DecKeepsBut (a : Nat) (cur : DecCursor) (ex : List Nat) (c p : Nat → Nat) (s s' : RunState) :
    Prop :=
  ∀ b ∈ a :: cur.liveAddrs, b ∉ ex → DecKeeps c p s s' b

/-- A retired pair's raw block kept (trusted, docs/TRUST.md): still the
call's raw token, still pending, its bytes unchanged. -/
def DecRetiredKept (cur : DecCursor) (s s' : RunState) : Prop :=
  ∀ site q e, cur.pair = some (.retired site q e) →
    s'.g.raw.count (q, e) = s.g.raw.count (q, e) ∧
    s'.g.V.pending.count (q, e) = s.g.V.pending.count (q, e) ∧
    (s'.mineTok (q, e) ↔ s.mineTok (q, e)) ∧ ∀ x, q ≤ x → x < q + e → s'.g.rd x = s.g.rd x

/-! ## One action -/

/-- **The writer record of a scalar zero fill** (trusted, docs/TRUST.md):
`lean_mk_array(n, box(0))`'s stores into `dst` (`object.cpp:2402-2421`). -/
def decFillW (dst n done : Nat) : EdgeWriter := ⟨dst, .fill (box 0), n, done, []⟩

/-- **A fresh object adopted at `q`** (trusted, docs/TRUST.md): an
allocator adoption, `q` absent before and `o` after. -/
def DecAdopts (A : AddrProfile) (c p : Nat → Nat) (s s' : RunState) (q : Nat) (o : Obj) : Prop :=
  AllocStep A c p s.g s'.g ∧ s.g.V.heap q = none ∧ s'.g.V.heap q = some o

/-- **The operational content of one action** (trusted, docs/TRUST.md),
on the tracked `a` at the live index `W`, between the release phases `φ`,
`φ'`, the cursor's bindings before (`cur`) and after (`cur'`); the
consumed `rest` is `DecAction`'s.
- `incImm`: `lean_inc_ref` of `a` (`lean.h:722-744`, `lean_inc_ref_n` through `lean_inc_ref`) at a positive count, a whole
  increment; `incSkip`: the same primitive at a count it leaves (0, a
  persistent object; or at or below `LEAN_RC_STICKY`, where the increment
  is skipped, a skipped increment logged where the count still has a raw
  value); `incStale`: the
  test failing at a stale frozen count (`StaleSkip`); `incCheck`: the
  passed test, its record `.staleCheck tid a` opened; `incLand`: its add
  (`CheckedLand`).
- `decWhole`: `lean_dec_ref` of `a` (`lean.h:749-758`) as a whole decrement that does not
  free it (a count above 1, or a count `decRef` leaves: 0, or a sticky
  one, where the drop is skipped, a skipped drop logged where the count
  still has a raw value);
  `relCheck`: the split release's test (`OwnRel.check`), opening the
  temporary's release; `relLand`: its nonfinal landing
  (`OwnRel.commit`: `a` is borrowed, so never the freeing one). The
  dividend's drop releases the root accumulator's binding.
- `accAlloc`: the root accumulator adopted, a fresh empty unmarked array
  of capacity 0.
- `zeroAlloc`: a zero quotient's zero adopted, a fresh empty unmarked
  one-byte scalar array (`lean_byte_array_replicate(0, 0)`'s
  `lean_alloc_sarray(1, 0, 0)`, `object.cpp:2319-2325`); `adoptPair
  .basecaseLt`: the pair `(zero, a)` adopted, a fresh tag-0 constructor of
  two object fields and no scalars; `adoptPair .chunksLoop`: the pair
  `(a, acc)`, `acc` the root accumulator; `retirePair`: the pair
  retired, its block the call's raw token; `freePair`: its block freed,
  the view's pending list alone changing (no adoption, which also erases
  the block, publishing at it).
- `zeroInc`: the zero retained, 1 to 2; `zeroDecSlot`: the pair's slot
  0 dropped, 2 to 1; `zeroDecProj`: the projection dropped at 1, freeing
  it, the pair gone: `lean_dec` of it (Div.c:3436), `lean_dec_ref`'s
  freeing path through `lean_dec_ref_cold`, of a block allocated at the
  zero's extent (`AllocBacked`). The clause requires the step's effect to
  be that drop's (`DecRef`, whose `decRef 1` frees), not a primitive by
  name: a step of another primitive with the same effect is admitted, a
  free of a block of another size is not.
- `fillAlloc n`: the fill destination adopted, a fresh unmarked array of
  capacity `n`, its size word already `n` (`lean_alloc_array(n, n)`,
  lean.h:1047-1052); `fillStart`: its writer `decFillW dst n 0` started;
  `fillStore`: one scalar store advancing it; `fillFinish`: its finish at
  `n` stores.
Every action but the release's two keeps the phase `.idle`. An action
binding a new object binds it at an address the cursor and `a` do not
hold; an action on a bound object names it apart from `a`; and the
actions on the pair, the zero and the fill keep `a` and the bound
objects other than their own operands (`DecKeepsBut`, each arm's
exceptions its operands: the pair's fields at its retirement, the zero
at its counts' steps, the destination at its writer's), and a retired
pair's block until its free (`DecRetiredKept`, which `freePair`, the
step consuming that block, does not take). The retirement returns exactly the pair's fields by
its site; the zero's last drop frees the empty scalar array, no
ledger entry.
The arms are intended exact only at the states `DecTraceOn.embed` reaches
(module docstring): what the model's invariants there give (disjoint
storage, one token per pending block, writer records well formed and
alone at their destinations, holdings backing what is parked, one
release of the call's in flight) is not restated. -/
def DecActOp (A : AddrProfile) (tid a : Nat) (hf : Nat → Nat) (W : List Nat) (φ : PhaseR)
    (c p : Nat → Nat) (s s' : RunState) (φ' : PhaseR) (cur cur' : DecCursor) : DecAct → Prop
  | .incImm =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single a q) ∧ EnvPrimX A c p s.g s'.g ∧
      (∃ o, s.g.V.heap a = some o ∧ 0 < o.1.rc) ∧ IncRefN a 1 s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .incSkip =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single a q) ∧ EnvPrimX A c p s.g s'.g ∧
      (∃ o, s.g.V.heap a = some o ∧ (o.1.rc = 0 ∨ o.1.rc ≤ Layout.rcSticky)) ∧
      IncRefN a 1 s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .incStale =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single a q) ∧ StaleSkip A a 1 s.g s'.g
  | .incCheck =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧ PendStepX A c p s.g s'.g ∧ s'.g.pend = .staleCheck tid a :: s.g.pend
  | .incLand =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧ (∀ q, c q = 0) ∧ (∀ q, p q = single a q) ∧ CheckedLand A tid a 1 s.g s'.g
  | .decWhole site =>
    φ = .idle ∧ φ' = .idle ∧ (if site = .dividend then cur'.acc = none else cur'.acc = cur.acc) ∧
      cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧ cur'.fill = cur.fill ∧
      (∀ q, c q = single a q) ∧ (∀ q, p q = 0) ∧ EnvPrimX A c p s.g s'.g ∧
      ∃ o rc', s.g.V.heap a = some o ∧ decRef o.1.rc = some rc' ∧ (1 < o.1.rc ∨ rc' = o.1.rc) ∧
        s'.g.V.heap = s.g.V.heap.setRc a rc'
  | .relCheck site =>
    (∃ rcT, φ = .idle ∧ φ' = .rel a rcT true ∧ OwnRel A tid hf W (.check a rcT) c p s s') ∧
      (if site = .dividend then cur'.acc = none else cur'.acc = cur.acc) ∧
      cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧ cur'.fill = cur.fill
  | .relLand =>
    (∃ rcT, φ = .rel a rcT true ∧ φ' = .idle ∧ OwnRel A tid hf W (.commit a) c p s s') ∧
      cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧ cur'.fill = cur.fill
  | .accAlloc =>
    φ = .idle ∧ φ' = .idle ∧ cur.acc = none ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧
      DecKeepsBut a cur [] c p s s' ∧ DecRetiredKept cur s s' ∧
      ∃ r h, cur'.acc = some r ∧ r ∉ a :: cur.addrs ∧ DecAdopts A c p s s' r (h, .array 0 []) ∧
        h.other = 0 ∧ h.tag = Layout.tagArray
  | .zeroAlloc =>
    φ = .idle ∧ φ' = .idle ∧ cur.zero = none ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧
      cur'.fill = cur.fill ∧
      DecKeepsBut a cur [] c p s s' ∧ DecRetiredKept cur s s' ∧
      ∃ z h, cur'.zero = some z ∧ z ∉ a :: cur.addrs ∧ DecAdopts A c p s s' z (h, .sarray 0 []) ∧
        h.other = 1 ∧ h.tag = Layout.tagScalarArray
  | .adoptPair .basecaseLt =>
    φ = .idle ∧ φ' = .idle ∧ cur.pair = none ∧ cur'.acc = cur.acc ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧
      ∃ q z h, cur.zero = some z ∧ z ≠ a ∧ cur'.pair = some (.live .basecaseLt q z) ∧
        q ∉ a :: cur.addrs ∧ DecKeepsBut a cur [a, z] c p s s' ∧
        DecAdopts A c p s s' q (h, .ctor [z, a] []) ∧ h.tag = 0
  | .adoptPair .chunksLoop =>
    φ = .idle ∧ φ' = .idle ∧ cur.pair = none ∧ cur'.acc = none ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧
      ∃ q r h, cur.acc = some r ∧ r ≠ a ∧ cur'.pair = some (.live .chunksLoop q r) ∧
        q ∉ a :: cur.addrs ∧ DecKeepsBut a cur [a, r] c p s s' ∧
        DecAdopts A c p s s' q (h, .ctor [a, r] []) ∧ h.tag = 0
  | .retirePair =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.zero = cur.zero ∧ cur'.fill = cur.fill ∧
      AllocStep A c p s.g s'.g ∧
      ∃ site q m o, cur.pair = some (.live site q m) ∧ cur'.pair = some (.retired site q o.extent) ∧
        q ≠ a ∧ s.g.V.heap q = some o ∧ o.1.tag = 0 ∧ o.2 = .ctor (site.fields a m) [] ∧
        s'.g.V.heap q = none ∧ s'.mineTok (q, o.extent) ∧ DecKeepsBut a cur (q :: site.fields a m) c p s s'
  | .freePair =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.zero = cur.zero ∧ cur'.fill = cur.fill ∧
      cur'.pair = none ∧ AllocStep A c p s.g s'.g ∧
      (∀ q, c q = 0) ∧ (∀ q, p q = 0) ∧ s'.g.resv = s.g.resv ∧ DecKeepsBut a cur [] c p s s' ∧
      ∃ site q e, cur.pair = some (.retired site q e) ∧
        s'.g.raw = s.g.raw.erase (q, e) ∧ s'.g.V = { s.g.V with pending := s.g.V.pending.erase (q, e) }
  | .zeroInc =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧
      DecRetiredKept cur s s' ∧
      ∃ z o, cur.zero = some z ∧ z ≠ a ∧ DecKeepsBut a cur [z] c p s s' ∧
        (∀ q, c q = 0) ∧ (∀ q, p q = single z q) ∧
        EnvPrimX A c p s.g s'.g ∧ s.g.V.heap z = some o ∧ o.1.rc = 1 ∧
        IncRefN z 1 s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .zeroDecSlot =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = cur.fill ∧
      DecRetiredKept cur s s' ∧
      ∃ z o, cur.zero = some z ∧ z ≠ a ∧ DecKeepsBut a cur [z] c p s s' ∧
        (∀ q, c q = single z q) ∧ (∀ q, p q = 0) ∧
        EnvPrimX A c p s.g s'.g ∧ s.g.V.heap z = some o ∧ o.1.rc = 2 ∧
        DecRefLive z s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .zeroDecProj =>
    φ = .idle ∧ φ' = .idle ∧ cur.pair = none ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = none ∧
      cur'.fill = cur.fill ∧
      DecRetiredKept cur s s' ∧
      ∃ z o, cur.zero = some z ∧ z ≠ a ∧ DecKeepsBut a cur [z] c p s s' ∧
        (∀ q, c q = single z q) ∧ (∀ q, p q = 0) ∧
        EnvPrimX A c p s.g s'.g ∧ s.g.V.heap z = some o ∧ o.1.rc = 1 ∧ o.2 = .sarray 0 [] ∧
        o.1.other = 1 ∧ o.1.tag = Layout.tagScalarArray ∧ s'.g.V.heap z = none ∧ s'.g.L = s.g.L ∧
        AllocBacked s.g.V z o ∧ DecRef z s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))
  | .fillAlloc n =>
    φ = .idle ∧ φ' = .idle ∧ cur.fill = none ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧
      cur'.zero = cur.zero ∧
      DecKeepsBut a cur [] c p s s' ∧ DecRetiredKept cur s s' ∧
      ∃ dst h, cur'.fill = some (.allocated dst n) ∧ dst ∉ a :: cur.addrs ∧ DecAdopts A c p s s' dst (h, .array n []) ∧
        h.other = 0 ∧ h.tag = Layout.tagArray ∧ WordAt s'.g.rd (dst + Layout.offSize) n
  | .fillStart =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      DecRetiredKept cur s s' ∧
      ∃ dst n, cur.fill = some (.allocated dst n) ∧ cur'.fill = some (.started dst n 0) ∧
        dst ≠ a ∧ DecKeepsBut a cur [dst] c p s s' ∧ PendStepX A c p s.g s'.g ∧ s'.g.pend = .writer (decFillW dst n 0) :: s.g.pend
  | .fillStore =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      ∃ dst n done, cur.fill = some (.started dst n done) ∧
        cur'.fill = some (.started dst n (done + 1)) ∧ done < n ∧ dst ∈ W ∧ dst ≠ a ∧
        DecKeepsBut a cur [dst] c p s s' ∧ DecRetiredKept cur s s' ∧
        .writer (decFillW dst n done) ∈ s.g.pend ∧ PendStepX A c p s.g s'.g ∧
        s'.g.pend = s.g.pend.map fun op =>
          if op = .writer (decFillW dst n done) then .writer (decFillW dst n (done + 1)) else op
  | .fillFinish =>
    φ = .idle ∧ φ' = .idle ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧ cur'.zero = cur.zero ∧
      cur'.fill = none ∧
      DecRetiredKept cur s s' ∧
      ∃ dst n, cur.fill = some (.started dst n n) ∧ dst ∈ W ∧ dst ≠ a ∧
        DecKeepsBut a cur [dst] c p s s' ∧ .writer (decFillW dst n n) ∈ s.g.pend ∧
        PendStepX A c p s.g s'.g ∧ s'.g.pend = s.g.pend.erase (.writer (decFillW dst n n))

/-- **One action, exactly** (trusted, docs/TRUST.md): the cursor's next
action, consumed, with its operational content (`DecActOp`). -/
def DecAction (A : AddrProfile) (tid a : Nat) (hf : Nat → Nat) (W : List Nat) (φ : PhaseR)
    (c p : Nat → Nat) (s s' : RunState) (φ' : PhaseR) (cur cur' : DecCursor) : Prop :=
  ∃ act, cur.rest = act :: cur'.rest ∧ DecActOp A tid a hf W φ c p s s' φ' cur cur' act

/-! ## Private edges -/

/-- **The forms of a private edge** (trusted, docs/TRUST.md): an
allocator step other than a reservation, no marking started or advanced
(as `OwnStepS.alloc`'s `marks`: an initialization of zero bytes is
otherwise also a marking's start), an adopted object encoded where it
stands (the decimal path's private allocations are encoded at once; only
the fill destination, `fillAlloc`, is adopted with its size word ahead
of its elements: `lean_mk_array`, Div.c:3302, is the path's one array
adopted size first; the empty arrays with capacity, the power table's
(Div.c:3471), the root accumulator's (Div.c:3477, `accAlloc`) and
Div.c:3488's, are encoded at adoption; Div.c:3750 is outside the
decimal path (`ofDigitsDC`, parsing); the list-to-array conversion of
Repr.c:1827 is a closed-term initializer, run at the module's
initialization and outside the call); an in-place update of a scalar
array's bytes, a string's, a push onto an array, or the pop of a scalar
element; or a whole primitive among a unit increment, a live or whole
decrement, an exclusive full array's growth (`lean_array_push` at an
exclusive array whose size is its capacity: `lean_copy_expand_array(a,
true)`, object.cpp:2458-2466; an exclusive array with room is pushed in
place, an update), a string's copy. -/
def DecPrivForm (A : AddrProfile) (Q₀ : Nat → Prop) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  (AllocStep A c p s.g s'.g ∧ s'.g.resv = s.g.resv ∧ s'.g.marks = s.g.marks ∧
    ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o → ObjAt A s'.g.rd x o) ∨
  (∃ y o o', UpdateStep A Q₀ c p s.g s'.g y o o' ∧ o'.1 = o.1 ∧
    ((∃ cap d d', o.2 = .sarray cap d ∧ o'.2 = .sarray cap d') ∨
     (∃ cap len len' d d', o.2 = .string cap len d ∧ o'.2 = .string cap len' d') ∨
     (∃ cap es v, o.2 = .array cap es ∧ o'.2 = .array cap (es ++ [v])) ∨
     (∃ cap es v, o.2 = .array cap (es ++ [v]) ∧ IsScalar v ∧ o'.2 = .array cap es))) ∨
  (EnvPrimX A c p s.g s'.g ∧
    ((∃ x, (∀ q, c q = 0) ∧ (∀ q, p q = single x q) ∧ IncRefN x 1 s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))) ∨
     (∃ x, (∀ q, c q = single x q) ∧ (∀ q, p q = 0) ∧ DecRefLive x s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))) ∨
     (∃ x, (∀ q, c q = single x q) ∧ (∀ q, p q = 0) ∧ DecRef x s.g.V s.g.rd (.ok (s'.g.V, s'.g.rd))) ∨
     (∃ (E : RuntimeEnv A) (x r cap : Nat) (h : ObjHdr) (es : List Nat),
        s.g.V.heap x = some (h, .array cap es) ∧ h.rc = 1 ∧ es.length = cap ∧
        CopyExpandArray E x true s.g.V s.g.rd (.ok (r, s'.g.V, s'.g.rd))) ∨
     (∃ (E : RuntimeEnv A) (x cap r : Nat), CopyString E x cap s.g.V s.g.rd (.ok (r, s'.g.V, s'.g.rd)))))

/-- **A private own edge** (trusted, docs/TRUST.md): at an allowed cut
(idle phases; no split retain or release open: the next action is not a
landing; no fill destination bound: `lean_mk_array`, Div.c:3302,
allocates and fills in one loop, so the call does nothing else between
`fillAlloc` and `fillFinish`), one of the closed forms (`DecPrivForm`), no
writer edge, no pending operation changed, and an effect frame:
- `a` and every live object the cursor binds kept (`DecKeepsBut`, each
  with its ledger entries), and every field naming one of them, by source
  and physical index, unchanged. So no private drop reaches one: a direct
  one consumes a reference to it (`c b = 0` forbids it), and a deletion's
  decrement of it comes from a freed object whose field naming it would
  vanish. (Its count or ledger
  alone would not show it: at a count of 0 or at or below
  `Layout.rcStuckSt` a decrement writes nothing and logs nothing.);
- a retired pair's raw block kept (`DecRetiredKept`). -/
def DecPriv (A : AddrProfile) (Q₀ : Nat → Prop) (tid a : Nat) (W : List Nat) (cur : DecCursor)
    (c p : Nat → Nat) (s s' : RunState) : Prop :=
  (∀ rest, cur.rest ≠ .incLand :: rest ∧ cur.rest ≠ .relLand :: rest) ∧
  cur.fill = none ∧
  DecPrivForm A Q₀ c p s s' ∧ ¬ WriterEdge tid W s s' ∧ s'.g.pend = s.g.pend ∧
  DecKeepsBut a cur [] c p s s' ∧ DecRetiredKept cur s s' ∧
  ∀ b ∈ a :: cur.liveAddrs, ∀ (y i : Nat), ((s'.g.V.heap y).bind fun o => o.2.fields[i]?) = some b ↔
    ((s.g.V.heap y).bind fun o => o.2.fields[i]?) = some b

/-! ## The trace -/

/-- **One own edge's cursor move** (trusted, docs/TRUST.md): at a cursor
whose roles are apart (`DecRoles`), the next action (`DecAction`), or a
private edge (`DecPriv`) at idle phases, the cursor unchanged. -/
def DecStep (A : AddrProfile) (Q₀ : Nat → Prop) (tid a : Nat) (hf : Nat → Nat) (W : List Nat)
    (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState) (φ' : PhaseR) (cur cur' : DecCursor) : Prop :=
  DecRoles a cur ∧ (DecAction A tid a hf W φ c p s s' φ' cur cur' ∨
    (φ = .idle ∧ φ' = .idle ∧ cur' = cur ∧ DecPriv A Q₀ tid a W cur c p s s'))

/-- **The split path's own edge** (trusted, docs/TRUST.md): `OwnE_R`'s
operational edge, with its cursor move. -/
def DecOwnE (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid a : Nat) (hf : Nat → Nat)
    (W : List Nat) (x : PhaseR × DecCursor) (c p : Nat → Nat) (s s' : RunState)
    (x' : PhaseR × DecCursor) : Prop :=
  OwnE_R A Ψ Q₀ Q tid hf W x.1 c p s s' x'.1 ∧ DecStep A Q₀ tid a hf W x.1 c p s s' x'.1 x.2 x'.2

/-- **The split path's other threads' edge** (trusted, docs/TRUST.md):
`EnvE_R`'s, the cursor kept. -/
def DecEnvE (tid : Nat) (W : List Nat) (x : PhaseR × DecCursor) (c p : Nat → Nat)
    (s s' : RunState) (x' : PhaseR × DecCursor) : Prop :=
  EnvE_R tid W x.1 c p s s' x'.1 ∧ x'.2 = x.2

/-- **The split path's entry** (trusted, docs/TRUST.md): no release or
checked increment of the call's in flight, the argument a big `Nat` of
at least `decSplitDigits` limbs. -/
def DecEntry (tid a x : Nat) (s₀ : RunState) : Prop :=
  ClosedEntry tid s₀.g ∧ (∀ b, .staleCheck tid b ∉ s₀.g.pend) ∧ IsNat s₀.g.V.heap a x ∧
    ¬ IsScalar a ∧ decSplitDigits ≤ decLimbs x

/-- **The split path's result** (trusted, docs/TRUST.md): an own edge of
the trace creates `r` (absent before it), `r` stays present to the end,
and at the end it is the string `Nat.repr x`, one reference the call's. -/
def DecReturn (s₀ : RunState) (tr : List RunStep) (r x : Nat) : Prop :=
  (∃ k st, tr[k]? = some st ∧ st.own = true ∧ (RunStep.last s₀ (tr.take k)).g.V.heap r = none ∧
    ∀ j, k < j → j ≤ tr.length → ((RunStep.last s₀ (tr.take j)).g.V.heap r).isSome) ∧
  IsString (RunStep.last s₀ tr).g.V.heap r (Nat.repr x) ∧ (RunStep.last s₀ tr).mine r = 1

/-- **The decimal split path's trace** (trusted, docs/TRUST.md): from
the entry, the matched word `word` expanding `decSkel x`, one
`GRunS.SeqOn` spine at `PhaseR × DecCursor` (own edges `DecOwnE`, other
threads' `DecEnvE`, the other threads' protected set `Q` and none
exempt), from `.idle` with the whole word and no writer of the call's to
`.idle` with the word done and nothing bound; and the result
(`DecReturn`). `Q₀` reads as the module docstring says. -/
def DecTraceOn (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a x r : Nat) (s₀ : RunState) (tr : List RunStep) (word : List DecAct) :
    Prop :=
  DecEntry tid a x s₀ ∧ DecExpands x word ∧
  GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ Q₀ Q tid a hf) (DecEnvE tid) Q (fun _ => False)
    tid hf [] (.idle, DecCursor.start word) s₀ tr (.idle, DecCursor.start []) ∧
  DecReturn s₀ tr r x

end LeanObjectModel
