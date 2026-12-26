/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Tests for the decimal split path's trace grammar (OP3-5-WRITERS-DEC)

`LeanObjectModel/DecGrammar.lean`:
- **The skeleton on concrete values**, by kernel evaluation:
  - `2^15296` (240 limbs): a tracked zero quotient at the top level, then
    the remainder (the dividend itself) consumed by the next split, its
    chunks `⌈4605 / 9⌉ = 512`, no padding;
  - `3 * 10^4000` (208 limbs): the dividend consumed at the top, chunks
    `⌈4001 / 9⌉ = 445`, 384 padding zeros;
  - the chunk counts of `chunksLoop` at a few values, and the power table.
- **The tracked root leaf** (the byte guard failing at the top, which no
  value can be evaluated at): its pair `(a, acc)`, retirement, free and
  drop, then its fill.
- **Expansions**: every skeleton has one (`expandWhole`), and every
  expansion has exactly one action of each kind per event
  (`DecEvsExp.count_*`), so a word with an extra checked retain, an
  omitted slot-0 drop of the zero, a fill with one store too few or too
  many, or a landing without its check is no expansion.
- **Actions and private edges, negatively**: a zero pair with its slots
  swapped, a fill adopted at an address already live, a zero whose last
  drop could reach `a`, a private
  edge spending a reference to `a` or changing its count or a field
  naming it, aliased or scalar roles, an accumulator pair whose mate is
  `a`, a zero's last drop with its pair still bound, a retirement
  whose block is not the call's token,
  a result present before the run: none is admitted.
- **Private adoptions**: each kind the path adopts privately (an empty
  array with capacity, a constructor, a `lean_byte_array_replicate`
  scalar array, a string), encoded, is a private allocator form; an
  array adopted with its size word ahead of its elements, which the
  allocator step and `OwnStepS.alloc`'s `reads` admit, fails the
  adoption's encoding clause (`AdoptEncoded`).
- **The narrowings, as component checks**: the zero's rc-1 drop a
  `DecRef` from a block of its extent, a larger block not backing it, a
  concrete push growth, an array with room not full. The complete
  actions and rejected steps are in `DecFill.lean` and
  `DecNarrowFull.lean`.
-/

namespace LeanObjectModel.DecGrammarTests

open LeanObjectModel

set_option exponentiation.threshold 20000

/-! ## The skeleton on concrete values -/

/-- The events of a skeleton other than its fills. -/
def nonFill (es : List DecEv) : List DecEv :=
  es.filter fun e => match e with | .fill _ => false | _ => true

/-- The fills' sizes. -/
def fills (es : List DecEv) : List Nat :=
  es.filterMap fun e => match e with | .fill n => some n | _ => none

example : decLimbs (2 ^ 15296) = 240 := by decide +kernel
example : decSplitDigits ≤ decLimbs (2 ^ 15296) := by decide +kernel
example : (decPows (decLimbs (2 ^ 15296)) 64 [10 ^ 9]).length = 10 := by decide +kernel

example : decChunks 0 = 0 := by decide +kernel
example : decChunks 7 = 1 := by decide +kernel
example : decChunks (10 ^ 9) = 2 := by decide +kernel
example : decChunks (10 ^ 18) = 3 := by decide +kernel
example : decChunks (10 ^ 40) = 5 := by decide +kernel

/-- `2^15296`: a zero quotient at the top, tracked, then the dividend
consumed by the split below. -/
example : nonFill (decSkel (2 ^ 15296)) =
    [.retainA .export, .allocAcc, .allocZero, .adoptPair .basecaseLt, .retainZero,
     .retainA .remProj, .retirePair .basecaseLt, .dropZeroSlot, .dropA .pairSlot1,
     .freePair .basecaseLt, .dropZeroProj, .dropA .dividend] := by decide +kernel

example :
    let pows := decPows (decLimbs (2 ^ 15296)) 64 [10 ^ 9]
    (decRecSkel pows pows.length (2 ^ 15296) 0 0 true).2 = 512 := by decide +kernel

example : (fills (decSkel (2 ^ 15296))).sum = 0 := by decide +kernel

/-- `3 * 10^4000`: the dividend consumed at the top. -/
example : nonFill (decSkel (3 * 10 ^ 4000)) = [.retainA .export, .allocAcc, .dropA .dividend] := by
  decide +kernel

example :
    let pows := decPows (decLimbs (3 * 10 ^ 4000)) 64 [10 ^ 9]
    (decRecSkel pows pows.length (3 * 10 ^ 4000) 0 0 true).2 = 445 := by decide +kernel

example : (fills (decSkel (3 * 10 ^ 4000))).sum = 384 := by decide +kernel

/-! ## The tracked root leaf -/

/-- Where the guard fails at a level, a tracked call is the leaf: the
loop pair `(a, acc)` adopted, retired and freed, `a` dropped, then the
fill. -/
theorem trackedLeaf (pows : List Nat) (i x len acc : Nat) (h : ¬ decGuard pows i x) :
    decRecSkel pows (i + 1) x len acc true =
      ([.adoptPair .chunksLoop, .retirePair .chunksLoop, .freePair .chunksLoop, .dropA .leaf,
        .fill ((acc + len) - (acc + decChunks x))],
       acc + decChunks x + ((acc + len) - (acc + decChunks x))) := by
  simp [decRecSkel, h, decRecSkel.decLeaf]

/-- An untracked leaf is its fill alone. -/
theorem freshLeaf (pows : List Nat) (x len acc : Nat) :
    (decRecSkel pows 0 x len acc false).1 = [.fill ((acc + len) - (acc + decChunks x))] := by
  simp [decRecSkel, decRecSkel.decLeaf]

/-! ## Expansions -/

/-- Each event's whole-step expansion. -/
def expandWhole : DecEv → List DecAct
  | .retainA _ => [.incImm]
  | .dropA site => [.decWhole site]
  | .allocAcc => [.accAlloc]
  | .allocZero => [.zeroAlloc]
  | .adoptPair site => [.adoptPair site]
  | .retainZero => [.zeroInc]
  | .dropZeroSlot => [.zeroDecSlot]
  | .dropZeroProj => [.zeroDecProj]
  | .retirePair _ => [.retirePair]
  | .freePair _ => [.freePair]
  | .fill n => .fillAlloc n :: .fillStart :: List.replicate n .fillStore ++ [.fillFinish]

theorem expandWhole_exp (e : DecEv) : DecEvExp e (expandWhole e) := by
  cases e <;> constructor

theorem expandWhole_evs (es : List DecEv) : DecEvsExp es (es.flatMap expandWhole) := by
  induction es with
  | nil => exact .nil
  | cons e es ih => exact .cons (expandWhole_exp e) ih

/-- Every skeleton has an expansion. -/
theorem expands_whole (x : Nat) : DecExpands x ((decSkel x).flatMap expandWhole) :=
  expandWhole_evs _

/-- The number of events of a kind. -/
def evCount (P : DecEv → Bool) (es : List DecEv) : Nat := (es.filter P).length

/-- The number of actions of a kind. -/
def actCount (P : DecAct → Bool) (w : List DecAct) : Nat := (w.filter P).length

theorem actCount_append (P : DecAct → Bool) (u v : List DecAct) :
    actCount P (u ++ v) = actCount P u + actCount P v := by
  simp [actCount, List.filter_append]

/-- An expansion has one slot-0 drop of the zero per such event. -/
theorem DecEvsExp.count_zeroDecSlot {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w) :
    actCount (· == .zeroDecSlot) w = evCount (· == .dropZeroSlot) es := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    rw [actCount_append, ih]
    cases he <;> simp [actCount, evCount] <;> omega

/-- An expansion has one landing of a checked retain at most per retain of `a`,
and one checked test per landing. -/
theorem DecEvsExp.count_incLand {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w) :
    actCount (· == .incLand) w = actCount (· == .incCheck) w ∧
      actCount (· == .incLand) w ≤ evCount (fun e => match e with | .retainA _ => true | _ => false) es := by
  induction h with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons he _ ih =>
    rw [actCount_append, actCount_append]
    cases he <;> simp [actCount, evCount] at ih ⊢ <;> omega

/-- An expansion has, per fill of `n`, exactly `n` stores. -/
theorem DecEvsExp.count_fillStore {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w) :
    actCount (· == .fillStore) w = (fills es).sum := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    rw [actCount_append, ih]
    cases he <;> simp [actCount, fills]

/-- An expansion adopts every fill of its skeleton at its size. -/
theorem DecEvsExp.fillAlloc_mem {es : List DecEv} {w : List DecAct} (h : DecEvsExp es w)
    {n : Nat} (hn : DecEv.fill n ∈ es) : DecAct.fillAlloc n ∈ w := by
  induction h with
  | nil => cases hn
  | cons he _ ih =>
    rcases List.mem_cons.mp hn with e | hn
    · subst e; cases he; simp
    · exact List.mem_append_right _ (ih hn)

/-- **A real run reaches a fill of positive size**: `3 * 10^4000`'s
skeleton pads a remainder leaf, so every expansion, and so every
`DecTraceOn` trace at that value, adopts a fill destination of positive
length. There the destination's size word is already its length while
its modelled body is empty: the cut the layout exception of the
embedding's invariants is for. -/
theorem decSkel_padded : ∃ n, 0 < n ∧ DecEv.fill n ∈ decSkel (3 * 10 ^ 4000) := by
  have h : (fills (decSkel (3 * 10 ^ 4000))).any (0 < ·) = true := by decide +kernel
  obtain ⟨n, hn, hpos⟩ := List.any_eq_true.mp h
  obtain ⟨e, he, hen⟩ := List.mem_filterMap.mp hn
  cases e <;> simp at hen
  subst hen
  exact ⟨_, by simpa using hpos, he⟩

example (w : List DecAct) (h : DecExpands (3 * 10 ^ 4000) w) :
    ∃ n, 0 < n ∧ DecAct.fillAlloc n ∈ w :=
  let ⟨n, hn, hm⟩ := decSkel_padded
  ⟨n, hn, DecEvsExp.fillAlloc_mem h hm⟩

/-- An expansion of `2^15296`'s skeleton has one slot-0 drop of the zero,
so a word omitting it is none. -/
example (w : List DecAct) (h : DecExpands (2 ^ 15296) w) : actCount (· == .zeroDecSlot) w = 1 := by
  rw [DecEvsExp.count_zeroDecSlot h]; decide +kernel

/-- `3 * 10^4000`'s expansions have exactly its 384 padding stores: a fill
with a store too few or too many is none. -/
example (w : List DecAct) (h : DecExpands (3 * 10 ^ 4000) w) : actCount (· == .fillStore) w = 384 := by
  rw [DecEvsExp.count_fillStore h]; decide +kernel

/-- A single retain has no expansion with two landings (an extra checked
retain). -/
example : ¬ DecEvsExp [.retainA .export] [.incCheck, .incLand, .incCheck, .incLand] := by
  intro h
  have := (DecEvsExp.count_incLand h).2
  simp [actCount, evCount] at this

/-- Nor one with a landing and no check. -/
example : ¬ DecEvsExp [.retainA .export] [.incLand] := by
  intro h
  have := (DecEvsExp.count_incLand h).1
  simp [actCount] at this

/-! ## Actions and private edges, negatively -/

variable {A : AddrProfile} {tid a : Nat} {hf : Nat → Nat} {W : List Nat} {φ φ' : PhaseR}
  {c p : Nat → Nat} {s s' : RunState} {cur cur' : DecCursor}

/-- The zero pair's fields are `[zero, a]`: one adopted with its slots
swapped is no `adoptPair .basecaseLt`, at a zero other than `a`. -/
example (q z : Nat) (h : ObjHdr) (hz : cur.zero = some z) (hza : z ≠ a)
    (hq : s'.g.V.heap q = some (h, .ctor [a, z] [])) (hp : ∀ m, cur'.pair = some (.live .basecaseLt q m)) :
    ¬ DecActOp A tid a hf W φ c p s s' φ' cur cur' (.adoptPair .basecaseLt) := by
  rintro ⟨-, -, -, -, -, -, q', z', h', hz', -, hp', -, -, ⟨-, -, hq'⟩, -⟩
  rw [hp] at hp'; cases hp'
  rw [hz] at hz'; cases hz'
  rw [hq] at hq'
  simp at hq'
  exact hza hq'.2.1.symm

/-- A fill destination already live is no fill's adoption. -/
example (n : Nat) (o : Obj) (hlive : ∀ dst, s.g.V.heap dst = some o) :
    ¬ DecActOp A tid a hf W φ c p s s' φ' cur cur' (.fillAlloc n) := by
  rintro ⟨-, -, -, -, -, -, -, -, dst, h, -, -, ⟨-, hnone, -⟩, -⟩
  rw [hlive dst] at hnone; cases hnone

/-- The zero's last drop frees the empty scalar array alone: a zero
holding a field (a constructor whose drop could reach `a`) is none. -/
example (z : Nat) (o : Obj) (hz : cur.zero = some z) (ho : s.g.V.heap z = some o)
    (hb : o.2 = .ctor [a] []) :
    ¬ DecActOp A tid a hf W φ c p s s' φ' cur cur' .zeroDecProj := by
  rintro ⟨-, -, -, -, -, -, -, -, z', o', hz', -, -, -, -, -, ho', -, hb', -⟩
  rw [hz] at hz'; cases hz'
  rw [ho] at ho'; cases ho'
  rw [hb] at hb'; cases hb'

/-- A private edge spends no reference to `a`, and leaves its count, its
ledger entries and every field naming it. -/
example {Q₀ : Nat → Prop} (h : DecPriv A Q₀ tid a W cur c p s s') :
    c a = 0 ∧ s'.g.V.heap a = s.g.V.heap a ∧
      s'.g.L.filter (fun e => decide (e.target = a)) = s.g.L.filter (fun e => decide (e.target = a)) ∧
      ∀ (y i : Nat), ((s'.g.V.heap y).bind fun o => o.2.fields[i]?) = some a ↔
        ((s.g.V.heap y).bind fun o => o.2.fields[i]?) = some a := by
  obtain ⟨-, -, -, -, -, hk, -, hf⟩ := h
  obtain ⟨h1, -, h3, -, -, -, h7⟩ := hk a (List.mem_cons_self ..) (by simp)
  exact ⟨h1, h3, h7, hf a (List.mem_cons_self ..)⟩

/-- The roles are apart: a zero bound at the accumulator's address, an
accumulator pair whose mate is `a` (a retirement returning `a` twice), or
a scalar bound as the accumulator is no cursor an edge is taken at. -/
example (z : Nat) (hz : cur.zero = some z) (hacc : cur.acc = some z) : ¬ DecRoles a cur := by
  rintro ⟨hnd, -, -⟩
  simp [DecCursor.addrs, DecCursor.liveAddrs, hz, hacc, List.nodup_cons] at hnd

example (q : Nat) (hp : cur.pair = some (.live .chunksLoop q a)) : ¬ DecRoles a cur := by
  rintro ⟨hnd, -, -⟩
  simp [DecCursor.addrs, DecCursor.liveAddrs, hp, List.nodup_cons] at hnd

example (hacc : cur.acc = some (box 0)) : ¬ DecRoles a cur := by
  rintro ⟨-, hsc, -⟩
  exact hsc (box 0) (by simp [DecCursor.addrs, DecCursor.liveAddrs, hacc])
    (by simp [IsScalar, box])

/-- The zero's last drop comes after its pair is gone: one with the pair
still bound is no `zeroDecProj`. -/
example (pr : DecPair) (hp : cur.pair = some pr) :
    ¬ DecActOp A tid a hf W φ c p s s' φ' cur cur' .zeroDecProj := by
  rintro ⟨-, -, hnone, -⟩
  rw [hp] at hnone; cases hnone

/-- A retirement leaving its block's token not the call's is no
`retirePair`. -/
example (hnot : ∀ b, ¬ s'.mineTok b) :
    ¬ DecActOp A tid a hf W φ c p s s' φ' cur cur' .retirePair := by
  rintro ⟨-, -, -, -, -, -, site, q, m, o, -, -, -, -, -, -, -, htok, -⟩
  exact hnot _ htok

/-- A private edge is never taken with a landing next (inside a split
retain or release). -/
example {Q₀ : Nat → Prop} (rest : List DecAct) (hr : cur.rest = .incLand :: rest) :
    ¬ DecPriv A Q₀ tid a W cur c p s s' := fun h => (h.1 rest).1 hr

/-- A result present at every cut of the run is no result of it. -/
example (s₀ : RunState) (tr : List RunStep) (r x : Nat)
    (h : ∀ j, j ≤ tr.length → ((RunStep.last s₀ (tr.take j)).g.V.heap r).isSome) :
    ¬ DecReturn s₀ tr r x := by
  rintro ⟨⟨k, st, hk, -, hnone, -⟩, -⟩
  have hk' : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
  have := h k (Nat.le_of_lt hk')
  rw [hnone] at this; cases this

/-- The trace predicate at the lent domain: `Q₀ = fun b => Q b ∧ b ≠ a`
reaches the call's own edges (`DecOwnE`), and so `OwnE_R` and `DecStep`. -/
example {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}
    {a x r : Nat} {s₀ : RunState} {tr : List RunStep} {word : List DecAct}
    (h : DecTraceOn A Ψ (fun b => Q b ∧ b ≠ a) Q tid hf a x r s₀ tr word) :
    GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ (fun b => Q b ∧ b ≠ a) Q tid a hf)
      (DecEnvE tid) Q (fun _ => False) tid hf [] (.idle, DecCursor.start word) s₀ tr
      (.idle, DecCursor.start []) := h.2.2.1

end LeanObjectModel.DecGrammarTests

/-! ## Private adoptions (tests) -/

namespace LeanObjectModel.DecPrivAdoptTests

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-- The state before a private adoption of `o` at `0x40`: its block raw
and pending, its bytes `rd`, no object. -/
def pre (o : Obj) (rd : ByteReader) : RunState :=
  ⟨⟨⟨fun _ => none, [(0x40, o.extent)], []⟩, rd, fun _ => 0, [], [], [], [(0x40, o.extent)], [], [], []⟩,
    fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- After it: `o` published, the call holding its one reference. -/
def post (o : Obj) (rd : ByteReader) : RunState :=
  ⟨⟨(pre o rd).g.V.publish 0x40 o, rd, single 0x40, [], [], [], [], [], [], []⟩,
    single 0x40, fun _ => False, fun _ => False, none⟩

/-- The adoption, an allocator step, for any fresh well-formed
count-1 object with no references and an allocation's header. -/
theorem adopt (o : Obj) (rd : ByteReader) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : ∀ q, o.2.refs.count q = 0) (hh : AllocHeader o) :
    AllocStep A (fun q => o.2.refs.count q) (single 0x40) (pre o rd).g (post o rd).g :=
  .adopt (p := 0x40) (o := o) (by simp [pre]) (by simp [pre]) rfl hwf hrc
    (fun q => by simp [hrefs]) rfl rfl
    (funext fun q => by simp [pre, post, hrefs]) rfl rfl rfl
    (by simp [pre, post]) rfl hh

/-- What the private allocator form asks of an adoption. -/
def AdoptEncoded (o : Obj) (rd : ByteReader) : Prop :=
  ∀ x o', (pre o rd).g.V.heap x = none → (post o rd).g.V.heap x = some o' → ObjAt A (post o rd).g.rd x o'

theorem adoptEncoded_iff (o : Obj) (rd : ByteReader) : AdoptEncoded o rd ↔ ObjAt A rd 0x40 o := by
  constructor
  · intro h; exact h 0x40 o rfl (by simp [post, AllocView.publish])
  · intro h x o' _ h'
    simp only [post, AllocView.publish] at h'
    split at h'
    · cases h'; subst_vars; exact h
    · simp [pre] at h'

/-- A private adoption of `o` with bytes `rd` is a private allocator form
exactly when its bytes encode `o`. -/
theorem privForm (o : Obj) (rd : ByteReader) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : ∀ q, o.2.refs.count q = 0) (hh : AllocHeader o) (henc : ObjAt A rd 0x40 o) :
    DecPrivForm A (fun _ => False) (fun q => o.2.refs.count q) (single 0x40) (pre o rd) (post o rd) :=
  .inl ⟨adopt o rd hwf hrc hrefs hh, rfl, rfl, (adoptEncoded_iff o rd).mpr henc⟩

/-- `lean_mk_empty_array_with_capacity(4)` (Div.c:3471's kind). -/
def emptyArr : Obj := (⟨1, objectCsSz, 0, Layout.tagArray⟩, .array 4 [])
/-- A constructor of two scalar-boxed fields. -/
def ctor2 : Obj := (⟨1, 24, 2, 0⟩, .ctor [box 1, box 2] [])
/-- `lean_byte_array_replicate(3, 0)`'s scalar array. -/
def zeros3 : Obj := (⟨1, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 3 [0, 0, 0])
/-- A string `"x"` of capacity 8. -/
def strX : Obj := (⟨1, objectCsSz, 0, Layout.tagString⟩, .string 8 1 [0x78])

/-- **Each private adoption kind on the path, encoded, is admitted.** -/
example : DecPrivForm A (fun _ => False) (fun q => emptyArr.2.refs.count q) (single 0x40)
    (pre emptyArr (readerOf [(0x40, emptyArr)])) (post emptyArr (readerOf [(0x40, emptyArr)])) :=
  privForm emptyArr (readerOf [(0x40, emptyArr)]) (by decide) rfl (fun _ => rfl) (by simp [AllocHeader, emptyArr, objectCsSz]) (by decide)

example : DecPrivForm A (fun _ => False) (fun q => ctor2.2.refs.count q) (single 0x40)
    (pre ctor2 (readerOf [(0x40, ctor2)])) (post ctor2 (readerOf [(0x40, ctor2)])) :=
  privForm ctor2 (readerOf [(0x40, ctor2)]) (by decide) rfl (fun q => by simp [ctor2, ObjBody.refs, ObjBody.fields, box, IsScalar]) trivial
    (by decide)

example : DecPrivForm A (fun _ => False) (fun q => zeros3.2.refs.count q) (single 0x40)
    (pre zeros3 (readerOf [(0x40, zeros3)])) (post zeros3 (readerOf [(0x40, zeros3)])) :=
  privForm zeros3 (readerOf [(0x40, zeros3)]) (by decide) rfl (fun _ => rfl) (by simp [AllocHeader, zeros3, objectCsSz]) (by decide)

example : DecPrivForm A (fun _ => False) (fun q => strX.2.refs.count q) (single 0x40)
    (pre strX (readerOf [(0x40, strX)])) (post strX (readerOf [(0x40, strX)])) :=
  privForm strX (readerOf [(0x40, strX)]) (by decide) rfl (fun _ => rfl) (by simp [AllocHeader, strX, objectCsSz]) (by decide)

/-- The bytes of `lean_alloc_array(2, 4)` before its stores: the empty
array's encoding, its size word already 2. -/
def sized : ByteReader := fun x => if x = 0x40 + Layout.offSize then some 2 else readerOf [(0x40, emptyArr)] x

/-- **An array adopted size first, privately, fails the adoption's
encoding clause**: the allocator step holds and so does
`OwnStepS.alloc`'s `reads` (its initialized-size branch), but the bytes
encode no object, so the private allocator form's encoding clause
(`AdoptEncoded`) fails. -/
example : AllocStep A (fun q => emptyArr.2.refs.count q) (single 0x40) (pre emptyArr sized).g
      (post emptyArr sized).g ∧
    (∃ cap rd₀, emptyArr.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt sized (0x40 + Layout.offSize) n) ∧
      WritesOnly rd₀ sized (0x40 + Layout.offSize) 8 ∧ ObjAt A rd₀ 0x40 emptyArr ∧ ZeroPadded rd₀ 0x40 emptyArr) ∧
    ¬ AdoptEncoded emptyArr sized := by
  refine ⟨adopt emptyArr sized (by decide) rfl (fun _ => rfl) (by simp [AllocHeader, emptyArr, objectCsSz]),
    ⟨4, readerOf [(0x40, emptyArr)], rfl, ⟨2, by decide, by decide⟩,
      fun x hx => by simp only [sized]; split <;> first | omega | rfl, by decide,
      fun _ _ h => by cases h⟩, ?_⟩
  rw [adoptEncoded_iff]; decide

/-- **No private edge while the fill is bound** (`lean_mk_array`,
Div.c:3302, allocates and fills in one loop): a private adoption that is
a private allocator form, inserted between the fill's adoption and its
writer's start, is no private edge. -/
example {tid a d n : Nat} {W : List Nat} (cur : DecCursor) (hfill : cur.fill = some (.allocated d n)) :
    DecPrivForm A (fun _ => False) (fun q => emptyArr.2.refs.count q) (single 0x40)
      (pre emptyArr (readerOf [(0x40, emptyArr)])) (post emptyArr (readerOf [(0x40, emptyArr)])) ∧
    ¬ DecPriv A (fun _ => False) tid a W cur (fun q => emptyArr.2.refs.count q) (single 0x40)
      (pre emptyArr (readerOf [(0x40, emptyArr)])) (post emptyArr (readerOf [(0x40, emptyArr)])) := by
  refine ⟨privForm emptyArr (readerOf [(0x40, emptyArr)]) (by decide) rfl (fun _ => rfl)
    (by simp [AllocHeader, emptyArr, objectCsSz]) (by decide), fun h => ?_⟩
  have h2 := h.2.1
  rw [hfill] at h2; cases h2

end LeanObjectModel.DecPrivAdoptTests

/-! ## Narrowings at the runtime's steps (tests) -/

namespace LeanObjectModel.DecNarrowTests

open LeanObjectModel

/-- **The fill's loop needs no private edge**: its expansion is its
adoption, start, stores and finish, consecutive (`lean_mk_array`'s one
loop, Div.c:3302); and its finish unbinds it, so the private edges after
it (the destination's use and drop, Div.c:3303-3304) are at a cursor
with no fill bound. -/
example (n : Nat) :
    DecEvExp (.fill n) (.fillAlloc n :: .fillStart :: List.replicate n .fillStore ++ [.fillFinish]) :=
  .fill n

example {A : AddrProfile} {tid a : Nat} {hf : Nat → Nat} {W : List Nat} {φ φ' : PhaseR}
    {c p : Nat → Nat} {s s' : RunState} {cur cur' : DecCursor}
    (h : DecActOp A tid a hf W φ c p s s' φ' cur cur' .fillFinish) : cur'.fill = none :=
  h.2.2.2.2.2.1

/-- The zero, `lean_byte_array_replicate(0, 0)` at count 1. -/
def zeroObj : Obj := (⟨1, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 0 [])

/-- A heap holding only the zero, at `0x40`. -/
def zH : LeanHeap := fun c => if c = 0x40 then some zeroObj else none

/-- A view of that heap, the zero's block `(0x40, m)`. -/
def zV (m : Nat) : AllocView := ⟨zH, [], [(0x40, m)]⟩

/-- After its drop: nothing, and no block. -/
def zV' (m : Nat) : AllocView :=
  { zV m with heap := fun _ => none, blocks := (zV m).blocks.filter fun b => b.1 ∉ [0x40] }

theorem zdel : Deletion zH 0x40 [0x40] (fun _ => none) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨zeroObj, by simp [zH], by simp [edgesFrom, decN, decRef, decRefCold, zeroObj]⟩
  freed := fun _ _ => rfl
  survivors := by
    intro c o hc hcF
    simp only [zH] at hc
    split at hc
    · subst_vars; simp at hcF
    · cases hc
  absent := fun _ _ => rfl

/-- **The zero's last drop, as the runtime takes it** (`lean_dec` at
Div.c:3436 at count 1: `lean_dec_ref`, then `lean_dec_ref_cold`, which
frees it): a `DecRef` of it, from a block of its extent. A component
check: the complete action is `DecNarrowFull.zeroProj_ok`. -/
example (rd : ByteReader) :
    AllocBacked (zV zeroObj.extent) 0x40 zeroObj ∧ DecRef 0x40 (zV zeroObj.extent) rd (.ok (zV' zeroObj.extent, rd)) :=
  ⟨by simp [AllocBacked, zV, zeroObj],
    ⟨zeroObj, by simp [zV, zH], [0x40], fun _ => none, zdel, rfl,
      fun _ _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩⟩

/-- **A block of another size does not back the zero**: the same
deletion is a `DecRef` there too, but the zero is not backed at its
extent. A component check: the complete step, an unsized `mi_free` of a
larger block rejected by `zeroDecProj`, is
`DecNarrowFull.zeroProj_oversized`. -/
example (rd : ByteReader) :
    DecRef 0x40 (zV (zeroObj.extent + 8)) rd (.ok (zV' (zeroObj.extent + 8), rd)) ∧
      ¬ AllocBacked (zV (zeroObj.extent + 8)) 0x40 zeroObj :=
  ⟨⟨zeroObj, by simp [zV, zH], [0x40], fun _ => none, zdel, rfl,
      fun _ _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩,
    by simp [AllocBacked, zV, zeroObj]⟩

/-- An exclusive array of two elements at capacity 2: full. -/
def fullArr : Obj := (⟨1, objectCsSz, 0, Layout.tagArray⟩, .array 2 [box 1, box 2])
/-- The same elements at capacity 4: room for a push. -/
def roomArr : Obj := (⟨1, objectCsSz, 0, Layout.tagArray⟩, .array 4 [box 1, box 2])

/-- **Push growth, as the runtime takes it, is a private form**
(`lean_array_push` at an exclusive full array: `lean_copy_expand_array(a,
true)`, object.cpp:2458-2466): a growth copy of this full exclusive
array (`fullArr` at `0x40`), given that the step is an `EnvPrimX`
primitive, is admitted. The complete form at the concrete growth is
`DecNarrowFull.push_priv`. -/
example {A : AddrProfile} {Q₀ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (E : RuntimeEnv A) (r : Nat) (hX : EnvPrimX A c p s.g s'.g) (hx : s.g.V.heap 0x40 = some fullArr)
    (hc : CopyExpandArray E 0x40 true s.g.V s.g.rd (.ok (r, s'.g.V, s'.g.rd))) :
    DecPrivForm A Q₀ c p s s' :=
  .inr (.inr ⟨hX, .inr (.inr (.inr (.inl ⟨E, 0x40, r, 2, _, _, hx, rfl, rfl, hc⟩)))⟩)

/-- **An exclusive array with room is not full**, so the growth clause
does not hold of it (the runtime pushes such an array in place). A
component check: the complete same-capacity copies rejected by the
private form are `DecNarrowFull.room_copy` and `DecNarrowFull.full_copy`. -/
example {A : AddrProfile} {s s' : RunState}
    (hx : ∀ y, s.g.V.heap y = if y = 0x40 then some roomArr else none) :
    ¬ ∃ (E : RuntimeEnv A) (x r cap : Nat) (h : ObjHdr) (es : List Nat),
        s.g.V.heap x = some (h, .array cap es) ∧ h.rc = 1 ∧ es.length = cap ∧
        CopyExpandArray E x true s.g.V s.g.rd (.ok (r, s'.g.V, s'.g.rd)) := by
  rintro ⟨E, x, r, cap, h, es, hh, -, hlen, -⟩
  rw [hx] at hh
  split at hh
  · simp only [roomArr, Option.some.injEq, Prod.mk.injEq, ObjBody.array.injEq] at hh
    obtain ⟨-, rfl, rfl⟩ := hh
    simp at hlen
  · cases hh

/-- The profile of the concrete push. -/
abbrev PA : AddrProfile := .aarch64_va48

/-- An environment whose fresh blocks are any in range. -/
def PE : RuntimeEnv PA := ⟨fun p n => PA.RangeOK p n, fun _ _ => False, fun _ _ h => h, fun _ _ h => h.elim⟩

/-- The full array alone, at `0x40`, in its block. -/
def V₀ : AllocView := ⟨fun c => if c = 0x40 then some fullArr else none, [], [(0x40, fullArr.extent)]⟩

/-- Its copy grown to capacity `(2 + 1) * 2`. -/
def grown : Obj := copyArrayObj fullArr.1 (expandCap 2 true) [box 1, box 2]

/-- After the growth: the copy at `0x1000`, the full array's block freed. -/
def V₁ : AllocView := (V₀.addObj 0x1000 grown).freeObj 0x40

/-- The growth itself: the copy written at a fresh block, the exclusive
original freed without a count change. -/
theorem push (rd : ByteReader) :
    CopyExpandArray PE 0x40 true V₀ rd (.ok (0x1000, V₁, writeBytes rd 0x1000 grown.encode)) := by
  have hlen : grown.encode.length ≤ grown.extent := by decide
  have hw : WritesOnly rd (writeBytes rd 0x1000 grown.encode) 0x1000 grown.extent := fun x hx =>
    writeBytes_writesOnly rd 0x1000 grown.encode x (by omega)
  refine ⟨fullArr.1, 2, [box 1, box 2], by simp [V₀, fullArr], ?_⟩
  simp only
  refine ⟨⟨by decide, (by decide : PA.RangeOK 0x1000 grown.extent), by decide, ?_, ?_, ?_⟩,
    writeBytes rd 0x1000 grown.encode, hw,
    ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt rd 0x1000 grown.encode), ?_⟩
  · intro a o h
    simp only [V₀] at h
    split at h
    · cases h; subst_vars; decide
    · cases h
  · intro b hb; simp [V₀] at hb
  · intro b hb
    simp only [V₀, List.mem_singleton] at hb; subst hb; decide
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- **The runtime's push growth meets the narrowed copy form**: the full
exclusive array, grown into a fresh block with its encoded copy. -/
example (rd : ByteReader) :
    ∃ (E : RuntimeEnv PA) (x r cap : Nat) (h : ObjHdr) (es : List Nat),
      V₀.heap x = some (h, .array cap es) ∧ h.rc = 1 ∧ es.length = cap ∧
      CopyExpandArray E x true V₀ rd (.ok (r, V₁, writeBytes rd 0x1000 grown.encode)) :=
  ⟨PE, 0x40, 0x1000, 2, fullArr.1, [box 1, box 2], by simp [V₀, fullArr], rfl, rfl, push rd⟩

end LeanObjectModel.DecNarrowTests
