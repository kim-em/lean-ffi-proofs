/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.DecGrammar

/-!
# The gcd call's narrowed arms on whole concrete steps (allocator actions)

`LeanObjectModel/GcdGrammar.lean`'s pair and raw-block actions, each
stated at the trace's own predicate, `GcdStep` (the cursor's roles, the
cut's annotations, the action's operational content), on a concrete
state pair whose step is the runtime's allocator step (`AllocStep`):
- **2, the state adopted with both slots the tracked operand**: operands
  `a = b = t`, both resolved to `t`; the pair `.ctor [t, t] []` adopted
  at a fresh block, the allocator moving the call's two references to
  `t` into its two slots (`c t = 2`). Admitted.
- **2n, one aliased slot reference erased**: the same cursor; the
  allocator adopts `.ctor [t, z] []` instead, `z` another object the call
  holds, unbound (`c t = 1`, `c z = 1`). `OldAdoptState` checks the
  operands only as members of the pair's fields, not the slots'
  multiplicity, so under aliasing it lets the pair hold `t` once, one of
  the call's two references to `t` never moved into a slot; the arm's
  exact body `.ctor [ra, rb] []` rejects it.
- **3, slot 0's exact re-adoption**: from a retired result, `initSlot0`
  writes the divisor's pointer into the block's slot-0 word (an
  allocator write inside the call's raw block), then `readopt` adopts the
  block as the new state `(y, rem)` at the retired extent. Both admitted,
  the state then bound live.
- **3n, re-adoption at another extent**: the cursor's retired block
  `(q, 32)` a raw token of the call's, the allocator adopting the 24-byte
  pair `[y, rem]` at `q`. `OldReadopt`, the arm without
  `Obj.extent … = e`, admits it; the arm rejects it, 24 ≠ 32. A pair
  with a scalar area (a larger extent) would not isolate the clause:
  the arm's exact body `.ctor [y, r] []`, of extent 24 whatever its
  fields, rejects it first, so the other extent is the retired block's.
- **4, the parent freed before the queued zero**: at the exit, the
  retired final pair's block freed (`freeFinal`), then the retired
  zero's (`freeZero`). Both admitted, in this order.
- **4n, the zero freed while the parent is retired**: `freeZero` at a
  cursor whose state is still the retired pair. `OldFreeZero`, the arm
  without `cur.st = none`, admits it; the arm rejects it.
-/

namespace LeanObjectModel.GcdNarrowFull

open LeanObjectModel
open LeanObjectModel.DecNarrowTests (PA)

/-! ## States -/
/-! ## States -/

/-- A run state: the view `V`, bytes `rd`, the threads' holdings
`held`, the raw blocks `raw`, the call's holdings `mine` and tokens
`tok`; nothing else in flight. -/
def stOf (V : AllocView) (rd : ByteReader) (held : Nat → Nat) (raw : List (Nat × Nat))
    (mine : Nat → Nat) (tok : Nat × Nat → Prop) : RunState :=
  ⟨⟨V, rd, held, [], [], [], raw, [], [], []⟩, mine, tok, fun _ => False⟩

/-- The tracked operand at `0x40`, a heap scalar array. -/
def tObj : Obj := (⟨1, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 8 [])

/-- Another object the call holds, at `0x80`. -/
def zObj : Obj := (⟨1, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 16 [])

/-- `t` at `0x40` and `z` at `0x80`, in their blocks, with the
`pending` blocks. -/
def Vtz (pending : List (Nat × Nat)) : AllocView :=
  ⟨fun c => if c = 0x40 then some tObj else if c = 0x80 then some zObj else none, pending,
    [(0x40, tObj.extent), (0x80, zObj.extent)]⟩

/-- The operands: `a = b = 0x40`, both of a heap value, `a` tracked. -/
def gT : GcdArgs := ⟨0x40, 0x40, 2 ^ 64, 2 ^ 64, .a⟩

theorem gT_heapOps : gT.heapOps = [0x40, 0x40] := by decide

/-- A pair's header: an unmarked tag-0 constructor of two object fields,
24 bytes. -/
def hP : ObjHdr := ⟨1, 24, 2, 0⟩

/-- The pair of fields `fs`. -/
def pairOf (fs : List Nat) : Obj := (hP, .ctor fs [])

/-- The threads' (and the call's) holdings: two references to `t`, one
to `z`. -/
def held₀ : Nat → Nat := fun x => if x = 0x40 then 2 else if x = 0x80 then 1 else 0

/-- After the allocator adopts `o` at `0x1000`: the references in its
slots moved into it, its own reference gained. -/
def heldAdopt (h : Nat → Nat) (o : Obj) : Nat → Nat := fun q => h q + single 0x1000 q - o.2.refs.count q

/-- **An allocator adoption of the pair `[f₀, f₁]` at `0x1000`** from
its raw 24-byte block (`AllocStep.adopt`). -/
theorem adoptStep {f₀ f₁ : Nat} {raw pend : List (Nat × Nat)} {rd : ByteReader} {mine mine' : Nat → Nat}
    {tok tok' : Nat × Nat → Prop} (hr : ((0x1000 : Nat), (24 : Nat)) ∈ raw)
    (hp : ((0x1000 : Nat), (24 : Nat)) ∈ pend) (hwf : (pairOf [f₀, f₁]).WF)
    (hle : ∀ q, (pairOf [f₀, f₁]).2.refs.count q ≤ held₀ q) :
    AllocStep PA (fun q => (pairOf [f₀, f₁]).2.refs.count q) (single 0x1000)
      (stOf (Vtz pend) rd held₀ raw mine tok).g
      (stOf ((Vtz pend).publish 0x1000 (pairOf [f₀, f₁])) rd (heldAdopt held₀ (pairOf [f₀, f₁]))
        (raw.erase (0x1000, 24)) mine' tok').g := by
  have he : (pairOf [f₀, f₁]).extent = 24 := by simp [pairOf, Obj.extent, align8, Layout.ctorObjsOff]
  exact .adopt (by rw [he]; exact hr) (by rw [he]; exact hp) rfl hwf rfl hle rfl rfl rfl rfl rfl rfl
    (by rw [he]; rfl) rfl trivial

/-- The pair `[f₀, f₁]`'s slot references, among `t` and `z`, are held. -/
theorem pair_le {f₀ f₁ : Nat} (h₀ : f₀ = 0x40 ∨ f₀ = 0x80) (h₁ : f₁ = 0x40 ∨ f₁ = 0x80)
    (hd : f₀ = f₁ → f₀ = 0x40) : ∀ q, (pairOf [f₀, f₁]).2.refs.count q ≤ held₀ q := by
  intro q
  by_cases e₁ : q = 0x40
  · subst e₁
    rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> first | decide | exact absurd (hd rfl) (by decide)
  by_cases e₂ : q = 0x80
  · subst e₂
    rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> first | decide | exact absurd (hd rfl) (by decide)
  rw [List.count_eq_zero.2]
  · exact Nat.zero_le _
  · intro hm
    have hs : (pairOf [f₀, f₁]).2.refs.Sublist [f₀, f₁] := List.filter_sublist
    have := hs.subset hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega

/-- What the state's adoption at `0x1000` binds. -/
theorem s'_heap (fs : List Nat) (pend raw : List (Nat × Nat)) (rd : ByteReader) (mine : Nat → Nat)
    (tok : Nat × Nat → Prop) (q : Nat) (o : Obj)
    (h : (stOf ((Vtz pend).publish 0x1000 (pairOf fs)) rd (heldAdopt held₀ (pairOf fs)) raw
      mine tok).g.V.heap q = some o) : o = pairOf fs ∨ o = tObj ∨ o = zObj := by
  simp only [stOf, AllocView.publish, Vtz] at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · cases h; exact .inr (.inl rfl)
    · split at h
      · cases h; exact .inr (.inr rfl)
      · cases h

/-- **A one-action cursor's moving step is its action**: the cut has no
annotation, and the private disjunct keeps the cursor. -/
theorem step_act {Q₀ : Nat → Prop} {hf : Nat → Nat} {g : GcdArgs} {W : List Nat}
    {c p : Nat → Nat} {s s' : RunState} {cur cur' : GcdCursor} {act : GcdAct}
    (hr : cur.rest = [act]) (hr' : cur'.rest = [])
    (h : GcdStep PA Q₀ 0 hf g W .idle c p s s' .idle cur cur') :
    GcdActOp PA 0 hf g W .idle c p s s' .idle cur cur' act := by
  obtain ⟨-, ⟨pre, act', cur₁, hrest, -, hann, hop⟩ | ⟨-, -, hcur, -⟩⟩ := h
  · rw [hr, hr'] at hrest
    cases pre with
    | cons a l => simp at hrest
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at hrest
      subst hrest
      simp only [GcdAnnots] at hann; subst hann
      exact hop
  · have := congrArg GcdCursor.rest hcur
    rw [hr, hr'] at this
    cases this

/-! ## 2. The state adopted with both slots the tracked operand -/

/-- The cursor at the state's adoption: both operands resolved to `t`. -/
def c2 : GcdCursor := { GcdCursor.start [.adoptState] with ra := some 0x40, rb := some 0x40 }

/-- After it: the state live, its slots `t` and `t`. -/
def c2' : GcdCursor :=
  { GcdCursor.start [.adoptState] with
    rest := [], ra := none, rb := none,
    st := some (.live 0x1000 0x40 0x40) }

/-- Before: `t` and `z`, the pair's block pending. -/
def s2 (rd : ByteReader) : RunState :=
  stOf (Vtz [(0x1000, 24)]) rd held₀ [(0x1000, 24)] held₀ fun _ => False

/-- After an adoption of `pairOf fs`. -/
def s2' (fs : List Nat) (rd : ByteReader) : RunState :=
  stOf ((Vtz [(0x1000, 24)]).publish 0x1000 (pairOf fs)) rd (heldAdopt held₀ (pairOf fs)) []
    (heldAdopt held₀ (pairOf fs)) fun _ => False

theorem roles2 : GcdRoles gT c2 := by unfold GcdRoles; decide

/-- **The runtime's adoption of the state `[t, t]` is accepted at the
call site**: the allocator's adoption, moving both of the call's
references to `t` into the slots, is `GcdStep`'s `adoptState` action,
the state bound live with both slots `t`. -/
theorem adopt_aliased (Q₀ : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (rd : ByteReader) :
    GcdStep PA Q₀ 0 hf gT W .idle (fun q => (pairOf [0x40, 0x40]).2.refs.count q) (single 0x1000)
      (s2 rd) (s2' [0x40, 0x40] rd) .idle c2 c2' ∧ c2'.st = some (.live 0x1000 0x40 0x40) :=
  ⟨⟨roles2, .inl ⟨[], .adoptState, c2, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ hb => by simp [c2, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start] at hb,
    0x1000, 0x40, 0x40, hP, rfl, rfl, by decide,
    fun b hb hx => by
      simp_all [gT_heapOps, c2, GcdCursor.liveAddrs, GcdCursor.start, GcdPair.liveAddrs],
    ⟨adoptStep (List.mem_singleton_self _) (List.mem_singleton_self _) (by decide) (pair_le (.inl rfl) (.inl rfl) fun _ => rfl), rfl, rfl⟩, rfl, rfl⟩⟩,
    rfl⟩

/-! ## 2n. One aliased slot reference erased -/

/-- **The adoption arm checking membership, not multiplicity** (a local
test definition): `adoptState` with `DecAdopts … q (h, .ctor [ra, rb] [])`
replaced by an allocator adoption of `q` whose fields hold `ra` and `rb`
as members. Under aliasing (`ra = rb`) it admits a pair holding the
operand once. -/
def OldAdoptState (A : AddrProfile) (g : GcdArgs) (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState)
    (φ' : PhaseR) (cur cur' : GcdCursor) : Prop :=
  φ = .idle ∧ φ' = .idle ∧ cur.st = none ∧ GcdRawKept cur [] s s' ∧
    ∃ q ra rb h fs, cur.ra = some ra ∧ cur.rb = some rb ∧ q ∉ cur.addrs g ∧
      GcdKeepsBut g cur [ra, rb] c p s s' ∧ AllocStep A c p s.g s'.g ∧ s.g.V.heap q = none ∧
      s'.g.V.heap q = some (h, .ctor fs []) ∧ ra ∈ fs ∧ rb ∈ fs ∧ h.tag = 0 ∧
      cur' = { cur with rest := cur'.rest, ra := none, rb := none, st := some (.live q ra rb) }

/-- **The adoption of `[t, z]` at the aliased cursor**: a genuine
allocator adoption (its consumption the pair's slots, one reference to
`t` and one to `z`), admitted by `OldAdoptState` (`t` is a member of
`[t, z]`) and rejected at the call site: `adoptState`'s exact body
`.ctor [ra, rb] []`, here `.ctor [t, t] []`, is at no address after the
step, one of the call's two references to `t` not moved into a slot. -/
theorem adopt_erased (Q₀ : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (rd : ByteReader) :
    OldAdoptState PA gT .idle (fun q => (pairOf [0x40, 0x80]).2.refs.count q) (single 0x1000)
        (s2 rd) (s2' [0x40, 0x80] rd) .idle c2 c2' ∧
      ¬ GcdStep PA Q₀ 0 hf gT W .idle (fun q => (pairOf [0x40, 0x80]).2.refs.count q)
        (single 0x1000) (s2 rd) (s2' [0x40, 0x80] rd) .idle c2 c2' := by
  refine ⟨⟨rfl, rfl, rfl,
    fun _ hb => by simp [c2, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start] at hb,
    0x1000, 0x40, 0x40, hP, [0x40, 0x80], rfl, rfl, by decide,
    fun b hb hx => by
      simp_all [gT_heapOps, c2, GcdCursor.liveAddrs, GcdCursor.start, GcdPair.liveAddrs],
    adoptStep (List.mem_singleton_self _) (List.mem_singleton_self _) (by decide) (pair_le (.inl rfl) (.inr rfl) fun h => by cases h), rfl, rfl,
    by decide, by decide, rfl, rfl⟩, ?_⟩
  intro hs
  have hop := step_act rfl rfl hs
  simp only [GcdActOp] at hop
  obtain ⟨-, -, -, -, q, ra, rb, h, hra, hrb, -, -, ⟨-, -, hq⟩, -, -⟩ := hop
  simp only [c2, Option.some.injEq] at hra hrb; subst hra; subst hrb
  rcases s'_heap _ _ _ _ _ _ _ _ hq with h' | h' | h' <;> simp [pairOf, tObj, zObj] at h'

/-! ## 3. Slot 0's exact re-adoption -/

/-- The cursor at the result's slot-0 write: the result retired to its
24-byte block at `0x1000`, the divisor `t`, the remainder `z`. -/
def c3 : GcdCursor :=
  { GcdCursor.start [.initSlot0, .readopt] with
    res := some (.retired 0x1000 24), y := some 0x40,
    rem := some 0x80 }

/-- After the write: the same bindings, `readopt` next. -/
def c3a : GcdCursor :=
  { GcdCursor.start [.readopt] with
    res := some (.retired 0x1000 24), y := some 0x40,
    rem := some 0x80 }

/-- After the re-adoption: the state live as `(y, rem)`. -/
def c3b : GcdCursor := { GcdCursor.start [] with st := some (.live 0x1000 0x40 0x80) }

/-- The call's token: the retired block. -/
def tok3 : Nat × Nat → Prop := fun b => b = (0x1000, 24)

/-- The bytes after the slot-0 write: `y`'s pointer at `0x1000 + 8`. -/
def rd3 (rd : ByteReader) : ByteReader :=
  writeBytes rd (0x1000 + Layout.ctorObjsOff) (leBytes 8 0x40)

/-- Before the write: `t` and `z`, the retired block pending and the
call's. -/
def s3 (rd : ByteReader) : RunState := stOf (Vtz [(0x1000, 24)]) rd held₀ [(0x1000, 24)] held₀ tok3

/-- After the write. -/
def s3a (rd : ByteReader) : RunState :=
  stOf (Vtz [(0x1000, 24)]) (rd3 rd) held₀ [(0x1000, 24)] held₀ tok3

/-- After the re-adoption. -/
def s3b (rd : ByteReader) : RunState :=
  stOf ((Vtz [(0x1000, 24)]).publish 0x1000 (pairOf [0x40, 0x80])) (rd3 rd)
    (heldAdopt held₀ (pairOf [0x40, 0x80])) [] (heldAdopt held₀ (pairOf [0x40, 0x80])) tok3

theorem roles3 : GcdRoles gT c3 := by unfold GcdRoles; decide

theorem roles3a : GcdRoles gT c3a := by unfold GcdRoles; decide

theorem rd3_writes (rd : ByteReader) : WritesOnly rd (rd3 rd) (0x1000 + Layout.ctorObjsOff) 8 := by
  have h := writeBytes_writesOnly rd (0x1000 + Layout.ctorObjsOff) (leBytes 8 0x40)
  rwa [show (leBytes 8 0x40).length = 8 by decide] at h

/-- `t` and `z` lie below the written word. -/
theorem tz_below (b : Nat) (o : Obj) (h : (Vtz [(0x1000, 24)]).heap b = some o) :
    b + o.extent ≤ 0x1000 + Layout.ctorObjsOff := by
  simp only [Vtz] at h
  split at h
  · cases h; subst_vars; decide
  · split at h
    · cases h; subst_vars; decide
    · cases h

/-- **The slot-0 write is accepted at the call site**: an allocator
write inside the call's raw block (`AllocStep.init`), the 8 bytes at
`q + Layout.ctorObjsOff` now `y`'s pointer, nothing else changed. -/
theorem init_ok (Q₀ : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (rd : ByteReader) :
    GcdStep PA Q₀ 0 hf gT W .idle (fun _ => 0) (fun _ => 0) (s3 rd) (s3a rd) .idle c3 c3a :=
  ⟨roles3, .inl ⟨[], .initSlot0, c3, rfl, rfl, rfl, rfl, rfl,
    .init (p := 0x1000) (n := 24) (q := 0x1000 + Layout.ctorObjsOff) (m := 8)
      (List.mem_singleton_self _) (List.mem_singleton_self _) (by decide) (by decide) rfl
      (rd3_writes rd) rfl rfl rfl rfl rfl rfl,
    fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl,
      fun o ho x _ h₂ => rd3_writes rd x (.inl (by have := tz_below _ _ ho; omega)), rfl⟩,
    0x1000, 24, 0x40, rfl, rfl, rfl, List.mem_singleton_self _,
    fun blk hb hx => by simp_all [c3, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start],
    rfl, rd3_writes rd, writeBytes_bytesAt rd _ _, rfl, rfl⟩⟩

/-- **The re-adoption is accepted at the call site**: the allocator's
adoption of the retired block as `(y, rem)`, at its 24 bytes, the state
bound live. -/
theorem readopt_ok (Q₀ : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (rd : ByteReader) :
    GcdStep PA Q₀ 0 hf gT W .idle (fun q => (pairOf [0x40, 0x80]).2.refs.count q) (single 0x1000)
      (s3a rd) (s3b rd) .idle c3a c3b ∧ c3b.st = some (.live 0x1000 0x40 0x80) :=
  ⟨⟨roles3a, .inl ⟨[], .readopt, c3a, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    0x1000, 24, 0x40, 0x80, hP, rfl, rfl, rfl,
    fun blk hb hx => by simp_all [c3a, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start],
    fun b hb hx => by
      simp_all [gT_heapOps, c3a, GcdCursor.liveAddrs, GcdCursor.start, GcdPair.liveAddrs],
    ⟨adoptStep (List.mem_singleton_self _) (List.mem_singleton_self _) (by decide) (pair_le (.inl rfl) (.inr rfl) fun h => by cases h), rfl, rfl⟩,
    rfl, rfl, rfl⟩⟩, rfl⟩

/-! ## 3n. Re-adoption at another extent -/

/-- The cursor at a re-adoption whose retired block is 32 bytes. -/
def c3n : GcdCursor :=
  { GcdCursor.start [.readopt] with
    res := some (.retired 0x1000 32), y := some 0x40,
    rem := some 0x80 }

/-- The call's tokens: the cursor's 32-byte block and the 24-byte block
the allocator adopts. -/
def tok3n : Nat × Nat → Prop := fun b => b = (0x1000, 32) ∨ b = (0x1000, 24)

/-- Before: the cursor's 32-byte block a raw token of the call's, beside
the pending 24-byte block the pair is adopted from. -/
def s3n (rd : ByteReader) : RunState :=
  stOf (Vtz [(0x1000, 24)]) rd held₀ [(0x1000, 32), (0x1000, 24)] held₀ tok3n

/-- After the adoption of `[t, z]` from the 24-byte block. -/
def s3n' (rd : ByteReader) : RunState :=
  stOf ((Vtz [(0x1000, 24)]).publish 0x1000 (pairOf [0x40, 0x80])) rd
    (heldAdopt held₀ (pairOf [0x40, 0x80])) [(0x1000, 32)] (heldAdopt held₀ (pairOf [0x40, 0x80]))
    tok3n

/-- **The re-adoption arm without its extent clause** (a local test
definition): `readopt` without `Obj.extent (h, .ctor [y, r] []) = e`. -/
def OldReadopt (A : AddrProfile) (g : GcdArgs) (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState)
    (φ' : PhaseR) (cur cur' : GcdCursor) : Prop :=
  φ = .idle ∧ φ' = .idle ∧ cur.st = none ∧ cur.x = none ∧ cur.quot = none ∧
    ∃ q e y r h, cur.res = some (.retired q e) ∧ cur.y = some y ∧ cur.rem = some r ∧
      GcdRawKept cur [(q, e)] s s' ∧ GcdKeepsBut g cur [y, r] c p s s' ∧
      DecAdopts A c p s s' q (h, .ctor [y, r] []) ∧ h.tag = 0 ∧
      cur' = { cur with
               rest := cur'.rest, st := some (.live q y r), y := none, vals := none,
               res := none, rem := none }

/-- **A re-adoption at another extent than the retired block's**: the
cursor's retired block `(0x1000, 32)` a raw token of the call's, the
allocator adopting the 24-byte pair `[y, rem]` at `0x1000`. Admitted by
`OldReadopt` (every clause but the extent's) and rejected at the call
site: the pair's extent, 24, is not the retired block's, 32. -/
theorem readopt_extent (Q₀ : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (rd : ByteReader) :
    ((0x1000, 32) ∈ (s3n rd).g.raw ∧ (s3n rd).mineTok (0x1000, 32)) ∧
      OldReadopt PA gT .idle (fun q => (pairOf [0x40, 0x80]).2.refs.count q) (single 0x1000)
        (s3n rd) (s3n' rd) .idle c3n c3b ∧
      ¬ GcdStep PA Q₀ 0 hf gT W .idle (fun q => (pairOf [0x40, 0x80]).2.refs.count q)
        (single 0x1000) (s3n rd) (s3n' rd) .idle c3n c3b := by
  refine ⟨⟨List.mem_cons_self .., .inl rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, 0x1000, 32, 0x40, 0x80, hP,
    rfl, rfl, rfl,
    fun blk hb hx => by simp_all [c3n, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start],
    fun b hb hx => by
      simp_all [gT_heapOps, c3n, GcdCursor.liveAddrs, GcdCursor.start, GcdPair.liveAddrs],
    ⟨adoptStep (raw := [(0x1000, 32), (0x1000, 24)]) (by decide) (List.mem_singleton_self _)
      (by decide) (pair_le (.inl rfl) (.inr rfl) fun h => by cases h), rfl, rfl⟩,
    rfl, rfl⟩, ?_⟩
  intro hs
  have hop := step_act rfl rfl hs
  simp only [GcdActOp] at hop
  obtain ⟨-, -, -, -, -, q, e, y, r, h, hres, -, -, -, -, -, -, hext, -⟩ := hop
  simp only [c3n, Option.some.injEq, GcdPair.retired.injEq] at hres
  obtain ⟨-, rfl⟩ := hres
  have h24 : Obj.extent (h, ObjBody.ctor [y, r] []) = 24 := by simp [Obj.extent, align8, Layout.ctorObjsOff]
  rw [h24] at hext
  exact absurd hext (by decide)

/-! ## 4. The parent freed before the queued zero -/

/-- The exit's cursor: the final pair retired to `(0x1000, 24)`, the
zero to `(0x2000, 24)`, the result `t` reserved. -/
def c4 : GcdCursor :=
  { GcdCursor.start [.freeFinal, .freeZero] with
    st := some (.retired 0x1000 24),
    zero := some (.retired 0x2000 24), resv := some 0x40 }

/-- After the pair's free. -/
def c4a : GcdCursor :=
  { GcdCursor.start [.freeZero] with zero := some (.retired 0x2000 24), resv := some 0x40 }

/-- After the zero's free: the run's end, the result reserved. -/
def c4b : GcdCursor := { GcdCursor.start [] with resv := some 0x40 }

/-- Both blocks the call's. -/
def tok4 : Nat × Nat → Prop := fun b => b = (0x1000, 24) ∨ b = (0x2000, 24)

/-- The state with the raw blocks `raw`, each pending. -/
def s4 (raw : List (Nat × Nat)) (rd : ByteReader) : RunState := stOf (Vtz raw) rd held₀ raw held₀ tok4

theorem roles4 : GcdRoles gT c4 := by unfold GcdRoles; decide

theorem roles4a : GcdRoles gT c4a := by unfold GcdRoles; decide

/-- **A free of a raw block of the call's**, `mi_free` of a block the
thread owns (`AllocStep.free`). -/
theorem freeStep {raw : List (Nat × Nat)} {blk : Nat × Nat} (rd : ByteReader) (hm : blk ∈ raw) :
    AllocStep PA (fun _ => 0) (fun _ => 0) (s4 raw rd).g (s4 (raw.erase blk) rd).g :=
  .free (.inl hm) hm rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl

/-- A raw block's free keeps every object. -/
theorem keeps4 (raw raw' : List (Nat × Nat)) (rd : ByteReader) (b : Nat) :
    DecKeeps (fun _ => 0) (fun _ => 0) (s4 raw rd) (s4 raw' rd) b :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, rfl⟩

/-- **The final pair's free, then the zero's, are accepted at the call
site, in this order.** -/
theorem free_order (Q₀ : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (rd : ByteReader) :
    GcdStep PA Q₀ 0 hf gT W .idle (fun _ => 0) (fun _ => 0) (s4 [(0x1000, 24), (0x2000, 24)] rd)
        (s4 [(0x2000, 24)] rd) .idle c4 c4a ∧
      GcdStep PA Q₀ 0 hf gT W .idle (fun _ => 0) (fun _ => 0) (s4 [(0x2000, 24)] rd) (s4 [] rd)
        .idle c4a c4b := by
  refine ⟨⟨roles4, .inl ⟨[], .freeFinal, c4, rfl, rfl, rfl, rfl, rfl,
    freeStep (raw := [(0x1000, 24), (0x2000, 24)]) rd (List.mem_cons_self ..), fun _ => rfl,
    fun _ => rfl, rfl, fun b _ _ => keeps4 _ _ rd b, 0x1000, 24, rfl, fun blk hb hx => ?_, rfl, rfl,
    rfl⟩⟩,
    ⟨roles4a, .inl ⟨[], .freeZero, c4a, rfl, rfl, rfl, rfl, rfl,
    freeStep (raw := [(0x2000, 24)]) rd (List.mem_singleton_self _), fun _ => rfl, fun _ => rfl,
    rfl, fun b _ _ => keeps4 _ _ rd b, rfl, 0x2000, 24, rfl,
    fun blk hb hx => by simp_all [c4a, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start],
    rfl, rfl, rfl⟩⟩⟩
  simp [c4, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start] at hb
  rcases hb with rfl | rfl
  · exact absurd (List.mem_singleton_self _) hx
  · exact ⟨rfl, rfl, Iff.rfl, fun _ _ _ => rfl⟩

/-! ## 4n. The zero freed while the parent is retired -/

/-- The exit's cursor with the zero's free next, the pair still retired. -/
def c4n : GcdCursor :=
  { GcdCursor.start [.freeZero] with
    st := some (.retired 0x1000 24),
    zero := some (.retired 0x2000 24), resv := some 0x40 }

/-- After it, as the arm would bind it. -/
def c4n' : GcdCursor :=
  { GcdCursor.start [] with st := some (.retired 0x1000 24), resv := some 0x40 }

/-- **The zero's free without the parent's first** (a local test
definition): `freeZero` without `cur.st = none`. -/
def OldFreeZero (A : AddrProfile) (g : GcdArgs) (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState)
    (φ' : PhaseR) (cur cur' : GcdCursor) : Prop :=
  φ = .idle ∧ φ' = .idle ∧ AllocStep A c p s.g s'.g ∧ (∀ q, c q = 0) ∧
    (∀ q, p q = 0) ∧ s'.g.resv = s.g.resv ∧ GcdKeepsBut g cur [] c p s s' ∧
    ∃ z e, cur.zero = some (.retired z e) ∧ GcdRawKept cur [(z, e)] s s' ∧
      s'.g.raw = s.g.raw.erase (z, e) ∧
      s'.g.V = { s.g.V with pending := s.g.V.pending.erase (z, e) } ∧
      cur' = { cur with rest := cur'.rest, zero := none }

/-- **The zero's free while the final pair is still retired** is
admitted by `OldFreeZero` and rejected at the call site (`freeZero`
asks the state unbound: the pair's block freed first). -/
theorem free_zero_early (Q₀ : Nat → Prop) (hf : Nat → Nat) (W : List Nat) (rd : ByteReader) :
    OldFreeZero PA gT .idle (fun _ => 0) (fun _ => 0) (s4 [(0x1000, 24), (0x2000, 24)] rd)
        (s4 [(0x1000, 24)] rd) .idle c4n c4n' ∧
      ¬ GcdStep PA Q₀ 0 hf gT W .idle (fun _ => 0) (fun _ => 0)
        (s4 [(0x1000, 24), (0x2000, 24)] rd) (s4 [(0x1000, 24)] rd) .idle c4n c4n' := by
  refine ⟨⟨rfl, rfl, freeStep (raw := [(0x1000, 24), (0x2000, 24)]) (blk := (0x2000, 24)) rd
      (by decide), fun _ => rfl, fun _ => rfl, rfl, fun b _ _ => keeps4 _ _ rd b, 0x2000, 24, rfl,
    fun blk hb hx => ?_, rfl, rfl, rfl⟩, ?_⟩
  · simp [c4n, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start] at hb
    rcases hb with rfl | rfl
    · exact ⟨rfl, rfl, Iff.rfl, fun _ _ _ => rfl⟩
    · exact absurd (List.mem_singleton_self _) hx
  intro hs
  have hop := step_act rfl rfl hs
  simp only [GcdActOp] at hop
  obtain ⟨-, -, -, -, -, -, -, hst, -⟩ := hop
  simp [c4n] at hst

end LeanObjectModel.GcdNarrowFull
