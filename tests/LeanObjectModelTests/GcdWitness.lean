/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.GcdProv
import LeanObjectModelTests.DecWitness

/-!
# A full-trace witness for the gcd call's basecase path (GCD-TRACE-WITNESS)

`LeanObjectModel/GcdGrammar.lean`'s `GcdTraceOn`, built at a real input
whose run takes Euclid's loop once, and fed to the theorems on it:
`GcdTraceOn.embed_disc` and `GcdTraceOn.holders_charged` on the whole
trace, `GcdCharged.holder_pos` at two of its cuts.
- **The input**: `gcd t t`, `t` the `Nat` `2 ^ 63` at `0x40`, the least
  heap `Nat` (one limb), persistent (count 0), the caller holding one
  reference; the entry of `tests/LeanObjectModelTests/GcdProv.lean`
  (`s₀`, `entry₀`, `disc`). Its skeleton (`skel`, `decide +kernel`) is
  the two retains, the state's adoption, one iteration with a one-limb
  basecase division (`.small`) and the exit, no box: 20 events. The
  input was chosen with a Python mirror of `gcdSkel`, which nothing here
  relies on.
- **The run**: twenty-five own edges of the call's, no other thread's:
  the word's nineteen actions and six private edges. The private edges,
  at the cut before `bindRes`, allocate and adopt the division's scratch
  result as finished objects: the quotient `1` (one limb) and the
  remainder `0` (no limbs), `ByteArray`s of capacity 9 (the quotient's
  from the dividend's one limb, the remainder's from `ofUInt64`'s fixed
  start; see `qObj`, `rObj`), and the result
  pair `[quot, rem]`. How the runtime computes them (`divModSmall`, the
  pair's reuse) is not replayed edge by edge: the witness supplies the
  result, and `bindRes` checks its values and apartness. The quotient's
  drop frees it (`.free`, a deletion); the remainder becomes the exit's
  zero.
- **The bytes**: the reader is always `readerOf` of an image list, each
  block holding the object it holds or held: `l₁` (`t` and the state
  pair), then `imgQ`, `imgQR` and `img₀` as the scratch blocks are
  allocated (`readerOf_snoc`), then `img₂` after `initSlot0` and `img₃`
  after `linkZero`, each changing one object's image
  (`readerOf_swap`).
- **Non-vacuity**: the trace's prefixes are its own spines
  (`GRunS.SeqOn.append_iff`); at the adoption's cut (3) the state pair
  `[t, t]` and at the readoption's (18) the pair `[t, rem]`, past the
  loop body, are tracked holders, and `GcdCharged.holder_pos` charges
  their slots (`holder₃`, `holder₁₈`).
- **Not covered here**: the Newton division's full trace is
  `tests/LeanObjectModelTests/GcdNewtonWitness.lean`'s. The grammar tests (`tests/LeanObjectModelTests/GcdGrammar.lean`)
  exercise the finishes only in part: each label and its mapping to its
  finish (`.fallback`'s to the basecase division), the skeletons'
  acceptance of `.down` and `.up` and rejection of the other choices
  (`.fallback` among them), and the drop order of `.down` and `.up`; no
  test has a skeleton accept `.fallback`. Only the
  persistent reading is built; `GcdTraceOn.embed` (with `Laid` and
  `TokensOK`) and `GcdTraceOn.sign` are not applied.
-/

namespace LeanObjectModelTests.GcdWitness

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf Check globalCount_of_check mem_of_lookup)
open LeanObjectModelTests.GcdProv (t tObj gA hP pairTT l₁ V₀ sN s₀ entry₀ disc Q hf
  tObj_extent inc_t inv₁ inv₂ retain_env retain_own adopt_own adopt_alloc s₃ V₃ raw₃)

open LeanObjectModelTests.DecWitness (heldOf_cons_ne heldOf_cons_self heldOf_not_mem)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Generic lemmas -/

/-- A block appended to an image list leaves the reader outside it. -/
theorem readerOf_snoc (l : List (Nat × Obj)) (p : Nat) (o : Obj) (hwf : o.WF) :
    WritesOnly (readerOf l) (readerOf (l ++ [(p, o)])) p o.extent := by
  intro x hx
  have hle := Obj.encode_length_le hwf
  simp only [readerOf, List.find?_append]
  cases h : l.find? (fun q => decide (q.1 ≤ x ∧ x < q.1 + q.2.encode.length)) with
  | some q => rfl
  | none =>
    have : ¬ (p ≤ x ∧ x < p + o.encode.length) := by omega
    simp [List.find?, this]

/-- One object of an image list replaced by another of the same encoded
length, the two encodings agreeing outside `[off, off + n)`: the reader
changes only there. -/
theorem readerOf_swap (pre post : List (Nat × Obj)) (p : Nat) (o o' : Obj) (off n : Nat)
    (hlen : o'.encode.length = o.encode.length)
    (hag : ∀ i, (i < off ∨ off + n ≤ i) → o'.encode[i]? = o.encode[i]?) :
    WritesOnly (readerOf (pre ++ (p, o) :: post)) (readerOf (pre ++ (p, o') :: post)) (p + off) n := by
  intro x hx
  simp only [readerOf, List.find?_append, List.find?_cons, hlen]
  cases pre.find? (fun q => decide (q.1 ≤ x ∧ x < q.1 + q.2.encode.length)) with
  | some q => rfl
  | none =>
    by_cases hc : p ≤ x ∧ x < p + o.encode.length
    · rw [show decide (p ≤ x ∧ x < p + o.encode.length) = true from decide_eq_true hc]
      exact hag (x - p) (by omega)
    · rw [show decide (p ≤ x ∧ x < p + o.encode.length) = false from decide_eq_false hc]

/-- The view of a heap list after an object's publication. -/
theorem publish_ofList (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (p : Nat) (o : Obj) :
    (AllocView.mk (.ofList l) P B).publish p o =
      ⟨.ofList ((p, o) :: l), P.erase (p, o.extent), (p, o.extent) :: B⟩ := by
  unfold AllocView.publish
  congr 1
  funext a
  by_cases h : a = p
  · subst h; simp [LeanHeap.ofList, List.lookup]
  · simp [LeanHeap.ofList, List.lookup, h, beq_false_of_ne h]

/-- The heap of a list without `p`: the list's heap erased at `p`. -/
theorem erase_ofList (l : List (Nat × Obj)) (p : Nat) :
    (LeanHeap.ofList l).erase p = .ofList (l.filter fun q => q.1 != p) := by
  funext a
  induction l with
  | nil => simp [LeanHeap.erase, LeanHeap.ofList, List.lookup]
  | cons y l ih =>
    obtain ⟨b, v⟩ := y
    simp only [LeanHeap.erase, LeanHeap.ofList] at ih ⊢
    by_cases hb : b = p
    · subst hb
      simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
      rw [← ih]
      by_cases h : a = b
      · simp [h]
      · simp [h, List.lookup, beq_false_of_ne h]
    · simp only [bne_iff_ne, ne_eq, hb, not_false_eq_true, List.filter_cons_of_pos]
      rw [List.lookup, List.lookup, ← ih]
      by_cases h : a = b
      · subst h; simp [hb]
      · simp [beq_false_of_ne h]

/-- The view of a heap list after an object's retirement. -/
theorem retire_ofList (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (p n : Nat) :
    (AllocView.mk (.ofList l) P B).retire p n =
      ⟨.ofList (l.filter fun q => q.1 != p), (p, n) :: P, B.filter fun b => b.1 ≠ p⟩ := by
  unfold AllocView.retire
  rw [erase_ofList]

/-- The tokens of the call's run states: its raw blocks. -/
theorem mineTok_raw {tok : Nat × Nat → Prop} {raw raw' : List (Nat × Nat)}
    (h : ∀ b, tok b ↔ b ∈ raw) :
    (fun b => (tok b ∨ b ∉ raw ++ []) ∧ b ∈ raw' ++ []) = (· ∈ raw') := by
  funext b
  apply propext
  simp only [List.append_nil]
  constructor
  · exact fun h' => h'.2
  · intro hb
    refine ⟨?_, hb⟩
    by_cases hm : b ∈ raw
    · exact .inl ((h b).2 hm)
    · exact .inr hm

/-! ## The objects -/

/-- The scalar-array header of a fresh one-byte-element array. -/
def hS (rc : Int) : ObjHdr := ⟨rc, objectCsSz, 1, Layout.tagScalarArray⟩

/-- The quotient `1`, a fresh one-limb `ByteArray` of capacity 9. The
capacity is fixed by the dividend's size alone: `divModBasecase`'s one-limb
divisor case calls `divModSmall` (`Init/Data/Nat/Big/Div.lean:207` at the
pinned toolchain), which starts its quotient as `zeros a.usize`
(`Init/Data/Nat/Big/Basic.lean:571`), and `zeros k` is
`ByteArray.replicate (k * 8 + 1) 0` shrunk to `k * 8` bytes (`Basic.lean:159`).
The runtime's `lean_byte_array_replicate` allocates capacity equal to its
size (`lean_alloc_sarray(1, sz, sz)`, `src/runtime/object.cpp:2319-2322`), and
`lean_byte_array_shrink` lowers an exclusive array's size in place
(`lean_sarray_ensure_exclusive`, then `lean_sarray_set_size`,
`lean.h:1368-1373`). The array `zeros` shrinks is replicate's fresh result,
so it is exclusive, `lean_sarray_ensure_exclusive` does not copy it, and the
capacity is kept; the digit write and `normalize` (a shrink) keep it too. So with a one-limb
dividend the capacity is 9. -/
def qObj : Obj := (hS 1, .sarray 9 (bigNatBytes 1))
/-- The remainder `0`: no limb, capacity 9. The basecase boxes the
remainder digit with `ofUInt64` (`Div.lean:208`), which starts from `zeros 1`
(`Basic.lean:587`), capacity 9 whatever the inputs; `normalize` shrinks the
zero digit away in place. -/
def rObj : Obj := (hS 1, .sarray 9 (bigNatBytes 0))
/-- The remainder's image after `linkZero`: its header's low 48 bits
(the count and `m_cs_sz`) cleared. -/
def rZ : Obj := (hS 0, .sarray 9 (bigNatBytes 0))
/-- The division's result pair `[quot, rem]`. -/
def resObj : Obj := (hP, .ctor [0x1100, 0x1200] [])
/-- The new state `[t, rem]`, slot 0 the divisor. -/
def pairTR : Obj := (hP, .ctor [t, 0x1200] [])

theorem qObj_extent : qObj.extent = 33 := by decide
theorem rObj_extent : rObj.extent = 33 := by decide
theorem resObj_extent : resObj.extent = 24 := by decide

/-! ## The images

What each block holds in the bytes, in the order the reader looks. -/

/-- The quotient's, the remainder's and the result's blocks after their
allocations. -/
def scr : List (Nat × Obj) := [(0x1100, qObj), (0x1200, rObj), (0x1300, resObj)]
def img₀ : List (Nat × Obj) := l₁ ++ scr
/-- After `initSlot0`: the result's block holds `[t, rem]`. -/
def img₂ : List (Nat × Obj) := l₁ ++ [(0x1100, qObj), (0x1200, rObj), (0x1300, pairTR)]
/-- After `linkZero`: the zero's header word linked. -/
def img₃ : List (Nat × Obj) := l₁ ++ [(0x1100, qObj), (0x1200, rZ), (0x1300, pairTR)]

theorem img₀_ok : HeapListOK A img₀ := by decide
theorem img₂_ok : HeapListOK A img₂ := by decide
theorem img₀_nd : (img₀.map (·.1)).Nodup := by decide
theorem img₂_nd : (img₂.map (·.1)).Nodup := by decide

/-- An object of a checked image is encoded where it stands. -/
theorem objAt_img {img : List (Nat × Obj)} (hnd : (img.map (·.1)).Nodup) (hl : HeapListOK A img)
    {q : Nat × Obj} (hq : q ∈ img) : ObjAt A (readerOf img) q.1 q.2 := by
  obtain ⟨hok, hwf, hen⟩ := hl.1 q hq
  exact .of_encode hok hwf hen (readerOf_bytesAt hnd (fun r hr => (hl.1 r hr).2.1) hl.2.2 hq)

/-! ## The states

The generic state `rsH l P B img raw m h`: the live objects `l`, pending
blocks `P`, blocks `B`, the reader `readerOf img`, the raw blocks `raw`
(the call's tokens), the call holding `m` and the threads together `h`;
no ledger entry, deletion, mark or pending operation. Holdings are
`heldB base os`: the counts `base` of the distinguished objects (the
operands) and one reference to each of `os`.

This trace's states are `rs l P B img raw mt os`: the call holding `mt`
references to `t` and one to each of `os`, the caller one more to `t`. -/

def gsH (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (img : List (Nat × Obj))
    (raw : List (Nat × Nat)) (h : Nat → Nat) : GState :=
  ⟨⟨.ofList l, P, B⟩, readerOf img, h, [], [], [], raw, [], [], []⟩

def rsH (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (img : List (Nat × Obj))
    (raw : List (Nat × Nat)) (m h : Nat → Nat) : RunState :=
  ⟨gsH l P B img raw h, m, (· ∈ raw), fun _ => False⟩

/-- Holdings as a first-match lookup (`heldOf`): an entry of `base`
shadows a later one at the same address, and a repeated address of `os`
still counts once, so aliased entries must be combined by the caller. -/
def heldB (base : List (Nat × Nat)) (os : List Nat) : Nat → Nat :=
  heldOf (base ++ os.map fun q => (q, 1))

abbrev heldL (n : Nat) (os : List Nat) : Nat → Nat := heldB [(t, n)] os

abbrev gs (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (img : List (Nat × Obj))
    (raw : List (Nat × Nat)) (mt : Nat) (os : List Nat) : GState :=
  gsH l P B img raw (heldL (mt + 1) os)

abbrev rs (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (img : List (Nat × Obj))
    (raw : List (Nat × Nat)) (mt : Nat) (os : List Nat) : RunState :=
  rsH l P B img raw (heldL mt os) (heldL (mt + 1) os)

theorem heldOf_os {os : List Nat} {q : Nat} (hq : q ∈ os) :
    heldOf (os.map fun q => (q, 1)) q = 1 := by
  induction os with
  | nil => cases hq
  | cons y os ih =>
    by_cases e : q = y
    · subst e; exact heldOf_cons_self
    · simp only [List.map_cons]
      rw [heldOf_cons_ne e]
      exact ih (by simpa [e] using hq)

theorem heldOf_append_out {bs L : List (Nat × Nat)} {q : Nat} (hb : q ∉ bs.map (·.1)) :
    heldOf (bs ++ L) q = heldOf L q := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨p, v⟩ := b
    simp only [List.map_cons, List.mem_cons, not_or] at hb
    rw [List.cons_append, heldOf_cons_ne hb.1]
    exact ih hb.2

theorem heldB_head {a n : Nat} {bs : List (Nat × Nat)} {os : List Nat} :
    heldB ((a, n) :: bs) os a = n := heldOf_cons_self

theorem heldB_ne {a n m q : Nat} {bs : List (Nat × Nat)} {os : List Nat} (h : q ≠ a) :
    heldB ((a, n) :: bs) os q = heldB ((a, m) :: bs) os q := by
  simp only [heldB, List.cons_append]
  rw [heldOf_cons_ne h, heldOf_cons_ne h]

theorem heldB_os {bs : List (Nat × Nat)} {os : List Nat} {q : Nat} (hb : q ∉ bs.map (·.1))
    (hq : q ∈ os) : heldB bs os q = 1 := by
  unfold heldB
  rw [heldOf_append_out hb]
  exact heldOf_os hq

theorem heldB_out {bs : List (Nat × Nat)} {os : List Nat} {q : Nat} (hb : q ∉ bs.map (·.1))
    (hq : q ∉ os) : heldB bs os q = 0 := by
  unfold heldB
  rw [heldOf_append_out hb]
  exact heldOf_not_mem (by simpa using hq)

/-- The holdings after a step, from the holdings at each named address:
both sides vanish off `S`. -/
theorem heldB_ext {f : Nat → Nat} {bs : List (Nat × Nat)} {os : List Nat} (S : List Nat)
    (hS : ∀ q ∈ S, f q = heldB bs os q) (hout : ∀ q, q ∉ S → f q = 0)
    (hsup : (∀ b ∈ bs, b.1 ∈ S) ∧ ∀ q ∈ os, q ∈ S) : heldB bs os = f := by
  funext q
  by_cases h : q ∈ S
  · exact (hS q h).symm
  · rw [hout q h]
    refine heldB_out (fun hm => ?_) (fun hm => h (hsup.2 q hm))
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h (e ▸ hsup.1 b hb)

/-- A retain of the head operand. -/
theorem heldB_inc (a n : Nat) (bs : List (Nat × Nat)) (os : List Nat) :
    heldB ((a, n + 1) :: bs) os = fun q => heldB ((a, n) :: bs) os q + single a q - 0 := by
  funext q
  by_cases h : q = a
  · subst h; rw [heldB_head, heldB_head, single_self]; omega
  · rw [heldB_ne (n := n + 1) (m := n) h, single_ne h]; omega

/-- A drop of the head operand. -/
theorem heldB_dec (a n : Nat) (bs : List (Nat × Nat)) (os : List Nat) :
    heldB ((a, n) :: bs) os = fun q => heldB ((a, n + 1) :: bs) os q + 0 - single a q := by
  funext q
  by_cases h : q = a
  · subst h; rw [heldB_head, heldB_head, single_self]; omega
  · rw [heldB_ne (n := n) (m := n + 1) h, single_ne h]; omega

/-- Two distinct operands' entries commute (to bring one to the head). -/
theorem heldB_swap {a b n m : Nat} {bs : List (Nat × Nat)} {os : List Nat} (h : a ≠ b) :
    heldB ((a, n) :: (b, m) :: bs) os = heldB ((b, m) :: (a, n) :: bs) os := by
  funext q
  simp only [heldB, List.cons_append]
  by_cases ea : q = a
  · subst ea; rw [heldOf_cons_self, heldOf_cons_ne h, heldOf_cons_self]
  · by_cases eb : q = b
    · subst eb; rw [heldOf_cons_self, heldOf_cons_ne (Ne.symm h), heldOf_cons_self]
    · rw [heldOf_cons_ne ea, heldOf_cons_ne eb, heldOf_cons_ne eb, heldOf_cons_ne ea]

/-! This trace's holdings: `heldB` at the one operand `t`. -/

theorem heldL_t {n : Nat} {os : List Nat} : heldL n os t = n := heldB_head

theorem heldL_os {n : Nat} {os : List Nat} {q : Nat} (h : q ≠ t) (hq : q ∈ os) :
    heldL n os q = 1 :=
  heldB_os (by simpa using h) hq

theorem heldL_out {n : Nat} {os : List Nat} {q : Nat} (h : q ≠ t) (hq : q ∉ os) :
    heldL n os q = 0 :=
  heldB_out (by simpa using h) hq

/-! ## Views consistent with their bytes -/

/-- What a view of the list `l` with pending blocks `P` and blocks `B`
asks, as a decidable check. -/
def ViewCheck (l : List (Nat × Obj)) (P B : List (Nat × Nat)) : Prop :=
  P.Nodup ∧
  (∀ b ∈ P, 0 < b.2 ∧ ObjAddrOK A b.1 b.2 ∧
    (∀ q ∈ l, b.1 + b.2 ≤ q.1 ∨ q.1 + q.2.extent ≤ b.1) ∧
    ∀ c ∈ P, c ≠ b → b.1 + b.2 ≤ c.1 ∨ c.1 + c.2 ≤ b.1) ∧
  (B.map (·.1)).Nodup ∧
  ∀ b ∈ B, ((l.lookup b.1).any fun o => decide (o.extent ≤ b.2)) = true ∧
    (∀ q ∈ l, q.1 ≠ b.1 → b.1 + b.2 ≤ q.1 ∨ q.1 + q.2.extent ≤ b.1) ∧
    (∀ q ∈ P, b.1 + b.2 ≤ q.1 ∨ q.1 + q.2 ≤ b.1) ∧ ObjAddrOK A b.1 b.2

instance (l : List (Nat × Obj)) (P B : List (Nat × Nat)) : Decidable (ViewCheck l P B) := by
  unfold ViewCheck; infer_instance

/-- **A checked view is consistent with the reader of a checked image
holding its objects.** -/
theorem wf_of (l img : List (Nat × Obj)) (P B : List (Nat × Nat)) (hnd : (l.map (·.1)).Nodup)
    (hl : HeapListOK A l) (hind : (img.map (·.1)).Nodup) (himg : HeapListOK A img)
    (hsub : ∀ p ∈ l, p ∈ img) (hv : ViewCheck l P B) :
    (AllocView.mk (.ofList l) P B).WF A (readerOf img) := by
  obtain ⟨hPn, hP, hBn, hB⟩ := hv
  have hlk : ∀ {a o}, LeanHeap.ofList l a = some o → (a, o) ∈ l := fun h => (lookup_eq_some_iff hnd).1 h
  refine ⟨(encodes_ofList_iff hnd _).mpr ⟨fun p hp => objAt_img hind himg (hsub p hp), hl.2.1, hl.2.2⟩,
    hPn, fun b hb => ?_, hBn, fun b hb => ?_, himg.readerOf_within⟩
  · obtain ⟨h0, hok, hap, hpp⟩ := hP b hb
    exact ⟨h0, hok, fun a o h => hap (a, o) (hlk h), hpp⟩
  · obtain ⟨hex, hap, hpp, hok⟩ := hB b hb
    refine ⟨?_, fun c oc hc hne => hap (c, oc) (hlk hc) hne, hpp, hok⟩
    cases h : l.lookup b.1 with
    | none => rw [h] at hex; cases hex
    | some o =>
      rw [h] at hex
      exact ⟨o, h, by simpa using hex⟩

/-! ## Count words at 0

A persistent object's (count 0) count word: read, never written. Stated
for any address `a` and object `o` at count 0; `t`'s are instances. -/

/-- The count word of an object at count 0, in the reader of a checked
image holding it. -/
theorem rcBytes_img {img : List (Nat × Obj)} {a : Nat} {o : Obj} (hind : (img.map (·.1)).Nodup)
    (himg : HeapListOK A img) (ha : (a, o) ∈ img) (hrc : o.1.rc = 0) :
    BytesAt (readerOf img) a (rcBytes 0) := by
  have h := (objAt_img (q := (a, o)) hind himg ha).rcBytes
  rw [hrc] at h
  exact h

/-- An object at count 0 can be read and is never written
(`decRef 0 = some 0`). -/
theorem countWord0 {V : AllocView} {rd : ByteReader} {a : Nat} {o : Obj} (hV : V.heap a = some o)
    (hrc : o.1.rc = 0) (hok : ObjAddrOK A a Layout.hdrSize) (hext : Layout.hdrSize ≤ o.extent)
    (hb : BytesAt rd a (rcBytes 0)) : CountWordAt A V rd a :=
  ⟨o, hV, hok, by rw [hrc]; unfold RcRange; decide, by rw [hrc]; exact hb, hext,
    fun h => absurd (by rw [hrc]; decide) h⟩

/-- A count update leaving 0 at 0 of an object at count 0 changes
nothing. -/
theorem rcUpdate0 {V : AllocView} {rd : ByteReader} {a : Nat} {o : Obj} (hV : V.heap a = some o)
    (hrc : o.1.rc = 0) (hb : BytesAt rd a (rcBytes 0)) {f : Int → Int} (hf : f 0 = 0) :
    RcUpdate f a V rd V rd := by
  refine ⟨o, hV, ?_, fun _ _ => rfl, by rw [hrc, hf]; exact hb⟩
  rw [hrc, hf]
  cases V with
  | mk H P B =>
    congr 1
    funext c
    by_cases h : c = a
    · rw [h]
      simp only [LeanHeap.setRc, ↓reduceIte]
      rw [show H a = some o from hV]
      obtain ⟨⟨rc, cs, other, tag⟩, body⟩ := o
      simp only at hrc
      subst hrc
      rfl
    · simp [LeanHeap.setRc, h]

/-- **`lean_inc_ref` of an object at count 0 is a whole primitive**, the
reader holding its count word. -/
theorem inc_env0 {l : List (Nat × Obj)} {P B raw : List (Nat × Nat)} {img : List (Nat × Obj)}
    {h h' : Nat → Nat} {a : Nat} {o : Obj} (hT : LeanHeap.ofList l a = some o) (hrc : o.1.rc = 0)
    (hok : ObjAddrOK A a Layout.hdrSize) (hext : Layout.hdrSize ≤ o.extent)
    (hb : BytesAt (readerOf img) a (rcBytes 0)) (hm : h' = fun q => h q + single a q - 0)
    (hinv : (gsH l P B img raw h').Inv) :
    EnvPrimX A (fun _ => 0) (single a) (gsH l P B img raw h) (gsH l P B img raw h') := by
  obtain ⟨⟨rc, cs, other, tag⟩, body⟩ := o
  simp only at hrc
  subst hrc
  have hu : IncRefN a 1 (gsH l P B img raw h).V (gsH l P B img raw h).rd
      (.ok ((gsH l P B img raw h').V, (gsH l P B img raw h').rd)) := by
    show RcUpdate (fun rc => incRefN rc 1) a _ _ _ _
    exact rcUpdate0 hT rfl hb (by decide)
  exact ⟨.incRefN (n := 1) (o := (⟨0, cs, other, tag⟩, body)) List.not_mem_nil hT
      (by unfold RcRange; dsimp only; decide) (countWord0 hT rfl hok hext hb)
      (fun o' ho' hne => by
        change LeanHeap.ofList l a = some o' at ho'
        rw [hT] at ho'; cases ho'; exact (hne (by dsimp only; decide)).elim)
      (by decide) (.inr (by dsimp only; decide)) hu,
    hm, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-- **`lean_dec_ref` of an object at count 0 is a whole primitive**, not
writing. -/
theorem dec_env0 {l : List (Nat × Obj)} {P B raw : List (Nat × Nat)} {img : List (Nat × Obj)}
    {h h' : Nat → Nat} {a : Nat} {o : Obj} (hT : LeanHeap.ofList l a = some o) (hrc : o.1.rc = 0)
    (hok : ObjAddrOK A a Layout.hdrSize) (hext : Layout.hdrSize ≤ o.extent)
    (hb : BytesAt (readerOf img) a (rcBytes 0)) (hpos : 1 ≤ h a)
    (hm : h' = fun q => h q + 0 - single a q) (hinv : (gsH l P B img raw h').Inv) :
    EnvPrimX A (single a) (fun _ => 0) (gsH l P B img raw h) (gsH l P B img raw h') := by
  obtain ⟨⟨rc, cs, other, tag⟩, body⟩ := o
  simp only at hrc
  subst hrc
  exact ⟨.decRefLive (s := gsH l P B img raw h) (o := (⟨0, cs, other, tag⟩, body)) (rc' := 0) hpos hT
      (by dsimp only; decide) (countWord0 hT rfl hok hext hb)
      ⟨_, 0, hT, by dsimp only; decide, rcUpdate0 hT rfl hb rfl⟩,
    hm, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-! `t`'s count word, at 0. -/

theorem t_rcBytes {img : List (Nat × Obj)} (hind : (img.map (·.1)).Nodup) (himg : HeapListOK A img)
    (ht : (t, tObj) ∈ img) : BytesAt (readerOf img) t (rcBytes 0) :=
  rcBytes_img hind himg ht rfl

/-- `rcUpdate0` at `t`. -/
theorem t_rcUpdate {V : AllocView} {rd : ByteReader} (hV : V.heap t = some tObj)
    (hb : BytesAt rd t (rcBytes 0)) {f : Int → Int} (hf : f 0 = 0) : RcUpdate f t V rd V rd :=
  rcUpdate0 hV rfl hb hf

/-! ## The word -/

/-- The word: `GcdProv`'s, but the quotient's drop frees it (a fresh
object at count 1). -/
def word : List GcdAct :=
  [.inc .refA .skip, .inc .refB .skip, .adoptState, .retireState, .freeState, .inc .divY .skip,
    .dec .divY .whole, .dec .divX .whole, .bindRes, .retireRes, .dec .quot .free, .initSlot0,
    .readopt, .inc .st0 .skip, .retireFinal, .dec .fin0 .whole, .retireZero, .linkZero,
    .freeFinal, .freeZero]

/-- **The skeleton**, in the kernel. -/
theorem skel : gcdSkel 3 (2 ^ 63) (2 ^ 63) [] =
    ([.retainOp .opA, .retainOp .opB, .adoptState, .retireState, .freeState, .retainDiv .opB,
      .dropDivisor .opB .small, .dropDividend .opA .small, .publishScratch, .retireResult,
      .dropQuot, .initSlot0, .readoptResult, .retainResult .opB, .retireFinal, .dropFinal0 .opB,
      .retireZero, .linkZero, .freeFinal, .freeZero], .done) := by
  decide +kernel

theorem expands : GcdExpands (2 ^ 63) (2 ^ 63) [] word :=
  ⟨3, _, skel, .cons (.retainA .skip) <| .cons (.retainB .skip) <| .cons .adoptState <|
    .cons .retireState <| .cons .freeState <| .cons (.retainDiv .skip) <|
    .cons (.dropDivisor .whole) <| .cons (.dropDividend .whole) <| .cons .publishScratch <|
    .cons .retireResult <| .cons (.dropQuot .free) <| .cons .initSlot0 <| .cons .readoptResult <|
    .cons (.retainResult .skip) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
    .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil⟩

/-! ## The trace's states

`S k` is the state after the trace's `k`-th step; the first three are
`GcdProv`'s (`sN 1`, `sN 2` and the adoption's `s₃`, here `S3`). -/

abbrev lT : List (Nat × Obj) := [(t, tObj)]
abbrev bT : List (Nat × Nat) := [(t, 32)]
abbrev bq : Nat × Nat := (0x1100, 33)
abbrev br : Nat × Nat := (0x1200, 33)
abbrev bs : Nat × Nat := (0x1300, 24)
abbrev b0 : Nat × Nat := (0x1000, 24)

/-- The images during the allocations. -/
def imgQ : List (Nat × Obj) := l₁ ++ [(0x1100, qObj)]
def imgQR : List (Nat × Obj) := imgQ ++ [(0x1200, rObj)]

/-- After the state's adoption (`GcdProv`'s `s₃`). -/
def S3 : RunState := rs ((0x1000, pairTT) :: lT) [] (b0 :: bT) l₁ [] 0 [0x1000]
/-- The state retired, its slots the call's. -/
def S4 : RunState := rs lT [b0] bT l₁ [b0] 2 []
/-- Its block freed. -/
def S5 : RunState := rs lT [] bT l₁ [] 2 []
/-- The divisor retained, dropped; the dividend dropped. -/
def S6 : RunState := rs lT [] bT l₁ [] 3 []
def S7 : RunState := rs lT [] bT l₁ [] 2 []
def S8 : RunState := rs lT [] bT l₁ [] 1 []
/-- The three scratch blocks allocated. -/
def S9 : RunState := rs lT [bq] bT imgQ [bq] 1 []
def S10 : RunState := rs lT [br, bq] bT imgQR [br, bq] 1 []
def S11 : RunState := rs lT [bs, br, bq] bT img₀ [bs, br, bq] 1 []
/-- The quotient, the remainder and the result pair adopted. -/
def lQ : List (Nat × Obj) := (0x1100, qObj) :: lT
def lQR : List (Nat × Obj) := (0x1200, rObj) :: lQ
def S12 : RunState := rs lQ [bs, br] (bq :: bT) img₀ [bs, br] 1 [0x1100]
def S13 : RunState := rs lQR [bs] (br :: bq :: bT) img₀ [bs] 1 [0x1200, 0x1100]
def S14 : RunState := rs ((0x1300, resObj) :: lQR) [] (bs :: br :: bq :: bT) img₀ [] 1 [0x1300]
/-- The result retired, its quotient and remainder the call's. -/
def S15 : RunState := rs lQR [bs] (br :: bq :: bT) img₀ [bs] 1 [0x1100, 0x1200]
/-- The quotient freed. -/
def lR : List (Nat × Obj) := (0x1200, rObj) :: lT
def S16 : RunState := rs lR [bs] (br :: bT) img₀ [bs] 1 [0x1200]
/-- Slot 0 written with the divisor. -/
def S17 : RunState := rs lR [bs] (br :: bT) img₂ [bs] 1 [0x1200]
/-- The new state `[t, rem]` adopted. -/
def S18 : RunState := rs ((0x1300, pairTR) :: lR) [] (bs :: br :: bT) img₂ [] 0 [0x1300]
/-- The result reserved. -/
def S19 : RunState := rs ((0x1300, pairTR) :: lR) [] (bs :: br :: bT) img₂ [] 1 [0x1300]
/-- The final state retired. -/
def S20 : RunState := rs lR [bs] (br :: bT) img₂ [bs] 2 [0x1200]
/-- Its slot 0 dropped. -/
def S21 : RunState := rs lR [bs] (br :: bT) img₂ [bs] 1 [0x1200]
/-- The zero retired, linked. -/
def S22 : RunState := rs lT [br, bs] bT img₂ [br, bs] 1 []
def S23 : RunState := rs lT [br, bs] bT img₃ [br, bs] 1 []
/-- The pair's block freed, then the zero's. -/
def S24 : RunState := rs lT [br] bT img₃ [br] 1 []
def S25 : RunState := rs lT [] bT img₃ [] 1 []

/-! ## The cursors -/

/-- At the cut before the word's `k`-th action, nothing bound. -/
def cz (k : Nat) : GcdCursor := GcdCursor.start (word.drop k)

def c0 : GcdCursor := cz 0
def c1 : GcdCursor := { cz 1 with ra := some t }
def c2 : GcdCursor := { cz 2 with ra := some t, rb := some t }
def c3 : GcdCursor := { cz 3 with st := some (.live 0x1000 t t) }
def c4 : GcdCursor :=
  { cz 4 with st := some (.retired 0x1000 24), x := some t, y := some t, vals := some (2 ^ 63, 2 ^ 63) }
def c5 : GcdCursor := { cz 5 with x := some t, y := some t, vals := some (2 ^ 63, 2 ^ 63) }
def c6 : GcdCursor := { c5 with rest := word.drop 6 }
def c7 : GcdCursor := { c5 with rest := word.drop 7 }
/-- From the dividend's drop through the private edges. -/
def c8 : GcdCursor := { cz 8 with y := some t, vals := some (2 ^ 63, 2 ^ 63) }
/-- The `bindRes` annotation's binding, at the same cut. -/
def c8r : GcdCursor := { c8 with res := some (.live 0x1300 0x1100 0x1200) }
def c15 : GcdCursor :=
  { cz 10 with y := some t, vals := some (2 ^ 63, 2 ^ 63), res := some (.retired 0x1300 24),
               quot := some 0x1100, rem := some 0x1200 }
def c16 : GcdCursor :=
  { cz 11 with y := some t, vals := some (2 ^ 63, 2 ^ 63), res := some (.retired 0x1300 24),
               rem := some 0x1200 }
def c17 : GcdCursor := { c16 with rest := word.drop 12 }
def c18 : GcdCursor := { cz 13 with st := some (.live 0x1300 t 0x1200) }
def c19 : GcdCursor := { cz 14 with st := some (.live 0x1300 t 0x1200), resv := some t }
def c20 : GcdCursor :=
  { cz 15 with st := some (.retired 0x1300 24), fin0 := some t, zero := some (.live 0x1200),
               resv := some t }
def c21 : GcdCursor := { cz 16 with st := some (.retired 0x1300 24), zero := some (.live 0x1200), resv := some t }
def c22 : GcdCursor :=
  { cz 17 with st := some (.retired 0x1300 24), zero := some (.retired 0x1200 33), resv := some t }
def c23 : GcdCursor := { c22 with rest := word.drop 18 }
def c24 : GcdCursor := { cz 19 with zero := some (.retired 0x1200 33), resv := some t }
def c25 : GcdCursor := { cz 20 with resv := some t }

theorem c25_final : c25 = GcdCursor.final (some t) := rfl

/-! ## The edges' common parts -/

section Edges

variable {l l' : List (Nat × Obj)} {P P' B B' raw raw' : List (Nat × Nat)}
  {img img' : List (Nat × Obj)} {mt mt' : Nat} {os os' : List Nat}

/-- No writer of the call's: nothing is pending. -/
theorem noWE {m m₂ h h₂ : Nat → Nat} (tid : Nat) (W : List Nat) :
    ¬ WriterEdge tid W (rsH l P B img raw m h) (rsH l' P' B' img' raw' m₂ h₂) := by
  intro h
  rcases h with h | ⟨h, -⟩ <;> exact h rfl

/-- The protected objects (`Q₀`) a step leaves when at a positive count,
stated on heap lists. -/
theorem stQH {Q₀ : Nat → Prop} {h h₂ : Nat → Nat}
    (hQ : ∀ x o, Q₀ x → LeanHeap.ofList l x = some o → 0 < o.1.rc →
      LeanHeap.ofList l' x = LeanHeap.ofList l x) :
    ∀ x o, Q₀ x → (gsH l P B img raw h).V.heap x = some o → 0 < o.1.rc →
      (gsH l' P' B' img' raw' h₂).V.heap x = (gsH l P B img raw h).V.heap x :=
  hQ

/-- Protected objects all at count 0 are left vacuously. -/
theorem stQ_zero {Q₀ : Nat → Prop}
    (hQ : ∀ x o, Q₀ x → LeanHeap.ofList l x = some o → o.1.rc = 0) :
    ∀ x o, Q₀ x → LeanHeap.ofList l x = some o → 0 < o.1.rc →
      LeanHeap.ofList l' x = LeanHeap.ofList l x := by
  intro x o hx ho hpos
  rw [hQ x o hx ho] at hpos
  exact absurd hpos (by decide)

/-- `t` at count 0 is this trace's only protected object. -/
theorem stQ_t (hT : LeanHeap.ofList l t = some tObj) :
    ∀ x o, Q x → LeanHeap.ofList l x = some o → 0 < o.1.rc →
      LeanHeap.ofList l' x = LeanHeap.ofList l x :=
  stQ_zero fun x o hx ho => by
    have hx : x = t := hx
    subst hx
    rw [hT] at ho; cases ho; rfl

/-- **An allocator step between generic states is an own edge**
(`OwnStepS.alloc`): the tokens the raw blocks, the new objects encoded
and padded, the protected objects left. -/
theorem own_allocH {Q₀ Q' : Nat → Prop} {tid : Nat} {hf₀ : Nat → Nat} {m m₂ h h₂ c p : Nat → Nat}
    (W : List Nat) (Ψ : RetPolicy)
    (step : AllocStep A c p (gsH l P B img raw h) (gsH l' P' B' img' raw' h₂))
    (hc : ∀ q, c q ≤ m q) (hm : m₂ = fun q => m q + p q - c q)
    (reads : ∀ x o, LeanHeap.ofList l x = none → LeanHeap.ofList l' x = some o →
      ObjAt A (readerOf img') x o ∧ ZeroPadded (readerOf img') x o)
    (hQ : ∀ x o, Q₀ x → LeanHeap.ofList l x = some o → 0 < o.1.rc →
      LeanHeap.ofList l' x = LeanHeap.ofList l x) :
    OwnE_R A Ψ Q₀ Q' tid hf₀ W .idle c p (rsH l P B img raw m h) (rsH l' P' B' img' raw' m₂ h₂) .idle :=
  .inl ⟨rfl, rfl, .alloc step hc hm
    (fun _ hb hn => absurd ((List.mem_append.1 hb).resolve_right List.not_mem_nil) hn)
    (mineTok_raw (fun _ => Iff.rfl)).symm rfl
    (fun x o h0 h1 => .inl (reads x o h0 h1)) (stQH hQ) rfl (GState.callIdle_nil rfl) rfl⟩

/-- **A whole primitive between generic states is an own edge**
(`OwnStepS.prim`). -/
theorem own_primH {Q₀ Q' : Nat → Prop} {tid : Nat} {hf₀ : Nat → Nat} {m m₂ h h₂ c p : Nat → Nat}
    (W : List Nat) (Ψ : RetPolicy)
    (step : EnvPrimX A c p (gsH l P B img raw h) (gsH l' P' B' img' raw h₂))
    (hc : ∀ q, c q ≤ m q) (hm : m₂ = fun q => m q + p q - c q)
    (access : ∀ x, (LeanHeap.ofList l' x ≠ LeanHeap.ofList l x ∨ 0 < p x) →
      LeanHeap.ofList l x = none ∨ CallAccessible hf₀ (rsH l P B img raw m h) x)
    (hQ : ∀ x o, Q₀ x → LeanHeap.ofList l x = some o → 0 < o.1.rc →
      LeanHeap.ofList l' x = LeanHeap.ofList l x) :
    OwnE_R A Ψ Q₀ Q' tid hf₀ W .idle c p (rsH l P B img raw m h) (rsH l' P' B' img' raw m₂ h₂) .idle :=
  .inl ⟨rfl, rfl, .prim step (stQH hQ) hc hm access rfl rfl (GState.callIdle_nil rfl)⟩

/-- `own_allocH` at this trace's states. -/
theorem own_alloc {c p : Nat → Nat} (W : List Nat) (Ψ : RetPolicy)
    (step : AllocStep A c p (gs l P B img raw mt os) (gs l' P' B' img' raw' mt' os'))
    (hc : ∀ q, c q ≤ heldL mt os q)
    (hm : heldL mt' os' = fun q => heldL mt os q + p q - c q)
    (reads : ∀ x o, LeanHeap.ofList l x = none → LeanHeap.ofList l' x = some o →
      ObjAt A (readerOf img') x o ∧ ZeroPadded (readerOf img') x o)
    (hT : LeanHeap.ofList l t = some tObj) :
    OwnE_R A Ψ Q Q 0 hf W .idle c p (rs l P B img raw mt os) (rs l' P' B' img' raw' mt' os') .idle :=
  own_allocH W Ψ step hc hm reads (stQ_t hT)

/-- `own_primH` at this trace's states. -/
theorem own_prim {c p : Nat → Nat} (W : List Nat) (Ψ : RetPolicy)
    (step : EnvPrimX A c p (gs l P B img raw mt os) (gs l' P' B' img' raw mt' os'))
    (hc : ∀ q, c q ≤ heldL mt os q)
    (hm : heldL mt' os' = fun q => heldL mt os q + p q - c q)
    (access : ∀ x, (LeanHeap.ofList l' x ≠ LeanHeap.ofList l x ∨ 0 < p x) →
      LeanHeap.ofList l x = none ∨ CallAccessible hf (rs l P B img raw mt os) x)
    (hT : LeanHeap.ofList l t = some tObj) :
    OwnE_R A Ψ Q Q 0 hf W .idle c p (rs l P B img raw mt os) (rs l' P' B' img' raw mt' os') .idle :=
  own_primH W Ψ step hc hm access (stQ_t hT)

/-- What an edge keeps of an address: its count, holdings and bytes. -/
theorem keeps_ofH {m m₂ h h₂ c p : Nat → Nat} {q : Nat} (hc : c q = 0) (hp : p q = 0)
    (hh : LeanHeap.ofList l' q = LeanHeap.ofList l q) (hm : m₂ q = m q) (hd : h₂ q = h q)
    (hr : ∀ o, LeanHeap.ofList l q = some o → ∀ x, q ≤ x → x < q + o.extent →
      readerOf img' x = readerOf img x) :
    DecKeeps c p (rsH l P B img raw m h) (rsH l' P' B' img' raw' m₂ h₂) q :=
  ⟨hc, hp, hh, hm, hd, hr, rfl⟩

/-- `keeps_ofH` at this trace's holdings. -/
theorem keeps_of {c p : Nat → Nat} {q : Nat} (hc : c q = 0) (hp : p q = 0)
    (hh : LeanHeap.ofList l' q = LeanHeap.ofList l q) (hm : heldL mt' os' q = heldL mt os q)
    (hd : heldL (mt' + 1) os' q = heldL (mt + 1) os q)
    (hr : ∀ o, LeanHeap.ofList l q = some o → ∀ x, q ≤ x → x < q + o.extent →
      readerOf img' x = readerOf img x) :
    DecKeeps c p (rs l P B img raw mt os) (rs l' P' B' img' raw' mt' os') q :=
  keeps_ofH hc hp hh hm hd hr

/-- An edge whose view, bytes and holdings stay keeps every address it
neither consumes nor produces. -/
theorem keeps_same {c p : Nat → Nat} {q : Nat} (hc : c q = 0) (hp : p q = 0) :
    DecKeeps c p (rs l P B img raw mt os) (rs l P' B' img raw' mt os) q :=
  keeps_of hc hp rfl rfl rfl fun _ _ _ _ _ => rfl

/-- A token kept: the raw lists agree on it. -/
theorem tok_iff {b : Nat × Nat} (h : b ∈ raw' ↔ b ∈ raw) :
    (rs l' P' B' img' raw' mt' os').mineTok b ↔ (rs l P B img raw mt os).mineTok b := h

/-- `heldB_ext` at `t`. -/
theorem heldL_ext {f : Nat → Nat} {n : Nat} {os : List Nat} (S : List Nat)
    (hS : ∀ q ∈ S, f q = heldL n os q) (hout : ∀ q, q ∉ S → f q = 0)
    (hsup : t ∈ S ∧ ∀ q ∈ os, q ∈ S) : heldL n os = f :=
  heldB_ext S hS hout ⟨fun b hb => by obtain rfl := List.mem_singleton.1 hb; exact hsup.1, hsup.2⟩

/-- A view of a heap list is apart from a range when each of its
objects, pending blocks and blocks is. -/
theorem apart_of {p n : Nat}
    (hl : ∀ q ∈ l, p + n ≤ q.1 ∨ q.1 + q.2.extent ≤ p)
    (hP : ∀ b ∈ P, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p) (hB : ∀ b ∈ B, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p) :
    (AllocView.mk (.ofList l) P B).Apart p n :=
  ⟨fun a o h => hl (a, o) (mem_of_lookup h), hP, hB⟩

/-- The trace's state invariant, from the decidable check. -/
theorem inv_of (h : Check l ((t, mt + 1) :: os.map fun q => (q, 1)) [] []) :
    (gs l P B img raw mt os).Inv :=
  ⟨globalCount_of_check h, fun _ h => by cases h⟩

/-- `inc_env0` at `t`. -/
theorem inc_env (hT : LeanHeap.ofList l t = some tObj) (hb : BytesAt (readerOf img) t (rcBytes 0))
    (hm : heldL (mt' + 1) os = fun q => heldL (mt + 1) os q + single t q - 0)
    (hinv : (gs l P B img raw mt' os).Inv) :
    EnvPrimX A (fun _ => 0) (single t) (gs l P B img raw mt os) (gs l P B img raw mt' os) :=
  inc_env0 hT rfl (by decide) (by rw [tObj_extent]; decide) hb hm hinv

/-- `dec_env0` at `t`. -/
theorem dec_env (hT : LeanHeap.ofList l t = some tObj) (hb : BytesAt (readerOf img) t (rcBytes 0))
    (hm : heldL (mt + 1) os = fun q => heldL (mt + 1 + 1) os q + 0 - single t q)
    (hinv : (gs l P B img raw mt os).Inv) :
    EnvPrimX A (single t) (fun _ => 0) (gs l P B img raw (mt + 1) os) (gs l P B img raw mt os) :=
  dec_env0 hT rfl (by decide) (by rw [tObj_extent]; decide) hb
    (by show 1 ≤ heldL (mt + 1 + 1) os t; rw [heldL_t]; omega) hm hinv

/-- The heap at `t`'s count 0 set to 0 is itself. -/
theorem setRc_t (hT : LeanHeap.ofList l t = some tObj) :
    (LeanHeap.ofList l).setRc t 0 = LeanHeap.ofList l := by
  funext c
  by_cases h : c = t
  · subst h; simp only [LeanHeap.setRc, ↓reduceIte]; rw [hT]; rfl
  · simp [LeanHeap.setRc, h]

/-- A pair has no padding. -/
theorem pad_pair {rd : ByteReader} {x f₀ f₁ : Nat} : ZeroPadded rd x (hP, .ctor [f₀, f₁] []) := by
  intro objs sc he y h1 h2
  cases he
  have : Obj.extent (hP, ObjBody.ctor [f₀, f₁] []) = 24 := by
    simp [Obj.extent, align8, Layout.ctorObjsOff]
  simp only [List.length_cons, List.length_nil, this, Layout.ctorObjsOff] at h1 h2
  omega

/-- A big `Nat` object in a heap list. -/
theorem gcdVal_of {H : LeanHeap} {w cap : Nat} {rc : Int} {v : Nat}
    (h : H w = some (hS rc, .sarray cap (bigNatBytes v))) (hw : IsObjPtr w)
    (hlen : (bigNatBytes v).length ≤ Layout.bigMaxBytes + 1) : GcdVal H w v :=
  ⟨⟨hw, hS rc, cap, h, rfl, rfl⟩, hlen⟩

end Edges

/-! ## Cursor frames -/

theorem rawKept_of {cur : GcdCursor} {ex : List (Nat × Nat)} {s s' : RunState}
    (h : ∀ blk ∈ cur.rawBlocks, blk ∈ ex) : GcdRawKept cur ex s s' :=
  fun blk hb hx => absurd (h blk hb) hx

theorem keepsBut_of {g : GcdArgs} {cur : GcdCursor} {ex : List Nat} {c p : Nat → Nat}
    {s s' : RunState} (K : List Nat) (h : ∀ b ∈ g.heapOps ++ cur.liveAddrs, b ∉ ex → b ∈ K)
    (hk : ∀ b ∈ K, DecKeeps c p s s' b) : GcdKeepsBut g cur ex c p s s' :=
  fun b hb hx => hk b (h b hb hx)

/-- Adding an object without a field naming `b` preserves every
existing field naming `b`, at the same source and index, and adds none. -/
theorem fields_new {H H' : LeanHeap} {p b : Nat} {o : Obj} (hH : ∀ y, y ≠ p → H' y = H y)
    (hp : H p = none) (hp' : H' p = some o) (hb : b ∉ o.2.fields) (y i : Nat) :
    ((H' y).bind fun o => o.2.fields[i]?) = some b ↔ ((H y).bind fun o => o.2.fields[i]?) = some b := by
  by_cases e : y = p
  · subst e
    rw [hp', hp]
    simp only [Option.bind_some, Option.bind_none, reduceCtorEq, iff_false]
    exact fun h => hb (List.mem_of_getElem? h)
  · rw [hH y e]

theorem lookup_cons_ne {l : List (Nat × Obj)} {p y : Nat} {o : Obj} (h : y ≠ p) :
    LeanHeap.ofList ((p, o) :: l) y = LeanHeap.ofList l y := by
  simp [LeanHeap.ofList, List.lookup, beq_false_of_ne h]

theorem l₁_nd : (l₁.map (·.1)).Nodup := by decide
theorem l₁_ok : HeapListOK A l₁ := by decide

/-- `t`'s count word, in the images its count primitives read (`l₁`,
`img₂`). -/
theorem rcT₁ : BytesAt (readerOf l₁) t (rcBytes 0) := t_rcBytes l₁_nd l₁_ok (by decide)
theorem rcT₂ : BytesAt (readerOf img₂) t (rcBytes 0) := t_rcBytes img₂_nd img₂_ok (by decide)

/-- The call reaches `t` through the caller's reference. -/
theorem acc_t {l : List (Nat × Obj)} {P B raw : List (Nat × Nat)} {img : List (Nat × Obj)}
    {mt : Nat} {os : List Nat} : CallAccessible hf (rs l P B img raw mt os) t :=
  .root (.inl (by show 0 < heldL mt os t + heldOf [(t, 1)] t; rw [heldL_t, heldOf_cons_self]; omega))

/-- A primitive on `t` alone changes no heap entry, produces only `t`. -/
theorem access_t {l : List (Nat × Obj)} {P B raw : List (Nat × Nat)} {img : List (Nat × Obj)}
    {mt : Nat} {os : List Nat} {p : Nat → Nat} (hp : ∀ x, x ≠ t → p x = 0) :
    ∀ x, (LeanHeap.ofList l x ≠ LeanHeap.ofList l x ∨ 0 < p x) →
      LeanHeap.ofList l x = none ∨ CallAccessible hf (rs l P B img raw mt os) x := by
  intro x hx
  rcases hx with hx | hx
  · exact absurd rfl hx
  · by_cases e : x = t
    · subst e; exact .inr acc_t
    · rw [hp x e] at hx; exact absurd hx (Nat.lt_irrefl 0)

/-! ## 4. The state retired -/

theorem pairTT_refs : pairTT.2.refs = [t, t] := by decide

theorem step4_alloc :
    AllocStep A (single 0x1000) (fun q => pairTT.2.refs.count q) S3.g S4.g :=
  .retire (p := 0x1000) (o := pairTT) rfl rfl (by decide) (by decide) (StaleOnly.nil _)
    (fun _ h => by cases h)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _; rw [retire_ofList]; rfl) rfl
    (heldL_ext [t, 0x1000] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      change heldL 1 [0x1000] q + _ - _ = 0
      rw [heldL_out hq.1 (by simp [hq.2]), pairTT_refs, single_ne hq.2,
        List.count_eq_zero.2 (by simp [hq.1])])
      ⟨by decide, fun _ h => by cases h⟩)
    rfl rfl rfl rfl rfl (objAt_img l₁_nd l₁_ok (q := (0x1000, pairTT)) (by decide))

theorem own4 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single 0x1000) (fun q => pairTT.2.refs.count q) S3 S4 .idle :=
  own_alloc W Ψ step4_alloc
    (fun q => by
      by_cases e : q = 0x1000
      · subst e; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_ext [t, 0x1000] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldL_out hq.1 (by simp [hq.2]), pairTT_refs, single_ne hq.2,
        List.count_eq_zero.2 (by simp [hq.1])])
      ⟨by decide, fun _ h => by cases h⟩)
    (fun x o h0 h1 => by
      have hx : x = t := (Prod.mk.inj (List.mem_singleton.1 (mem_of_lookup h1))).1
      subst hx; exact nomatch h0)
    rfl

theorem gv_t {l : List (Nat × Obj)} (h : LeanHeap.ofList l t = some tObj) :
    GcdVal (LeanHeap.ofList l) t (2 ^ 63) :=
  gcdVal_of (rc := 0) (cap := 8) h (by decide) (by decide)

theorem step4 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single 0x1000) (fun q => pairTT.2.refs.count q) S3 S4 .idle c3 c4 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .retireState, c3, rfl, rfl, rfl,
    rfl, rfl, step4_alloc, rawKept_of (by decide), rfl, rfl, 0x1000, t, t, pairTT, rfl, rfl, rfl, rfl,
    rfl, (by decide : (0x1000, pairTT.extent) ∈ [b0]),
    keepsBut_of [] (by decide) (fun _ h => by cases h),
    2 ^ 63, 2 ^ 63, gv_t rfl, gv_t rfl, rfl⟩⟩

/-! ## 5. Its block freed -/

theorem step5_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S4.g S5.g :=
  .free (p := 0x1000) (n := 24) (.inl (by decide)) (by decide) rfl (fun _ _ => rfl) rfl rfl rfl rfl
    rfl rfl

theorem own5 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) S4 S5 .idle :=
  own_alloc W Ψ step5_alloc (fun _ => Nat.zero_le _) rfl
    (fun _ _ h0 h1 => nomatch h0.symm.trans h1) rfl

theorem step5 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (fun _ => 0) S4 S5 .idle c4 c5 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .freeState, c4, rfl, rfl, rfl,
    rfl, rfl, step5_alloc, fun _ => rfl, fun _ => rfl, rfl,
    keepsBut_of [t] (by decide) (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact keeps_same rfl rfl),
    0x1000, 24, rfl, rawKept_of (by decide), rfl, rfl, rfl⟩⟩

/-! ## 6–8. The divisor retained and dropped, the dividend dropped -/

theorem heldL_inc (n : Nat) (os : List Nat) : heldL (n + 1) os = fun q => heldL n os q + single t q - 0 :=
  heldB_inc t n [] os

theorem heldL_dec (n : Nat) (os : List Nat) : heldL n os = fun q => heldL (n + 1) os q + 0 - single t q :=
  heldB_dec t n [] os

theorem inc6 : IncRefN t 1 S5.g.V S5.g.rd (.ok (S6.g.V, S6.g.rd)) := by
  show RcUpdate (fun rc => incRefN rc 1) t _ _ _ _; exact t_rcUpdate rfl rcT₁ (by decide)

theorem env6 : EnvPrimX A (fun _ => 0) (single t) S5.g S6.g :=
  inc_env rfl rcT₁ (heldL_inc 3 []) (inv_of (by decide))

theorem own6 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (single t) S5 S6 .idle :=
  own_prim W Ψ env6 (fun _ => Nat.zero_le _) (heldL_inc 2 []) (access_t fun _ h => single_ne h) rfl

theorem step6 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (single t) S5 S6 .idle c5 c6 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .divY .skip, c5, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env6, ⟨tObj, rfl, .inl rfl⟩, inc6⟩, rfl⟩⟩

theorem env7 : EnvPrimX A (single t) (fun _ => 0) S6.g S7.g :=
  dec_env (mt := 2) rfl rcT₁ (heldL_dec 3 []) (inv_of (by decide))

theorem own7 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single t) (fun _ => 0) S6 S7 .idle :=
  own_prim W Ψ env7 (fun q => by
      by_cases e : q = t
      · subst e; rw [single_self]; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_dec 2 []) (access_t fun _ _ => rfl) rfl

theorem step7 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single t) (fun _ => 0) S6 S7 .idle c6 c7 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .divY .whole, c6, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env7, tObj, 0, rfl, rfl, .inr rfl, (setRc_t rfl).symm⟩,
    rfl⟩⟩

theorem env8 : EnvPrimX A (single t) (fun _ => 0) S7.g S8.g :=
  dec_env (mt := 1) rfl rcT₁ (heldL_dec 2 []) (inv_of (by decide))

theorem own8 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single t) (fun _ => 0) S7 S8 .idle :=
  own_prim W Ψ env8 (fun q => by
      by_cases e : q = t
      · subst e; rw [single_self]; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_dec 1 []) (access_t fun _ _ => rfl) rfl

theorem step8 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single t) (fun _ => 0) S7 S8 .idle c7 c8 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .divX .whole, c7, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env8, tObj, 0, rfl, rfl, .inr rfl, (setRc_t rfl).symm⟩,
    rfl⟩⟩

/-! ## 9–14. The scratch result: three allocations and three adoptions (private) -/

/-- The cut's next word is the annotation `bindRes`: not a landing. -/
theorem notLand8 : ∀ r rest, c8.rest ≠ .inc r .land :: rest ∧ c8.rest ≠ .dec r .relLand :: rest :=
  fun _ _ => ⟨fun h => (nomatch congrArg List.head? h), fun h => (nomatch congrArg List.head? h)⟩

theorem w9 : WritesOnly (readerOf l₁) (readerOf imgQ) 0x1100 33 :=
  qObj_extent ▸ readerOf_snoc l₁ 0x1100 qObj (by decide)
theorem w10 : WritesOnly (readerOf imgQ) (readerOf imgQR) 0x1200 33 :=
  rObj_extent ▸ readerOf_snoc imgQ 0x1200 rObj (by decide)
theorem w11 : WritesOnly (readerOf imgQR) (readerOf img₀) 0x1300 24 :=
  resObj_extent ▸ readerOf_snoc imgQR 0x1300 resObj (by decide)

theorem step9_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S8.g S9.g :=
  .alloc (p := 0x1100) (n := 33) (by decide) (by decide) (apart_of (by decide) (by decide) (by decide))
    rfl w9 rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
theorem step10_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S9.g S10.g :=
  .alloc (p := 0x1200) (n := 33) (by decide) (by decide) (apart_of (by decide) (by decide) (by decide))
    rfl w10 rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)
theorem step11_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S10.g S11.g :=
  .alloc (p := 0x1300) (n := 24) (by decide) (by decide) (apart_of (by decide) (by decide) (by decide))
    rfl w11 rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)

/-- **An allocation of the call's is a private edge**, at any cut
neither a landing nor a release's: every heap operand and live binding
in `K`, apart from the new block. -/
theorem priv_allocG {Q₀ : Nat → Prop} {tid : Nat} {hf₀ : Nat → Nat} {g : GcdArgs} {cur : GcdCursor}
    {l : List (Nat × Obj)} {P P' B raw raw' : List (Nat × Nat)} {img img' : List (Nat × Obj)}
    {m h : Nat → Nat} {p n : Nat} (W : List Nat) (hroles : GcdRoles g cur)
    (hland : ∀ r rest, cur.rest ≠ .inc r .land :: rest ∧ cur.rest ≠ .dec r .relLand :: rest)
    (step : AllocStep A (fun _ => 0) (fun _ => 0) (gsH l P B img raw h) (gsH l P' B img' raw' h))
    (hw : WritesOnly (readerOf img) (readerOf img') p n)
    (hraw : GcdRawKept cur [] (rsH l P B img raw m h) (rsH l P' B img' raw' m h))
    (K : List Nat) (hK : ∀ b ∈ g.heapOps ++ cur.liveAddrs, b ∈ K)
    (hap : ∀ b ∈ K, ∀ o, LeanHeap.ofList l b = some o → b + o.extent ≤ p ∨ p + n ≤ b) :
    GcdStep A Q₀ tid hf₀ g W .idle (fun _ => 0) (fun _ => 0) (rsH l P B img raw m h)
      (rsH l P' B img' raw' m h) .idle cur cur :=
  ⟨hroles, .inr ⟨rfl, rfl, rfl, hland,
    .inl (.inl ⟨step, rfl, rfl, fun _ _ h0 h1 => nomatch h0.symm.trans h1⟩), noWE tid W, rfl,
    keepsBut_of K (fun b hb _ => hK b hb) (fun b hb =>
      keeps_ofH rfl rfl rfl rfl rfl fun o ho x hx1 hx2 =>
        hw x (by have := hap b hb o ho; omega)),
    hraw, fun _ _ _ _ => Iff.rfl⟩⟩

/-- `priv_allocG` at the cut before `bindRes`, keeping `t`. -/
theorem priv_alloc {l : List (Nat × Obj)} {P P' B raw raw' : List (Nat × Nat)}
    {img img' : List (Nat × Obj)} {os : List Nat} {p n : Nat} (W : List Nat)
    (hT : LeanHeap.ofList l t = some tObj)
    (step : AllocStep A (fun _ => 0) (fun _ => 0) (gs l P B img raw 1 os) (gs l P' B img' raw' 1 os))
    (hw : WritesOnly (readerOf img) (readerOf img') p n) (hp : 0x60 ≤ p) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (fun _ => 0) (rs l P B img raw 1 os)
      (rs l P' B img' raw' 1 os) .idle c8 c8 :=
  priv_allocG W (by unfold GcdRoles; decide) notLand8 step hw (rawKept_of (by decide)) [t]
    (by decide) (fun b hb o ho => by
      obtain rfl := List.mem_singleton.1 hb
      rw [hT] at ho; cases ho
      rw [tObj_extent]; exact .inl (show (64 : Nat) + 32 ≤ p by omega))

theorem own_privAlloc {l : List (Nat × Obj)} {P P' B raw raw' : List (Nat × Nat)}
    {img img' : List (Nat × Obj)} {os : List Nat} (W : List Nat) (Ψ : RetPolicy)
    (hT : LeanHeap.ofList l t = some tObj)
    (step : AllocStep A (fun _ => 0) (fun _ => 0) (gs l P B img raw 1 os) (gs l P' B img' raw' 1 os)) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (rs l P B img raw 1 os)
      (rs l P' B img' raw' 1 os) .idle :=
  own_alloc W Ψ step (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1) hT

/-- A member of `img₀` is encoded at its address. -/
theorem objAt₀ {q : Nat × Obj} (hq : q ∈ img₀) : ObjAt A (readerOf img₀) q.1 q.2 :=
  objAt_img img₀_nd img₀_ok hq

theorem resObj_refs : resObj.2.refs = [0x1100, 0x1200] := by decide

/-- The held references after each adoption, at any count of `t`'s:
one more to the new object, its slots' moved. -/
theorem held12 (n : Nat) :
    heldL n [0x1100] = fun q => heldL n [] q + single 0x1100 q - qObj.2.refs.count q := by
  funext q
  rw [show qObj.2.refs = [] by decide, List.count_nil]
  by_cases h1 : q = t
  · subst h1; rw [heldL_t, heldL_t, single_ne (by decide)]; omega
  · by_cases h2 : q = 0x1100
    · subst h2
      rw [heldL_os (os := [0x1100]) h1 (by decide), heldL_out (os := []) h1 List.not_mem_nil, single_self]
    · rw [heldL_out (os := [0x1100]) h1 (by simp [h2]), heldL_out (os := []) h1 List.not_mem_nil,
        single_ne h2]

theorem held13 (n : Nat) :
    heldL n [0x1200, 0x1100] = fun q => heldL n [0x1100] q + single 0x1200 q - rObj.2.refs.count q := by
  funext q
  rw [show rObj.2.refs = [] by decide, List.count_nil]
  by_cases h1 : q = t
  · subst h1; rw [heldL_t, heldL_t, single_ne (by decide)]; omega
  · by_cases h2 : q = 0x1200
    · subst h2
      rw [heldL_os (os := [0x1200, 0x1100]) h1 (by decide), heldL_out (os := [0x1100]) h1 (by decide),
        single_self]
    · by_cases h3 : q = 0x1100
      · subst h3
        rw [heldL_os (os := [0x1200, 0x1100]) h1 (by decide), heldL_os (os := [0x1100]) h1 (by decide),
          single_ne (by decide)]
      · rw [heldL_out (os := [0x1200, 0x1100]) h1 (by simp [h2, h3]),
          heldL_out (os := [0x1100]) h1 (by simp [h3]), single_ne h2]

theorem held14 (n : Nat) :
    heldL n [0x1300] =
      fun q => heldL n [0x1200, 0x1100] q + single 0x1300 q - resObj.2.refs.count q := by
  funext q
  rw [resObj_refs]
  by_cases h1 : q = t
  · subst h1
    rw [heldL_t, heldL_t, single_ne (by decide), List.count_eq_zero.2 (by decide)]; omega
  · by_cases h2 : q = 0x1300
    · subst h2
      rw [heldL_os (os := [0x1300]) h1 (by decide), heldL_out (os := [0x1200, 0x1100]) h1 (by decide),
        single_self]
      decide
    · by_cases h3 : q = 0x1100
      · subst h3
        rw [heldL_out (os := [0x1300]) h1 (by decide), heldL_os (os := [0x1200, 0x1100]) h1 (by decide),
          single_ne (by decide)]
        decide
      · by_cases h4 : q = 0x1200
        · subst h4
          rw [heldL_out (os := [0x1300]) h1 (by decide),
            heldL_os (os := [0x1200, 0x1100]) h1 (by decide), single_ne (by decide)]
          decide
        · rw [heldL_out (os := [0x1300]) h1 (by simp [h2]),
            heldL_out (os := [0x1200, 0x1100]) h1 (by simp [h3, h4]), single_ne h2,
            List.count_eq_zero.2 (by simp [h3, h4])]

theorem step12_alloc : AllocStep A (fun q => qObj.2.refs.count q) (single 0x1100) S11.g S12.g :=
  .adopt (p := 0x1100) (o := qObj) (by decide) (by decide) rfl (by decide) rfl
    (fun _ => by rw [show qObj.2.refs = [] by decide]; exact Nat.zero_le _)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList]; rfl) rfl
    (held12 2)
    rfl rfl rfl rfl rfl rfl

theorem step13_alloc : AllocStep A (fun q => rObj.2.refs.count q) (single 0x1200) S12.g S13.g :=
  .adopt (p := 0x1200) (o := rObj) (by decide) (by decide) rfl (by decide) rfl
    (fun _ => by rw [show rObj.2.refs = [] by decide]; exact Nat.zero_le _)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList]; rfl) rfl
    (held13 2)
    rfl rfl rfl rfl rfl rfl

theorem step14_alloc :
    AllocStep A (fun q => resObj.2.refs.count q) (single 0x1300) S13.g S14.g :=
  .adopt (p := 0x1300) (o := resObj) (by decide) (by decide) rfl (by decide) rfl
    (fun q => by
      rw [resObj_refs]
      by_cases e1 : q = 0x1100
      · subst e1; decide
      by_cases e2 : q = 0x1200
      · subst e2; decide
      rw [List.count_eq_zero.2 (by simp [e1, e2])]; exact Nat.zero_le _)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList]; rfl) rfl
    (held14 2)
    rfl rfl rfl rfl rfl trivial

/-- **An adoption of the call's is a private edge**, at any cut neither
a landing nor a release's: its object encoded, every heap operand and
live binding in `K`, neither the new object nor among its fields or
references, its holdings kept. -/
theorem priv_adoptG {Q₀ : Nat → Prop} {tid : Nat} {hf₀ : Nat → Nat} {g : GcdArgs} {cur : GcdCursor}
    {l : List (Nat × Obj)} {P P' B B' raw raw' : List (Nat × Nat)} {img : List (Nat × Obj)}
    {m m₂ h h₂ : Nat → Nat} {p : Nat} {o : Obj} (W : List Nat) (hroles : GcdRoles g cur)
    (hland : ∀ r rest, cur.rest ≠ .inc r .land :: rest ∧ cur.rest ≠ .dec r .relLand :: rest)
    (step : AllocStep A (fun q => o.2.refs.count q) (single p) (gsH l P B img raw h)
      (gsH ((p, o) :: l) P' B' img raw' h₂))
    (hraw : GcdRawKept cur [] (rsH l P B img raw m h) (rsH ((p, o) :: l) P' B' img raw' m₂ h₂))
    (hnone : LeanHeap.ofList l p = none) (hobj : ObjAt A (readerOf img) p o)
    (K : List Nat) (hK : ∀ b ∈ g.heapOps ++ cur.liveAddrs, b ∈ K)
    (hkeep : ∀ b ∈ K, b ≠ p ∧ m₂ b = m b ∧ h₂ b = h b ∧ b ∉ o.2.fields) :
    GcdStep A Q₀ tid hf₀ g W .idle (fun q => o.2.refs.count q) (single p) (rsH l P B img raw m h)
      (rsH ((p, o) :: l) P' B' img raw' m₂ h₂) .idle cur cur :=
  ⟨hroles, .inr ⟨rfl, rfl, rfl, hland,
    .inl (.inl ⟨step, rfl, rfl, fun x o' h0 h1 => by
      by_cases e : x = p
      · subst e
        change LeanHeap.ofList _ x = some o' at h1
        rw [show LeanHeap.ofList ((x, o) :: l) x = some o by simp [LeanHeap.ofList, List.lookup]] at h1
        cases h1; exact hobj
      · change LeanHeap.ofList _ x = some o' at h1
        rw [lookup_cons_ne e] at h1; exact nomatch h0.symm.trans h1⟩), noWE tid W, rfl,
    keepsBut_of K (fun b hb _ => hK b hb) (fun b hb => by
      obtain ⟨hbp, hm, hd, hnf⟩ := hkeep b hb
      have hc : o.2.refs.count b = 0 := by
        rw [ObjBody.refs_eq_filter]
        exact List.count_eq_zero.2 fun hr => hnf (List.mem_filter.1 hr).1
      exact keeps_ofH hc (single_ne hbp) (lookup_cons_ne hbp) hm hd fun _ _ _ _ _ => rfl),
    hraw, fun b hb y i =>
      fields_new (fun y hy => lookup_cons_ne hy) hnone
        (by simp [LeanHeap.ofList, List.lookup]) (hkeep b (hK b hb)).2.2.2 y i⟩⟩

/-- `priv_adoptG` at the cut before `bindRes`, keeping `t`. -/
theorem priv_adopt {l : List (Nat × Obj)} {P P' B B' raw raw' : List (Nat × Nat)}
    {os os' : List Nat} {p : Nat} {o : Obj} (W : List Nat)
    (hpt : p ≠ t)
    (step : AllocStep A (fun q => o.2.refs.count q) (single p) (gs l P B img₀ raw 1 os)
      (gs ((p, o) :: l) P' B' img₀ raw' 1 os'))
    (hnone : LeanHeap.ofList l p = none) (hobj : ObjAt A (readerOf img₀) p o) (hft : t ∉ o.2.fields) :
    GcdStep A Q 0 hf gA W .idle (fun q => o.2.refs.count q) (single p) (rs l P B img₀ raw 1 os)
      (rs ((p, o) :: l) P' B' img₀ raw' 1 os') .idle c8 c8 :=
  priv_adoptG W (by unfold GcdRoles; decide) notLand8 step (rawKept_of (by decide)) hnone hobj [t]
    (by decide) (fun b hb => by
      obtain rfl := List.mem_singleton.1 hb
      exact ⟨Ne.symm hpt, by rw [heldL_t, heldL_t], by rw [heldL_t, heldL_t], hft⟩)

theorem own_adopt {l : List (Nat × Obj)} {P P' B B' raw raw' : List (Nat × Nat)}
    {os os' : List Nat} {p : Nat} {o : Obj} (W : List Nat) (Ψ : RetPolicy)
    (hT : LeanHeap.ofList l t = some tObj)
    (step : AllocStep A (fun q => o.2.refs.count q) (single p) (gs l P B img₀ raw 1 os)
      (gs ((p, o) :: l) P' B' img₀ raw' 1 os'))
    (hc : ∀ q, o.2.refs.count q ≤ heldL 1 os q)
    (hm : heldL 1 os' = fun q => heldL 1 os q + single p q - o.2.refs.count q)
    (hobj : ObjAt A (readerOf img₀) p o) (hpad : ZeroPadded (readerOf img₀) p o) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun q => o.2.refs.count q) (single p) (rs l P B img₀ raw 1 os)
      (rs ((p, o) :: l) P' B' img₀ raw' 1 os') .idle :=
  own_alloc W Ψ step hc hm (fun x o' h0 h1 => by
      by_cases e : x = p
      · subst e
        change LeanHeap.ofList _ x = some o' at h1
        rw [show LeanHeap.ofList ((x, o) :: l) x = some o by simp [LeanHeap.ofList, List.lookup]] at h1
        cases h1; exact ⟨hobj, hpad⟩
      · change LeanHeap.ofList _ x = some o' at h1
        rw [lookup_cons_ne e] at h1; exact nomatch h0.symm.trans h1)
    hT

theorem le_held {f g : Nat → Nat} (S : List Nat) (hS : ∀ q ∈ S, f q ≤ g q) (hout : ∀ q, q ∉ S → f q = 0) :
    ∀ q, f q ≤ g q := fun q => by
  by_cases h : q ∈ S
  · exact hS q h
  · rw [hout q h]; exact Nat.zero_le _

theorem e9 (W : List Nat) (Ψ : RetPolicy) :
    GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c8) (fun _ => 0) (fun _ => 0) S8 S9 (.idle, c8) :=
  ⟨own_privAlloc W Ψ rfl step9_alloc, priv_alloc W rfl step9_alloc w9 (by decide)⟩
theorem e10 (W : List Nat) (Ψ : RetPolicy) :
    GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c8) (fun _ => 0) (fun _ => 0) S9 S10 (.idle, c8) :=
  ⟨own_privAlloc W Ψ rfl step10_alloc, priv_alloc W rfl step10_alloc w10 (by decide)⟩
theorem e11 (W : List Nat) (Ψ : RetPolicy) :
    GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c8) (fun _ => 0) (fun _ => 0) S10 S11 (.idle, c8) :=
  ⟨own_privAlloc W Ψ rfl step11_alloc, priv_alloc W rfl step11_alloc w11 (by decide)⟩

theorem e12 (W : List Nat) (Ψ : RetPolicy) :
    GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c8) (fun q => qObj.2.refs.count q) (single 0x1100) S11 S12
      (.idle, c8) :=
  ⟨own_adopt W Ψ rfl step12_alloc
      (le_held [] (fun _ h => by cases h) fun _ _ => by rw [show qObj.2.refs = [] by decide]; rfl)
      (held12 1) (objAt₀ (q := (0x1100, qObj)) (by decide)) (ZeroPadded.of_not_ctor fun _ _ h => by cases h),
    priv_adopt W (by decide) step12_alloc rfl (objAt₀ (q := (0x1100, qObj)) (by decide))
      (by decide)⟩
theorem e13 (W : List Nat) (Ψ : RetPolicy) :
    GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c8) (fun q => rObj.2.refs.count q) (single 0x1200) S12 S13
      (.idle, c8) :=
  ⟨own_adopt W Ψ rfl step13_alloc
      (le_held [] (fun _ h => by cases h) fun _ _ => by rw [show rObj.2.refs = [] by decide]; rfl)
      (held13 1) (objAt₀ (q := (0x1200, rObj)) (by decide)) (ZeroPadded.of_not_ctor fun _ _ h => by cases h),
    priv_adopt W (by decide) step13_alloc rfl (objAt₀ (q := (0x1200, rObj)) (by decide))
      (by decide)⟩
theorem e14 (W : List Nat) (Ψ : RetPolicy) :
    GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c8) (fun q => resObj.2.refs.count q) (single 0x1300) S13 S14
      (.idle, c8) :=
  ⟨own_adopt W Ψ rfl step14_alloc
      (le_held [0x1100, 0x1200] (by decide) fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        rw [resObj_refs]; exact List.count_eq_zero.2 (by simp [hq.1, hq.2]))
      (held14 1) (objAt₀ (q := (0x1300, resObj)) (by decide)) pad_pair,
    priv_adopt W (by decide) step14_alloc rfl (objAt₀ (q := (0x1300, resObj)) (by decide))
      (by decide)⟩

/-! ## Frames of writes -/

/-- An object below a write keeps its bytes. -/
theorem bytes_below {H : LeanHeap} {rd rd' : ByteReader} {p n q : Nat} (hw : WritesOnly rd rd' p n)
    (hq : ∀ o, H q = some o → q + o.extent ≤ p) :
    ∀ o, H q = some o → ∀ x, q ≤ x → x < q + o.extent → rd' x = rd x :=
  fun o ho x _ hx => hw x (.inl (by have := hq o ho; omega))

/-- An encoding replaced by one agreeing outside a window, from a check
over its bytes. -/
theorem agree_of {xs ys : List UInt8} {off n : Nat} (hl : ys.length = xs.length)
    (h : ∀ i < xs.length, (i < off ∨ off + n ≤ i) → ys[i]? = xs[i]?) :
    ∀ i, (i < off ∨ off + n ≤ i) → ys[i]? = xs[i]? := by
  intro i hi
  by_cases hlt : i < xs.length
  · exact h i hlt hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- An address with an object in a list has one in its extension by
another entry (the entry may shadow it: presence, not equality). -/
theorem noNew {l : List (Nat × Obj)} {p x : Nat} {o o' : Obj}
    (h0 : LeanHeap.ofList ((p, o) :: l) x = none) (h1 : LeanHeap.ofList l x = some o') : False := by
  by_cases e : x = p
  · subst e; simp [LeanHeap.ofList, List.lookup] at h0
  · rw [lookup_cons_ne e] at h0; exact nomatch h0.symm.trans h1

/-! ## 15. The result retired (`bindRes`, `retireRes`) -/

theorem step15_alloc :
    AllocStep A (single 0x1300) (fun q => resObj.2.refs.count q) S14.g S15.g :=
  .retire (p := 0x1300) (o := resObj) rfl rfl (by decide) (by decide) (StaleOnly.nil _)
    (fun _ h => by cases h)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _; rw [retire_ofList]; rfl) rfl
    (heldL_ext [t, 0x1100, 0x1200, 0x1300] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      change heldL 2 [0x1300] q + _ - _ = 0
      rw [heldL_out hq.1 (by simp [hq.2.2.2]), single_ne hq.2.2.2, resObj_refs,
        List.count_eq_zero.2 (by simp [hq.2.1, hq.2.2.1])])
      ⟨by decide, by decide⟩)
    rfl rfl rfl rfl rfl (objAt₀ (q := (0x1300, resObj)) (by decide))

theorem own15 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single 0x1300) (fun q => resObj.2.refs.count q) S14 S15 .idle :=
  own_alloc W Ψ step15_alloc
    (fun q => by
      by_cases e : q = 0x1300
      · subst e; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_ext [t, 0x1100, 0x1200, 0x1300] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldL_out hq.1 (by simp [hq.2.2.2]), single_ne hq.2.2.2, resObj_refs,
        List.count_eq_zero.2 (by simp [hq.2.1, hq.2.2.1])])
      ⟨by decide, by decide⟩)
    (fun _ _ h0 h1 => (noNew h0 h1).elim) rfl

theorem step15 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single 0x1300) (fun q => resObj.2.refs.count q) S14 S15 .idle c8 c15 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[.bindRes], .retireRes, c8r, rfl, rfl,
    ⟨c8r, ⟨rfl, 0x1300, 0x1100, 0x1200, hP, 2 ^ 63, 2 ^ 63, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide, rfl, rfl,
      gcdVal_of (rc := 1) (cap := 9) rfl (by decide) (by decide),
      gcdVal_of (rc := 1) (cap := 9) rfl (by decide) (by decide), rfl⟩, rfl⟩,
    rfl, rfl, step15_alloc, rawKept_of (by decide), rfl, rfl, 0x1300, 0x1100, 0x1200, resObj, rfl,
    rfl, rfl, rfl, rfl, (by decide : (0x1300, resObj.extent) ∈ [bs]),
    keepsBut_of [t] (by decide) (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact keeps_of (single_ne (by decide)) (by decide) rfl (by decide) (by decide)
        fun _ _ _ _ _ => rfl),
    rfl⟩⟩

/-! ## 16. The quotient freed -/

def notSealed : ObjBody → Bool
  | .sealed .. => false
  | _ => true

/-- **What a drop can free from a checked view is allocator-backed**:
each object of the list in a block of its extent. -/
theorem frees_gen {l : List (Nat × Obj)} {P B : List (Nat × Nat)} (hnd : (l.map (·.1)).Nodup)
    (hp : ∀ p ∈ l, (p.1, p.2.extent) ∈ B ∧ p.1 < 2 ^ 48 ∧ notSealed p.2.2 = true) {H : LeanHeap}
    {a : Nat} :
    ∀ c, DropExhausts H a c → ∀ o, (AllocView.mk (.ofList l) P B).heap c = some o →
      AllocBacked (AllocView.mk (.ofList l) P B) c o ∧ (c ≠ a → Packable c) ∧
        ∀ size fs, o.2 ≠ .sealed .task size fs := by
  intro c _ o ho
  have hm : (c, o) ∈ l := (lookup_eq_some_iff hnd).1 ho
  obtain ⟨hb, hpk, hs⟩ := hp _ hm
  refine ⟨?_, fun _ => hpk, fun size fs he => by simp [he, notSealed] at hs⟩
  unfold AllocBacked
  split <;> first | exact ⟨_, hb⟩ | exact hb

theorem lQR_nd : (lQR.map (·.1)).Nodup := by decide
theorem lR_nd : (lR.map (·.1)).Nodup := by decide

theorem del16 : Deletion (.ofList lQR) 0x1100 [0x1100] (.ofList lR) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, rfl⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨qObj, rfl, by decide +revert⟩
  freed := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := fun c o hc hF => by
    have hm := (lookup_eq_some_iff lQR_nd).1 hc
    simp only [lQR, lQ, lT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact absurd (List.mem_singleton_self _) hF
    · exact ⟨0, by decide, rfl⟩
  absent := fun c h => by
    cases h' : LeanHeap.ofList lR c with
    | none => rfl
    | some o' =>
      have hm := (lookup_eq_some_iff lR_nd).1 h'
      have : LeanHeap.ofList lQR c = some o' := (lookup_eq_some_iff lQR_nd).2 (by
        simp only [lR, lT, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm <;> simp [lQR, lQ, lT, hm])
      exact nomatch h.symm.trans this

theorem kept16 {c : Nat} {o o' : Obj} (h : LeanHeap.ofList lQR c = some o)
    (h' : LeanHeap.ofList lR c = some o') : o' = o := by
  have hm := (lookup_eq_some_iff lR_nd).1 h'
  have : LeanHeap.ofList lQR c = some o' := (lookup_eq_some_iff lQR_nd).2 (by
    simp only [lR, lT, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> simp [lQR, lQ, lT, hm])
  exact Option.some.inj (this.symm.trans h)

theorem drop16 : DecRef 0x1100 S15.g.V S15.g.rd (.ok (S16.g.V, S16.g.rd)) :=
  ⟨qObj, rfl, [0x1100], .ofList lR, del16, rfl, fun _ _ _ _ => rfl,
    fun _ _ _ h h' hne => absurd (congrArg (·.1.rc) (kept16 h h')) hne⟩

theorem wf15 : S15.g.V.WF A S15.g.rd :=
  wf_of lQR img₀ [bs] (br :: bq :: bT) lQR_nd (by decide) img₀_nd img₀_ok (by decide) (by decide)

theorem held16 : heldL 2 [0x1200] = fun q => heldL 2 [0x1100, 0x1200] q + 0 - single 0x1100 q :=
  heldL_ext [t, 0x1100, 0x1200] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldL_out hq.1 (by simp [hq.2.1, hq.2.2]), single_ne hq.2.1])
    ⟨by decide, by decide⟩

theorem env16 : EnvPrimX A (single 0x1100) (fun _ => 0) S15.g S16.g := by
  have pre : DropPreGlobal A S15.g.held S15.g.held [] [] 0x1100 S15.g.V S15.g.rd :=
    ⟨inv_of (l := lQR) (P := [bs]) (B := br :: bq :: bT) (img := img₀) (raw := [bs]) (mt := 1)
        (os := [0x1100, 0x1200]) (by decide),
      fun _ => Nat.le_refl _, by decide, DropLedgerOK.nil _ _, wf15.dropCountWords rfl,
      wf15.dropFrees (frees_gen lQR_nd (by decide))⟩
  have skips : DropSkips S15.g.V.heap S16.g.V.heap 0x1100 [] :=
    .inr ⟨[0x1100], del16, by simp, fun c => by
      show 0 = deletionSkipped (.ofList lQR) [0x1100] c
      by_cases h1 : c = t
      · subst h1; decide
      by_cases h2 : c = 0x1100
      · subst h2; decide
      by_cases h3 : c = 0x1200
      · subst h3; decide
      simp [deletionSkipped, LeanHeap.ofList, lQR, lQ, lT, List.lookup, beq_false_of_ne h1,
        beq_false_of_ne h2, beq_false_of_ne h3]⟩
  exact ⟨.decRef (own := S15.g.held) (L₂ := []) pre drop16 (by simp) skips, held16, rfl,
    inv_of (by decide), rfl, rfl, rfl, rfl, rfl⟩

theorem own16 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single 0x1100) (fun _ => 0) S15 S16 .idle :=
  own_prim W Ψ env16
    (fun q => by
      by_cases e : q = 0x1100
      · subst e; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_ext [t, 0x1100, 0x1200] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldL_out hq.1 (by simp [hq.2.1, hq.2.2]), single_ne hq.2.1])
      ⟨by decide, by decide⟩)
    (fun x hx => by
      by_cases e : x = 0x1100
      · subst e; exact .inr (.root (.inl (by decide)))
      · rcases hx with hx | hx
        · refine absurd ?_ hx
          by_cases e' : x = 0x1200
          · subst e'; rfl
          · simp [LeanHeap.ofList, lQR, lQ, lR, List.lookup, beq_false_of_ne e, beq_false_of_ne e']
        · exact absurd hx (Nat.lt_irrefl 0))
    rfl

theorem step16 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single 0x1100) (fun _ => 0) S15 S16 .idle c15 c16 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .quot .free, c15, rfl, rfl, rfl, 0x1100, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env16, qObj, rfl, rfl, by decide, rfl, rfl,
      (by decide : (0x1100, qObj.extent) ∈ br :: bq :: bT), drop16⟩, rfl⟩⟩

/-! ## 17. Slot 0 written with the divisor -/

theorem w17 : WritesOnly (readerOf img₀) (readerOf img₂) (0x1300 + Layout.ctorObjsOff) 8 := by
  rw [show img₀ = (l₁ ++ [(0x1100, qObj), (0x1200, rObj)]) ++ [(0x1300, resObj)] from rfl,
    show img₂ = (l₁ ++ [(0x1100, qObj), (0x1200, rObj)]) ++ [(0x1300, pairTR)] from rfl,
    show Layout.ctorObjsOff = 8 from rfl]
  exact readerOf_swap _ [] 0x1300 resObj pairTR 8 8 (by decide) (agree_of (by decide) (by decide))

theorem step17_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S16.g S17.g :=
  .init (p := 0x1300) (n := 24) (q := 0x1300 + Layout.ctorObjsOff) (m := 8) (by decide) (by decide)
    (by decide) (by decide) rfl w17 rfl rfl rfl rfl rfl rfl

theorem own17 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) S16 S17 .idle :=
  own_alloc W Ψ step17_alloc (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1) rfl

theorem step17 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (fun _ => 0) S16 S17 .idle c16 c17 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .initSlot0, c16, rfl, rfl, rfl,
    rfl, rfl, step17_alloc,
    keepsBut_of [t, 0x1200] (by decide) (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact keeps_of rfl rfl rfl rfl rfl (bytes_below w17 fun o ho => by
          rw [show LeanHeap.ofList lR t = some tObj from rfl] at ho; cases ho; decide)
      · exact keeps_of rfl rfl rfl rfl rfl (bytes_below w17 fun o ho => by
          rw [show LeanHeap.ofList lR 0x1200 = some rObj from rfl] at ho; cases ho; decide)),
    0x1300, 24, t, rfl, rfl, (by decide : bs ∈ [bs]), (by decide : bs ∈ [bs]), rawKept_of (by decide),
    rfl, w17, by decide, rfl, rfl, rfl, rfl⟩⟩

/-! ## 18. The new state `[t, rem]` adopted -/

theorem pairTR_refs : pairTR.2.refs = [t, 0x1200] := by decide

theorem objAt₂ {q : Nat × Obj} (hq : q ∈ img₂) : ObjAt A (readerOf img₂) q.1 q.2 :=
  objAt_img img₂_nd img₂_ok hq

theorem refsTR_out {q : Nat} (h1 : q ≠ t) (h2 : q ≠ 0x1200) : pairTR.2.refs.count q = 0 := by
  rw [pairTR_refs]; exact List.count_eq_zero.2 (by simp [h1, h2])

theorem step18_alloc : AllocStep A (fun q => pairTR.2.refs.count q) (single 0x1300) S17.g S18.g :=
  .adopt (p := 0x1300) (o := pairTR) (by decide) (by decide) rfl (by decide) rfl
    (le_held [t, 0x1200] (by decide) fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; exact refsTR_out hq.1 hq.2)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList]; rfl) rfl
    (heldL_ext [t, 0x1200, 0x1300] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      change heldL 2 [0x1200] q + _ - _ = 0
      rw [heldL_out hq.1 (by simp [hq.2.1]), single_ne hq.2.2, refsTR_out hq.1 hq.2.1])
      ⟨by decide, by decide⟩)
    rfl rfl rfl rfl rfl trivial

theorem own18 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun q => pairTR.2.refs.count q) (single 0x1300) S17 S18 .idle :=
  own_alloc W Ψ step18_alloc
    (le_held [t, 0x1200] (by decide) fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; exact refsTR_out hq.1 hq.2)
    (heldL_ext [t, 0x1200, 0x1300] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldL_out hq.1 (by simp [hq.2.1]), single_ne hq.2.2, refsTR_out hq.1 hq.2.1])
      ⟨by decide, by decide⟩)
    (fun x o h0 h1 => by
      by_cases e : x = 0x1300
      · subst e
        rw [show LeanHeap.ofList ((0x1300, pairTR) :: lR) 0x1300 = some pairTR from rfl] at h1
        cases h1; exact ⟨objAt₂ (q := (0x1300, pairTR)) (by decide), pad_pair⟩
      · rw [lookup_cons_ne e] at h1; exact nomatch h0.symm.trans h1)
    rfl

theorem step18 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun q => pairTR.2.refs.count q) (single 0x1300) S17 S18 .idle c17 c18 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .readopt, c17, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, 0x1300, 24, t, 0x1200, hP, rfl, rfl, rfl, rawKept_of (by decide),
    keepsBut_of [] (by decide) (fun _ h => by cases h), ⟨step18_alloc, rfl, rfl⟩, rfl, by decide,
    rfl⟩⟩

/-! ## 19. The result reserved -/

theorem inc19 : IncRefN t 1 S18.g.V S18.g.rd (.ok (S19.g.V, S19.g.rd)) := by
  show RcUpdate (fun rc => incRefN rc 1) t _ _ _ _; exact t_rcUpdate rfl rcT₂ (by decide)

theorem env19 : EnvPrimX A (fun _ => 0) (single t) S18.g S19.g :=
  inc_env rfl rcT₂ (heldL_inc 1 [0x1300]) (inv_of (by decide))

theorem own19 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (single t) S18 S19 .idle :=
  own_prim W Ψ env19 (fun _ => Nat.zero_le _) (heldL_inc 0 [0x1300]) (access_t fun _ h => single_ne h) rfl

theorem step19 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (single t) S18 S19 .idle c18 c19 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .st0 .skip, c18, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env19, ⟨tObj, rfl, .inl rfl⟩, inc19⟩, rfl⟩⟩

/-! ## 20. The final state retired -/

theorem step20_alloc :
    AllocStep A (single 0x1300) (fun q => pairTR.2.refs.count q) S19.g S20.g :=
  .retire (p := 0x1300) (o := pairTR) rfl rfl (by decide) (by decide) (StaleOnly.nil _)
    (fun _ h => by cases h)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _; rw [retire_ofList]; rfl) rfl
    (heldL_ext [t, 0x1200, 0x1300] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      change heldL 2 [0x1300] q + _ - _ = 0
      rw [heldL_out hq.1 (by simp [hq.2.2]), single_ne hq.2.2, refsTR_out hq.1 hq.2.1])
      ⟨by decide, by decide⟩)
    rfl rfl rfl rfl rfl (objAt₂ (q := (0x1300, pairTR)) (by decide))

theorem own20 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single 0x1300) (fun q => pairTR.2.refs.count q) S19 S20 .idle :=
  own_alloc W Ψ step20_alloc
    (fun q => by
      by_cases e : q = 0x1300
      · subst e; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_ext [t, 0x1200, 0x1300] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldL_out hq.1 (by simp [hq.2.2]), single_ne hq.2.2, refsTR_out hq.1 hq.2.1])
      ⟨by decide, by decide⟩)
    (fun _ _ h0 h1 => (noNew h0 h1).elim) rfl

theorem step20 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single 0x1300) (fun q => pairTR.2.refs.count q) S19 S20 .idle c19 c20 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .retireFinal, c19, rfl, rfl, rfl,
    rfl, rfl, step20_alloc, rawKept_of (by decide), rfl, rfl, 0x1300, t, 0x1200, pairTR, rfl, rfl,
    rfl, rfl, rfl, (by decide : (0x1300, pairTR.extent) ∈ [bs]),
    keepsBut_of [] (by decide) (fun _ h => by cases h), rfl⟩⟩

/-! ## 21. Its slot 0 dropped -/

theorem env21 : EnvPrimX A (single t) (fun _ => 0) S20.g S21.g :=
  dec_env (mt := 1) rfl rcT₂ (heldL_dec 2 [0x1200]) (inv_of (by decide))

theorem own21 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single t) (fun _ => 0) S20 S21 .idle :=
  own_prim W Ψ env21 (fun q => by
      by_cases e : q = t
      · subst e; rw [single_self]; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_dec 1 [0x1200]) (access_t fun _ _ => rfl) rfl

theorem step21 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single t) (fun _ => 0) S20 S21 .idle c20 c21 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .fin0 .whole, c20, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env21, tObj, 0, rfl, rfl, .inr rfl, (setRc_t rfl).symm⟩,
    rfl⟩⟩

/-! ## 22. The zero retired -/

theorem step22_alloc : AllocStep A (single 0x1200) (fun q => rObj.2.refs.count q) S21.g S22.g :=
  .retire (p := 0x1200) (o := rObj) rfl rfl (by decide) (by decide) (StaleOnly.nil _)
    (fun _ h => by cases h)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _; rw [retire_ofList]; rfl) rfl
    (heldL_ext [t, 0x1200] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      change heldL 2 [0x1200] q + _ - _ = 0
      rw [heldL_out hq.1 (by simp [hq.2]), single_ne hq.2, show rObj.2.refs = [] by decide]; rfl)
      ⟨by decide, by decide⟩)
    rfl rfl rfl rfl rfl (objAt₂ (q := (0x1200, rObj)) (by decide))

theorem own22 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single 0x1200) (fun q => rObj.2.refs.count q) S21 S22 .idle :=
  own_alloc W Ψ step22_alloc
    (fun q => by
      by_cases e : q = 0x1200
      · subst e; decide
      · rw [single_ne e]; exact Nat.zero_le _)
    (heldL_ext [t, 0x1200] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldL_out hq.1 (by simp [hq.2]), single_ne hq.2, show rObj.2.refs = [] by decide]; rfl)
      ⟨by decide, by decide⟩)
    (fun _ _ h0 h1 => (noNew h0 h1).elim) rfl

theorem step22 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (single 0x1200) (fun q => rObj.2.refs.count q) S21 S22 .idle c21 c22 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .retireZero, c21, rfl, rfl, rfl,
    rfl, rfl, step22_alloc,
    fun blk hb _ => by
      rw [show c21.rawBlocks = [bs] from rfl, List.mem_singleton] at hb; subst hb
      exact ⟨by decide, by decide, tok_iff (by decide), fun _ _ _ => rfl⟩,
    0x1200, rObj, 9, bigNatBytes 0, rfl, rfl, rfl, rfl, (by decide : (0x1200, rObj.extent) ∈ [br, bs]),
    keepsBut_of [t] (by decide) (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact keeps_of (single_ne (by decide)) (by decide) rfl (by decide) (by decide)
        fun _ _ _ _ _ => rfl),
    rfl⟩⟩

/-! ## 23. The zero linked -/

theorem w23 : WritesOnly (readerOf img₂) (readerOf img₃) (0x1200 + 0) 8 := by
  rw [show img₂ = (l₁ ++ [(0x1100, qObj)]) ++ (0x1200, rObj) :: [(0x1300, pairTR)] from rfl,
    show img₃ = (l₁ ++ [(0x1100, qObj)]) ++ (0x1200, rZ) :: [(0x1300, pairTR)] from rfl]
  exact readerOf_swap _ _ 0x1200 rObj rZ 0 8 (by decide) (agree_of (by decide) (by decide))

/-- The zero's header word: count 1, `m_cs_sz` 0, element size 1, the
scalar-array tag. -/
abbrev wZ : Nat := 1 + 2 ^ 48 + Layout.tagScalarArray * 2 ^ 56

theorem step23_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S22.g S23.g :=
  .init (p := 0x1200) (n := 33) (q := 0x1200 + 0) (m := 8) (by decide) (by decide)
    (by decide) (by decide) rfl w23 rfl rfl rfl rfl rfl rfl

theorem own23 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) S22 S23 .idle :=
  own_alloc W Ψ step23_alloc (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1) rfl

theorem step23 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (fun _ => 0) S22 S23 .idle c22 c23 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .linkZero, c22, rfl, rfl, rfl,
    rfl, rfl, step23_alloc,
    keepsBut_of [t] (by decide) (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact keeps_of rfl rfl rfl rfl rfl (bytes_below w23 fun o ho => by
        rw [show LeanHeap.ofList lT t = some tObj from rfl] at ho; cases ho; decide)),
    0x1200, 33, wZ, rfl, (by decide : br ∈ [br, bs]), (by decide : br ∈ [br, bs]),
    fun blk hb hx => by
      rw [show c22.rawBlocks = [bs, br] from rfl] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hx
      rcases hb with rfl | rfl
      · exact ⟨by decide, by decide, tok_iff (by decide), fun x h1 _ => w23 x (.inr (by
          have h1' : 0x1300 ≤ x := h1
          omega))⟩
      · exact absurd rfl hx,
    rfl, w23, by decide, by decide, rfl, rfl, rfl, rfl⟩⟩

/-! ## 24–25. The pair's block freed, then the zero's -/

theorem step24_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S23.g S24.g :=
  .free (p := 0x1300) (n := 24) (.inl (by decide)) (by decide) rfl (fun _ _ => rfl) rfl rfl rfl rfl
    rfl rfl

theorem own24 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) S23 S24 .idle :=
  own_alloc W Ψ step24_alloc (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1) rfl

theorem step24 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (fun _ => 0) S23 S24 .idle c23 c24 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .freeFinal, c23, rfl, rfl, rfl,
    rfl, rfl, step24_alloc, fun _ => rfl, fun _ => rfl, rfl,
    keepsBut_of [t] (by decide) (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact keeps_same rfl rfl),
    0x1300, 24, rfl,
    fun blk hb hx => by
      rw [show c23.rawBlocks = [bs, br] from rfl] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hx
      rcases hb with rfl | rfl
      · exact absurd rfl hx
      · exact ⟨by decide, by decide, tok_iff (by decide), fun _ _ _ => rfl⟩,
    rfl, rfl, rfl⟩⟩

theorem step25_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S24.g S25.g :=
  .free (p := 0x1200) (n := 33) (.inl (by decide)) (by decide) rfl (fun _ _ => rfl) rfl rfl rfl rfl
    rfl rfl

theorem own25 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) S24 S25 .idle :=
  own_alloc W Ψ step25_alloc (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1) rfl

theorem step25 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (fun _ => 0) S24 S25 .idle c24 c25 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .freeZero, c24, rfl, rfl, rfl,
    rfl, rfl, step25_alloc, fun _ => rfl, fun _ => rfl, rfl,
    keepsBut_of [t] (by decide) (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact keeps_same rfl rfl),
    rfl, 0x1200, 33, rfl, rawKept_of (by decide), rfl, rfl, rfl⟩⟩

/-! ## 1–3. The prefix: `GcdProv`'s steps at this word -/

theorem step1 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (single t) (sN 0) (sN 1) .idle c0 c1 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refA .skip, c0, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retain_env 0 inv₁, ⟨tObj, rfl, .inl rfl⟩, inc_t⟩, rfl⟩⟩

theorem step2 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun _ => 0) (single t) (sN 1) (sN 2) .idle c1 c2 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refB .skip, c1, rfl, rfl, rfl, t, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, retain_env 1 inv₂, ⟨tObj, rfl, .inl rfl⟩, inc_t⟩, rfl⟩⟩

theorem step3 (W : List Nat) :
    GcdStep A Q 0 hf gA W .idle (fun q => pairTT.2.refs.count q) (single 0x1000) (sN 2) s₃ .idle
      c2 c3 :=
  ⟨by unfold GcdRoles; decide, .inl ⟨[], .adoptState, c2, rfl, rfl, rfl, rfl, rfl, rfl,
    rawKept_of (by decide), 0x1000, t, t, hP, rfl, rfl, by decide,
    keepsBut_of [] (by decide) (fun _ h => by cases h), ⟨adopt_alloc, rfl, rfl⟩, rfl, rfl⟩⟩

/-- `GcdProv`'s state after the adoption is the trace's `S3`. -/
theorem s3_eq : s₃ = S3 := by
  have hV : V₃ = ⟨.ofList ((0x1000, pairTT) :: lT), [], b0 :: bT⟩ := by
    unfold V₃ V₀; rw [publish_ofList]; rfl
  have hh : (fun q => heldOf [(t, 3)] q + single 0x1000 q - pairTT.2.refs.count q) = heldL 1 [0x1000] :=
    (heldL_ext [t, 0x1000] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldOf_cons_ne hq.1, single_ne hq.2, pairTT_refs,
        List.count_eq_zero.2 (by simp [hq.1])]; rfl)
      ⟨by decide, by decide⟩).symm
  have hm : (fun q => heldOf [(t, 2)] q + single 0x1000 q - pairTT.2.refs.count q) = heldL 0 [0x1000] :=
    (heldL_ext [t, 0x1000] (by decide) (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [heldOf_cons_ne hq.1, single_ne hq.2, pairTT_refs,
        List.count_eq_zero.2 (by simp [hq.1])]; rfl)
      ⟨by decide, by decide⟩).symm
  have hk : (fun b => (b = ((0x1000 : Nat), (24 : Nat)) ∨ b ∉ [((0x1000 : Nat), (24 : Nat))] ++ []) ∧
      b ∈ raw₃ ++ []) = (· ∈ ([] : List (Nat × Nat))) :=
    funext fun b => propext ⟨fun h => by simp [raw₃] at h, fun h => by cases h⟩
  unfold s₃ S3 rs rsH gsH
  rw [hV, hh, hm, hk]
  rfl

/-! ## The edges, as the trace's -/

section Spine

variable (Ψ : RetPolicy) (W : List Nat)

theorem e1 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c0) (fun _ => 0) (single t) (sN 0) (sN 1) (.idle, c1) :=
  ⟨retain_own 0 inv₁ W Ψ, step1 W⟩
theorem e2 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c1) (fun _ => 0) (single t) (sN 1) (sN 2) (.idle, c2) :=
  ⟨retain_own 1 inv₂ W Ψ, step2 W⟩
theorem e3 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c2) (fun q => pairTT.2.refs.count q) (single 0x1000)
    (sN 2) S3 (.idle, c3) :=
  s3_eq ▸ ⟨adopt_own W Ψ, step3 W⟩
theorem e4 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c3) (single 0x1000) (fun q => pairTT.2.refs.count q)
    S3 S4 (.idle, c4) := ⟨own4 W Ψ, step4 W⟩
theorem e5 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c4) (fun _ => 0) (fun _ => 0) S4 S5 (.idle, c5) :=
  ⟨own5 W Ψ, step5 W⟩
theorem e6 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c5) (fun _ => 0) (single t) S5 S6 (.idle, c6) :=
  ⟨own6 W Ψ, step6 W⟩
theorem e7 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c6) (single t) (fun _ => 0) S6 S7 (.idle, c7) :=
  ⟨own7 W Ψ, step7 W⟩
theorem e8 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c7) (single t) (fun _ => 0) S7 S8 (.idle, c8) :=
  ⟨own8 W Ψ, step8 W⟩
theorem e15 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c8) (single 0x1300) (fun q => resObj.2.refs.count q)
    S14 S15 (.idle, c15) := ⟨own15 W Ψ, step15 W⟩
theorem e16 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c15) (single 0x1100) (fun _ => 0) S15 S16 (.idle, c16) :=
  ⟨own16 W Ψ, step16 W⟩
theorem e17 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c16) (fun _ => 0) (fun _ => 0) S16 S17 (.idle, c17) :=
  ⟨own17 W Ψ, step17 W⟩
theorem e18 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c17) (fun q => pairTR.2.refs.count q) (single 0x1300)
    S17 S18 (.idle, c18) := ⟨own18 W Ψ, step18 W⟩
theorem e19 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c18) (fun _ => 0) (single t) S18 S19 (.idle, c19) :=
  ⟨own19 W Ψ, step19 W⟩
theorem e20 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c19) (single 0x1300) (fun q => pairTR.2.refs.count q)
    S19 S20 (.idle, c20) := ⟨own20 W Ψ, step20 W⟩
theorem e21 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c20) (single t) (fun _ => 0) S20 S21 (.idle, c21) :=
  ⟨own21 W Ψ, step21 W⟩
theorem e22 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c21) (single 0x1200) (fun q => rObj.2.refs.count q)
    S21 S22 (.idle, c22) := ⟨own22 W Ψ, step22 W⟩
theorem e23 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c22) (fun _ => 0) (fun _ => 0) S22 S23 (.idle, c23) :=
  ⟨own23 W Ψ, step23 W⟩
theorem e24 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c23) (fun _ => 0) (fun _ => 0) S23 S24 (.idle, c24) :=
  ⟨own24 W Ψ, step24 W⟩
theorem e25 : GcdOwnE A Ψ Q Q 0 hf gA W (.idle, c24) (fun _ => 0) (fun _ => 0) S24 S25 (.idle, c25) :=
  ⟨own25 W Ψ, step25 W⟩

end Spine

/-! ## The trace -/

/-- The steps up to the adoption's cut (3). -/
def trA : List RunStep :=
  [⟨true, fun _ => 0, single t, sN 1⟩, ⟨true, fun _ => 0, single t, sN 2⟩,
    ⟨true, fun q => pairTT.2.refs.count q, single 0x1000, S3⟩]

/-- From there to the readoption's cut (18). -/
def trB : List RunStep :=
  [⟨true, single 0x1000, fun q => pairTT.2.refs.count q, S4⟩, ⟨true, fun _ => 0, fun _ => 0, S5⟩,
    ⟨true, fun _ => 0, single t, S6⟩, ⟨true, single t, fun _ => 0, S7⟩,
    ⟨true, single t, fun _ => 0, S8⟩, ⟨true, fun _ => 0, fun _ => 0, S9⟩,
    ⟨true, fun _ => 0, fun _ => 0, S10⟩, ⟨true, fun _ => 0, fun _ => 0, S11⟩,
    ⟨true, fun q => qObj.2.refs.count q, single 0x1100, S12⟩,
    ⟨true, fun q => rObj.2.refs.count q, single 0x1200, S13⟩,
    ⟨true, fun q => resObj.2.refs.count q, single 0x1300, S14⟩,
    ⟨true, single 0x1300, fun q => resObj.2.refs.count q, S15⟩,
    ⟨true, single 0x1100, fun _ => 0, S16⟩, ⟨true, fun _ => 0, fun _ => 0, S17⟩,
    ⟨true, fun q => pairTR.2.refs.count q, single 0x1300, S18⟩]

/-- From there to the end (25). -/
def trC : List RunStep :=
  [⟨true, fun _ => 0, single t, S19⟩, ⟨true, single 0x1300, fun q => pairTR.2.refs.count q, S20⟩,
    ⟨true, single t, fun _ => 0, S21⟩, ⟨true, single 0x1200, fun q => rObj.2.refs.count q, S22⟩,
    ⟨true, fun _ => 0, fun _ => 0, S23⟩, ⟨true, fun _ => 0, fun _ => 0, S24⟩,
    ⟨true, fun _ => 0, fun _ => 0, S25⟩]

def tr : List RunStep := trA ++ trB ++ trC

theorem tr_length : tr.length = 25 := rfl

/-- Nothing is ever pending: the spine's guards hold vacuously. -/
theorem gC {s s₁ : RunState} (h : s.g.pend = []) :
    ∀ a, 0 < s.g.pend.count (.staleCheck 0 a) →
      s₁.g.pend.count (.staleCheck 0 a) < s.g.pend.count (.staleCheck 0 a) :=
  fun a ha => by rw [h] at ha; exact absurd ha (Nat.lt_irrefl 0)

theorem gW {s s₁ : RunState} {W : List Nat} (h : s.g.pend = []) :
    (∃ w ∈ s.g.writers, w.dst ∈ W) → s₁.g.pend ≠ s.g.pend :=
  fun ⟨w, hw, _⟩ => by simp [GState.writers, h] at hw

theorem gS {s s₁ : RunState} {W : List Nat} (h : s.g.pend = []) :
    (∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck 0 a)) →
      s₁.g.writers ≠ s.g.writers :=
  fun ⟨w, hw, _⟩ => by simp [GState.writers, h] at hw

abbrev Own (Ψ : RetPolicy) := GcdOwnE A Ψ Q Q 0 hf gA
abbrev Env := GcdEnvE 0

theorem spineA (Ψ : RetPolicy) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, c0) s₀ trA
      (.idle, c3) :=
  .own (e1 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e2 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e3 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .done _ _ _

theorem spineB (Ψ : RetPolicy) (W : List Nat) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf W (.idle, c3) S3 trB
      (.idle, c18) :=
  .own (e4 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e5 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e6 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e7 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e8 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e9 _ Ψ) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e10 _ Ψ) (gC rfl) (gW rfl) (gS rfl) <| .own (e11 _ Ψ) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e12 _ Ψ) (gC rfl) (gW rfl) (gS rfl) <| .own (e13 _ Ψ) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e14 _ Ψ) (gC rfl) (gW rfl) (gS rfl) <| .own (e15 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e16 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e17 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e18 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .done _ _ _

theorem spineC (Ψ : RetPolicy) (W : List Nat) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf W (.idle, c18) S18 trC
      (.idle, c25) :=
  .own (e19 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e20 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e21 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e22 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e23 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .own (e24 Ψ _) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e25 Ψ _) (gC rfl) (gW rfl) (gS rfl) <| .done _ _ _

/-- The trace up to the readoption's cut. -/
theorem spineAB (Ψ : RetPolicy) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, c0) s₀
      (trA ++ trB) (.idle, c18) :=
  GRunS.SeqOn.append_iff.mpr ⟨_, spineA Ψ, spineB Ψ _⟩

/-- **The whole run's spine**, from the word's start to the final cursor. -/
theorem spine (Ψ : RetPolicy) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, c0) s₀ tr
      (.idle, GcdCursor.final (some t)) :=
  c25_final ▸ GRunS.SeqOn.append_iff.mpr ⟨_, spineAB Ψ, spineC Ψ _⟩

/-- **The result**: `t`, the `Nat` `gcd (2 ^ 63) (2 ^ 63)`, reserved. -/
theorem ret : GcdReturn gA s₀ tr (some t) t := by
  have hg : Nat.gcd gA.xa gA.xb = 2 ^ 63 := Nat.gcd_self _
  refine ⟨?_, ?_⟩
  · rw [hg, show (RunStep.last s₀ tr).g.V.heap = LeanHeap.ofList lT from rfl]
    unfold IsNat
    simp only [show ¬ SmallNat (2 ^ 63) from by decide, ↓reduceIte]
    exact ⟨⟨by decide, _, _, rfl, rfl, rfl⟩, by decide⟩
  · rw [hg]; simp only [show ¬ SmallNat (2 ^ 63) from by decide, ↓reduceIte]

/-- **The gcd call's full trace** at `gcd t t`, `2 ^ 63`: entry, word,
spine, result. -/
theorem trace (Ψ : RetPolicy) : GcdTraceOn A Ψ Q Q 0 hf gA t s₀ tr [] word :=
  ⟨entry₀, expands, some t, spine Ψ, ret⟩

/-! ## The theorems on it -/

theorem target : gA.target = some t := by decide

/-- **`GcdTraceOn.embed_disc`**: the run embeds, at the reservation. -/
theorem embed (Ψ : RetPolicy) :
    ∃ ro log, GcdEmbedded A Ψ Q 0 hf gA t s₀ tr word ro log ∧ GcdReturn gA s₀ tr ro t :=
  (trace Ψ).embed_disc disc target rfl rfl

/-- **`GcdTraceOn.holders_charged`**: the provenance at every cut. -/
theorem charged (Ψ : RetPolicy) :
    ∃ ro log, GcdEmbedded A Ψ Q 0 hf gA t s₀ tr word ro log ∧ GcdReturn gA s₀ tr ro t ∧
      GcdCharged gA t [] (.idle, GcdCursor.start word, []) s₀ ∧
      GcdChargedCuts A Ψ Q 0 hf gA t s₀ tr word ro log :=
  (trace Ψ).holders_charged disc target rfl rfl

/-- The charged spine carries the provenance to its end. -/
theorem charged_end {Ψ : RetPolicy} {W : List Nat} {x xₑ : PhaseR × GcdCursor × List TempEv}
    {s : RunState} {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdChargedOwnE A Ψ Q 0 hf gA t)
      (GcdChargedEnvE 0 gA t) Q (fun _ => False) 0 hf W x s tr xₑ)
    (hc : GcdCharged gA t W x s) : GcdCharged gA t (GRunS.endW W s tr) xₑ (RunStep.last s tr) := by
  induction h with
  | done => exact hc
  | own step _ _ _ _ ih => exact ih step.2.2.2
  | env _ frame _ ih => exact ih frame.2.2.2

/-- The provenance at the end of a supplied spine from `s₀` and the
starting cursor (`holder₃` and `holder₁₈` supply the trace's prefixes
`spineA` and `spineAB`). -/
theorem charged_at (Ψ : RetPolicy) {trP : List RunStep} {c : GcdCursor}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, c0) s₀ trP
      (.idle, c)) :
    ∃ log, GcdCharged gA t (GRunS.endW [] s₀ trP) (.idle, c, log) (RunStep.last s₀ trP) := by
  obtain ⟨hI₀, hT₀⟩ := GcdInvCore.start (Q := Q) (hf := hf) entry₀ expands disc target rfl
  have hG₀ : TempRunOn.Good Q (fun _ => False) hf t scalarInv [] s₀ (gcdT gA t c0 s₀) [] := by
    rw [show c0 = GcdCursor.start word from rfl, hT₀]
    exact TempRunOn.Good.start disc ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := 0)
      (Φ := PhaseR) (relOf := relOfR)).init disc)
  obtain ⟨log, hc, -⟩ := GcdChargedCuts.of_inv (Q := Q) (hf := hf) entry₀ target (show Q t from rfl)
    h [] hI₀ hG₀
  exact ⟨[] ++ log, charged_end hc (GcdCharged.of_good hI₀ hG₀)⟩

/-- **Non-vacuity at the adoption's cut (3)**: the state pair `[t, t]`
is a tracked holder, and `GcdCharged.holder_pos` charges its two slots. -/
theorem holder₃ (Ψ : RetPolicy) :
    gcdHolders t c3 = [0x1000] ∧ ∃ log, GcdCharged gA t [] (.idle, c3, log) S3 ∧
      ((if t = t then 1 else 0) + (if t = t then 1 else 0) : Int) ≤ tempExcess (log.map TempEv.kind) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨log, he⟩ := charged_at Ψ (spineA Ψ)
  have hW : GRunS.endW [] s₀ trA = [] := he.1
  rw [hW] at he
  exact ⟨log, he, he.holder_pos (GcdEntry.target_not_scalar entry₀ target) rfl (.inl rfl)
    (h := hP) rfl⟩

/-- **Non-vacuity past the loop body, at the readoption's cut (18)**: the
new state `[t, rem]` is a tracked holder, and `GcdCharged.holder_pos`
charges its slot 0. -/
theorem holder₁₈ (Ψ : RetPolicy) :
    gcdHolders t c18 = [0x1300] ∧ ∃ log, GcdCharged gA t [] (.idle, c18, log) S18 ∧
      ((if t = t then 1 else 0) + (if 0x1200 = t then 1 else 0) : Int) ≤
        tempExcess (log.map TempEv.kind) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨log, he⟩ := charged_at Ψ (spineAB Ψ)
  have hW : GRunS.endW [] s₀ (trA ++ trB) = [] := he.1
  rw [hW] at he
  exact ⟨log, he, he.holder_pos (GcdEntry.target_not_scalar entry₀ target) rfl (.inl rfl)
    (h := hP) rfl⟩

/-- The cuts are the trace's: its first 3 and 18 steps. -/
theorem cuts : tr.take 3 = trA ∧ tr.take 18 = trA ++ trB := ⟨rfl, rfl⟩

end LeanObjectModelTests.GcdWitness
