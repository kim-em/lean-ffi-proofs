/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv

/-!
# A kit for concrete traces (DEC-TRACE-WITNESS, DEC-PROVENANCE, GCD-TRACE-WITNESS)

Two families of states. The decimal one (`heapOf`, `heldL`, `gs`, `rs`):
the states, holdings, adoptions, frames, count updates of `a` and fill
writers shared by
`tests/LeanObjectModelTests/DecWitness.lean` and
`tests/LeanObjectModelTests/DecCharged.lean`, over `a`'s object at its
count (`ao`, at `0x40`) and the cuts' reader family (`rdf`). The facts
about them the count lemmas need are `Arg ao rdf`: the count word holds
the count, a count update rewrites only it, and the reader below `a`'s
end does not depend on the family's first index. The generic one
(`gsH`, `rsH`, holdings `heldB`), in the section *Generic trace lemmas*,
over any heap list, image list and holdings, with the lemmas both use:
readers and views of heap lists, count words at 0, own edges, padding,
frames, the gcd call's cursor frames and private edges, and the spines'
sequencing guards; used by the decimal sections after it and by
`tests/LeanObjectModelTests/GcdWitness.lean` and
`tests/LeanObjectModelTests/GcdNewtonWitness.lean`. Test definitions
only.
-/

namespace LeanObjectModelTests.DecTraceKit

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

abbrev A : AddrProfile := .aarch64_va48

section Defs

variable (ao : Int → Obj) (rdf : Nat → Int → ByteReader)

def heapOf (rc : Int) (l : List (Nat × Obj)) : LeanHeap := .ofList ((0x40, ao rc) :: l)

def heldL (n : Nat) (l : List (Nat × Obj)) : Nat → Nat := heldOf ((0x40, n) :: l.map fun q => (q.1, 1))

def gs (rc : Int) (ha : Nat) (l : List (Nat × Obj)) (R B : List (Nat × Nat)) (pre : Nat)
    (pd : List PendingOp) : GState :=
  ⟨⟨heapOf ao rc l, R, B⟩, rdf pre rc, heldL ha l, [], [], [], R, [], [], pd⟩

def rs (rc : Int) (ha ma : Nat) (l : List (Nat × Obj)) (R B : List (Nat × Nat)) (pre : Nat)
    (pd : List PendingOp) (w : Option Nat) : RunState :=
  ⟨gs ao rdf rc ha l R B pre pd, fun q => if w = some q then 0 else heldL ma l q, (· ∈ R), fun _ => False, none⟩

/-- The facts about `a`'s object and the reader family the count lemmas use. -/
structure Arg : Prop where
  rc : ∀ r, (ao r).1.rc = r
  set : ∀ r r', (({ (ao r).1 with rc := r' }, (ao r).2) : Obj) = ao r'
  writes : ∀ k r r', WritesOnly (rdf k r) (rdf k r') 0x40 4
  word : ∀ k r, BytesAt (rdf k r) 0x40 (rcBytes r)
  ext : ∀ r, Layout.hdrSize ≤ (ao r).extent
  low : ∀ k k' r x, x < 0x40 + (ao r).extent → rdf k' r x = rdf k r x

end Defs

/-- The fill writers. -/
def wr (dst n done : Nat) : List PendingOp := [.writer (decFillW dst n done)]

/-- What an adoption reads: the object encoded at once, or (the fill's
destination) its size word ahead of it. -/
def AdoptReads (rd : ByteReader) (p : Nat) (o : Obj) : Prop :=
  ObjAt A rd p o ∧ ZeroPadded rd p o ∨
    ∃ cap rd₀, o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt rd (p + Layout.offSize) n) ∧
      WritesOnly rd₀ rd (p + Layout.offSize) 8 ∧ ObjAt A rd₀ p o ∧ ZeroPadded rd₀ p o

/-! ## Generic trace lemmas

Over any heap list, image list and holdings: readers of image lists and
the views of heap lists, the generic run state `rsH` and holdings
`heldB`, views checked against their bytes, count words at 0, own edges
between generic states, frames of writes, padding, checked heap lists,
byte windows and alignment, the gcd call's cursor frames and private
edges, and the spines' sequencing guards. Used by the decimal sections
below and by `tests/LeanObjectModelTests/GcdWitness.lean` and
`tests/LeanObjectModelTests/GcdNewtonWitness.lean`. -/

section Generic

/-! ### Holdings and heap-list lookups -/

/-- Two functions agreeing on a list and off it are equal. -/
theorem fun_eq_on {f g : Nat → Nat} (S : List Nat) (h1 : ∀ q ∈ S, f q = g q)
    (h2 : ∀ q, q ∉ S → f q = g q) : f = g :=
  funext fun q => if h : q ∈ S then h1 q h else h2 q h

/-- The head entry of a heap list. -/
theorem lookup_self {l : List (Nat × Obj)} {p : Nat} {o : Obj} :
    LeanHeap.ofList ((p, o) :: l) p = some o := by
  simp [LeanHeap.ofList, List.lookup]

theorem heldOf_cons_ne {l : List (Nat × Nat)} {p q v : Nat} (h : q ≠ p) :
    heldOf ((p, v) :: l) q = heldOf l q := by
  simp [heldOf, List.lookup, beq_false_of_ne h]

theorem heldOf_cons_self {l : List (Nat × Nat)} {p v : Nat} : heldOf ((p, v) :: l) p = v := by
  simp [heldOf, List.lookup]

theorem heldOf_not_mem {l : List (Nat × Nat)} {q : Nat} (h : q ∉ l.map (·.1)) : heldOf l q = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, v⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [heldOf_cons_ne h.1]; exact ih h.2

theorem lookup_none {l : List (Nat × Obj)} {x : Nat} (h : x ∉ l.map (·.1)) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨b, v⟩ := y
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [List.lookup, beq_false_of_ne h.1, ih h.2]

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

/-- An object of a checked image is encoded where it stands. -/
theorem objAt_img {img : List (Nat × Obj)} (hnd : (img.map (·.1)).Nodup) (hl : HeapListOK A img)
    {q : Nat × Obj} (hq : q ∈ img) : ObjAt A (readerOf img) q.1 q.2 := by
  obtain ⟨hok, hwf, hen⟩ := hl.1 q hq
  exact .of_encode hok hwf hen (readerOf_bytesAt hnd (fun r hr => (hl.1 r hr).2.1) hl.2.2 hq)

/-! ### Generic states

The generic state `rsH l P B img raw m h`: the live objects `l`, pending
blocks `P`, blocks `B`, the reader `readerOf img`, the raw blocks `raw`
(the call's tokens), the call holding `m` and the threads together `h`;
no ledger entry, deletion, mark or pending operation. Holdings are
`heldB base os`, a first-match lookup: the counts `base` of the
distinguished objects (the operands), then one reference to each address
of `os` not in `base`, counted once however often it is repeated. -/

def gsH (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (img : List (Nat × Obj))
    (raw : List (Nat × Nat)) (h : Nat → Nat) : GState :=
  ⟨⟨.ofList l, P, B⟩, readerOf img, h, [], [], [], raw, [], [], []⟩

def rsH (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (img : List (Nat × Obj))
    (raw : List (Nat × Nat)) (m h : Nat → Nat) : RunState :=
  ⟨gsH l P B img raw h, m, (· ∈ raw), fun _ => False, none⟩

/-- Holdings as a first-match lookup (`heldOf`): an entry of `base`
shadows a later one at the same address, and a repeated address of `os`
still counts once, so aliased entries must be combined by the caller. -/
def heldB (base : List (Nat × Nat)) (os : List Nat) : Nat → Nat :=
  heldOf (base ++ os.map fun q => (q, 1))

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

/-- An entry `(p, v)` inserted after `base` leaves the lookup at any
`z ≠ p` unchanged. -/
theorem heldOf_skip {base L : List (Nat × Nat)} {p z v : Nat} (h : z ≠ p) :
    heldOf (base ++ (p, v) :: L) z = heldOf (base ++ L) z := by
  induction base with
  | nil => exact heldOf_cons_ne h
  | cons b bs ih =>
    obtain ⟨a, w⟩ := b
    by_cases e : z = a
    · subst e; simp only [List.cons_append]; rw [heldOf_cons_self, heldOf_cons_self]
    · simp only [List.cons_append]; rw [heldOf_cons_ne e, heldOf_cons_ne e]; exact ih

/-- An adoption's holdings: one more reference to a fresh address. -/
theorem heldB_cons {bs : List (Nat × Nat)} {os : List Nat} {p : Nat} (hb : p ∉ bs.map (·.1))
    (hos : p ∉ os) : heldB bs (p :: os) = fun z => heldB bs os z + single p z - 0 := by
  funext z
  by_cases e : z = p
  · subst e
    rw [Nat.sub_zero, heldB_os hb List.mem_cons_self, heldB_out hb hos, single_self]
  · rw [single_ne e, Nat.add_zero, Nat.sub_zero]
    unfold heldB
    rw [List.map_cons, heldOf_skip e]

/-- The holdings after a step, from the holdings at each named address:
both sides vanish off `S`. -/
theorem heldB_ext {f : Nat → Nat} {bs : List (Nat × Nat)} {os : List Nat} (S : List Nat)
    (hS : ∀ q ∈ S, f q = heldB bs os q) (hout : ∀ q, q ∉ S → f q = 0)
    (hsup : (∀ b ∈ bs, b.1 ∈ S) ∧ ∀ q ∈ os, q ∈ S) : heldB bs os = f :=
  fun_eq_on S (fun q h => (hS q h).symm) fun q h => by
    rw [hout q h]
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

/-! ### Views consistent with their bytes -/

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

/-! ### Count words at 0

A persistent object's (count 0) count word: read, never written. Stated
for any address `a` and object `o` at count 0. -/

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
  have h := LeanHeap.setRc_self hV
  rw [hrc] at h
  rw [hrc, hf, h]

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

/-! ### Own edges between generic states -/

section Own

variable {l l' : List (Nat × Obj)} {P P' B B' raw raw' : List (Nat × Nat)}
  {img img' : List (Nat × Obj)}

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
    (fun x o h0 h1 => .inl (reads x o h0 h1)) (stQH hQ) rfl (GState.callIdle_nil rfl) rfl rfl rfl⟩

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
  .inl ⟨rfl, rfl, .prim step (stQH hQ) hc hm access rfl rfl (GState.callIdle_nil rfl) rfl rfl⟩

/-- What an edge keeps of an address: its count, holdings and bytes. -/
theorem keeps_ofH {m m₂ h h₂ c p : Nat → Nat} {q : Nat} (hc : c q = 0) (hp : p q = 0)
    (hh : LeanHeap.ofList l' q = LeanHeap.ofList l q) (hm : m₂ q = m q) (hd : h₂ q = h q)
    (hr : ∀ o, LeanHeap.ofList l q = some o → ∀ x, q ≤ x → x < q + o.extent →
      readerOf img' x = readerOf img x) :
    DecKeeps c p (rsH l P B img raw m h) (rsH l' P' B' img' raw' m₂ h₂) q :=
  ⟨hc, hp, hh, hm, hd, hr, rfl⟩

/-- A view of a heap list is apart from a range when each of its
objects, pending blocks and blocks is. -/
theorem apart_of {p n : Nat}
    (hl : ∀ q ∈ l, p + n ≤ q.1 ∨ q.1 + q.2.extent ≤ p)
    (hP : ∀ b ∈ P, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p) (hB : ∀ b ∈ B, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p) :
    (AllocView.mk (.ofList l) P B).Apart p n :=
  ⟨fun a o h => hl (a, o) (mem_of_lookup h), hP, hB⟩

end Own

/-! ### Heap lists, fields and frames of writes -/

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

theorem le_held {f g : Nat → Nat} (S : List Nat) (hS : ∀ q ∈ S, f q ≤ g q) (hout : ∀ q, q ∉ S → f q = 0) :
    ∀ q, f q ≤ g q := fun q => by
  by_cases h : q ∈ S
  · exact hS q h
  · rw [hout q h]; exact Nat.zero_le _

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

/-- **What a publication adds**: an address absent before and present
after, the heaps agreeing away from `p`, is `p` holding the published
object. -/
theorem fresh_eq {H H' : LeanHeap} {p x : Nat} {o o' : Obj} (hH : ∀ y, y ≠ p → H' y = H y)
    (hp : H' p = some o) (h0 : H x = none) (h1 : H' x = some o') : x = p ∧ o' = o := by
  by_cases e : x = p
  · subst e; rw [hp] at h1; cases h1; exact ⟨rfl, rfl⟩
  · rw [hH x e, h0] at h1; cases h1

/-- **What an adoption onto a heap list reads**: its new object, encoded
and padded where it stands. -/
theorem reads_cons {rd : ByteReader} {l : List (Nat × Obj)} {p : Nat} {o : Obj}
    (hobj : ObjAt A rd p o) (hpad : ZeroPadded rd p o) :
    ∀ x o', LeanHeap.ofList l x = none → LeanHeap.ofList ((p, o) :: l) x = some o' →
      ObjAt A rd x o' ∧ ZeroPadded rd x o' := fun x o' h0 h1 => by
  obtain ⟨rfl, rfl⟩ := fresh_eq (H := LeanHeap.ofList l) (H' := LeanHeap.ofList ((p, o) :: l))
    (p := p) (o := o) (fun _ e => lookup_cons_ne e) lookup_self h0 h1
  exact ⟨hobj, hpad⟩

/-! Padding: only constructors pad, and one without scalar bytes does not. -/

theorem zp_array {rd : ByteReader} {p cap : Nat} {h : ObjHdr} {es : List Nat} :
    ZeroPadded rd p (h, .array cap es) := fun _ _ e => by cases e

theorem zp_string {rd : ByteReader} {p cap len : Nat} {h : ObjHdr} {d : List UInt8} :
    ZeroPadded rd p (h, .string cap len d) := fun _ _ e => by cases e

theorem zp_sarray {rd : ByteReader} {p cap : Nat} {h : ObjHdr} {d : List UInt8} :
    ZeroPadded rd p (h, .sarray cap d) := fun _ _ e => by cases e

/-- A constructor object without scalar bytes has no padding. -/
theorem zp_ctor {rd : ByteReader} {x : Nat} {h : ObjHdr} {fs : List Nat} :
    ZeroPadded rd x (h, .ctor fs []) := by
  intro objs sc he y h1 h2
  cases he
  simp only [Obj.extent, align8, Layout.ctorObjsOff, List.length_nil] at h1 h2
  omega

/-! ### Checked heap lists, byte windows and alignment -/

/-- A sublist of a checked list, closed under its references, is checked. -/
theorem HeapListOK.sub {l l' : List (Nat × Obj)} (h : HeapListOK A l) (hsub : ∀ x ∈ l', x ∈ l)
    (hrefs : ∀ p ∈ l', ∀ r ∈ p.2.2.refs, (l'.lookup r).isSome) : HeapListOK A l' :=
  ⟨fun p hp => h.1 p (hsub p hp), hrefs, fun p hp q hq => h.2.2 p (hsub p hp) q (hsub q hq)⟩

/-- Two lists differing in one window agree outside it. -/
theorem agree_mid {a x x' c : List UInt8} (ha : a.length = 8) (hx : x.length = 8) (hx' : x'.length = 8) :
    ∀ i, (i < 8 ∨ 8 + 8 ≤ i) → (a ++ (x' ++ c))[i]? = (a ++ (x ++ c))[i]? := by
  intro i hi
  rcases hi with hi | hi
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hx, hx']

/-- Two encodings differing in their header word agree past it. -/
theorem agree_hdr {h h' : ObjHdr} {c : List UInt8} :
    ∀ i, (i < 0 ∨ 0 + 8 ≤ i) → (hdrBytes h' ++ c)[i]? = (hdrBytes h ++ c)[i]? := by
  intro i hi
  have : 8 ≤ i := by omega
  rw [List.getElem?_append_right (by rw [hdrBytes_length]; omega),
    List.getElem?_append_right (by rw [hdrBytes_length]; omega), hdrBytes_length, hdrBytes_length]

theorem align8_mod (n : Nat) : align8 n % 8 = 0 := by unfold align8; omega

/-! ### The gcd call's edges

Cursor frames and the private allocation and adoption edges at any
`GcdArgs` and `GcdCursor`, over the generic states. -/

theorem gcdRawKept_of {cur : GcdCursor} {ex : List (Nat × Nat)} {s s' : RunState}
    (h : ∀ blk ∈ cur.rawBlocks, blk ∈ ex) : GcdRawKept cur ex s s' :=
  fun blk hb hx => absurd (h blk hb) hx

theorem gcdKeepsBut_of {g : GcdArgs} {cur : GcdCursor} {ex : List Nat} {c p : Nat → Nat}
    {s s' : RunState} (K : List Nat) (h : ∀ b ∈ g.heapOps ++ cur.liveAddrs, b ∉ ex → b ∈ K)
    (hk : ∀ b ∈ K, DecKeeps c p s s' b) : GcdKeepsBut g cur ex c p s s' :=
  fun b hb hx => hk b (h b hb hx)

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
    gcdKeepsBut_of K (fun b hb _ => hK b hb) (fun b hb =>
      keeps_ofH rfl rfl rfl rfl rfl fun o ho x hx1 hx2 =>
        hw x (by have := hap b hb o ho; omega)),
    hraw, fun _ _ _ _ => Iff.rfl⟩⟩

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
      obtain ⟨rfl, rfl⟩ := fresh_eq (H := LeanHeap.ofList l) (H' := LeanHeap.ofList ((p, o) :: l)) (p := p) (o := o)
        (fun _ e => lookup_cons_ne e) lookup_self h0 h1
      exact hobj⟩), noWE tid W, rfl,
    gcdKeepsBut_of K (fun b hb _ => hK b hb) (fun b hb => by
      obtain ⟨hbp, hm, hd, hnf⟩ := hkeep b hb
      have hc : o.2.refs.count b = 0 := by
        rw [ObjBody.refs_eq_filter]
        exact List.count_eq_zero.2 fun hr => hnf (List.mem_filter.1 hr).1
      exact keeps_ofH hc (single_ne hbp) (lookup_cons_ne hbp) hm hd fun _ _ _ _ _ => rfl),
    hraw, fun b hb y i =>
      fields_new (fun y hy => lookup_cons_ne hy) hnone
        lookup_self (hkeep b (hK b hb)).2.2.2 y i⟩⟩

/-! ### Sequencing

The guards a spine's own edges carry when no stale check of the call's
is pending, and the edge of a one-edge spine. -/

theorem gChk {s s₁ : RunState} {tid : Nat} (h : ∀ b, PendingOp.staleCheck tid b ∉ s.g.pend) :
    ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
      s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a) := fun a ha =>
  absurd ha (by rw [List.count_eq_zero_of_not_mem (h a)]; exact Nat.lt_irrefl 0)

theorem gSlot {s s₁ : RunState} {tid : Nat} {W : List Nat}
    (h : ∀ b, PendingOp.staleCheck tid b ∉ s.g.pend) :
    (∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck tid a)) →
      s₁.g.writers ≠ s.g.writers := fun _ ⟨a, ha⟩ =>
  absurd ha (by rw [List.count_eq_zero_of_not_mem (h a)]; exact Nat.lt_irrefl 0)

theorem gWnil {s s₁ : RunState} {W : List Nat} (h : s.g.pend = []) :
    (∃ w ∈ s.g.writers, w.dst ∈ W) → s₁.g.pend ≠ s.g.pend := fun ⟨_, hw, _⟩ => by
  simp [GState.writers, h] at hw

/-- `gChk` with nothing pending. -/
theorem gChkNil {s s₁ : RunState} {tid : Nat} (h : s.g.pend = []) :
    ∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
      s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a) :=
  gChk fun _ => by rw [h]; exact List.not_mem_nil

/-- `gSlot` with nothing pending. -/
theorem gSlotNil {s s₁ : RunState} {tid : Nat} {W : List Nat} (h : s.g.pend = []) :
    (∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck tid a)) →
      s₁.g.writers ≠ s.g.writers :=
  gSlot fun _ => by rw [h]; exact List.not_mem_nil

/-- The edge of a one-edge own spine, at any address profile; the proof does
not use the profile. -/
theorem peel {Ap : AddrProfile} {Ψ : RetPolicy} {Φ : Type}
    {OwnE EnvE : List Nat → Φ → (Nat → Nat) → (Nat → Nat) → RunState → RunState → Φ → Prop}
    {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat} {x xₑ : Φ} {c p : Nat → Nat}
    {s s₁ : RunState}
    (h : GRunS.SeqOn Ap Ψ Φ OwnE EnvE Q P tid hf W x s [⟨true, c, p, s₁⟩] xₑ) :
    OwnE W x c p s s₁ xₑ := by
  cases h with
  | own step _ _ _ rest => cases rest; exact step

end Generic

section Lemmas

variable {ao : Int → Obj} {rdf : Nat → Int → ByteReader}

theorem heapOf_ne {rc : Int} {l : List (Nat × Obj)} {x : Nat} (h : x ≠ 0x40) :
    heapOf ao rc l x = l.lookup x := by
  simp [heapOf, LeanHeap.ofList, List.lookup, beq_false_of_ne h]

theorem heapOf_a (rc : Int) (l : List (Nat × Obj)) : heapOf ao rc l 0x40 = some (ao rc) := by
  simp [heapOf, LeanHeap.ofList, List.lookup]

theorem heapOf_publish {rc : Int} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) :
    (fun x => if x = p then some o else heapOf ao rc l x) = heapOf ao rc ((p, o) :: l) := by
  funext x
  by_cases e : x = p
  · subst e; simp [heapOf, LeanHeap.ofList, List.lookup, beq_false_of_ne hp]
  · simp only [e, ite_false]
    by_cases e' : x = 0x40
    · subst e'; rw [heapOf_a, heapOf_a]
    · rw [heapOf_ne e', heapOf_ne e']; simp [List.lookup, beq_false_of_ne e]

/-- The holdings of `heldL` are `heldB`'s at `a`. -/
theorem heldL_eq (n : Nat) (l : List (Nat × Obj)) : heldL n l = heldB [(0x40, n)] (l.map (·.1)) := by
  simp only [heldL, heldB, List.map_map, List.singleton_append]; rfl

theorem heldL_adopt {n : Nat} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1))
    (q : Nat) : heldL n ((p, o) :: l) q = heldL n l q + single p q - 0 := by
  rw [heldL_eq, heldL_eq, List.map_cons]
  exact congrFun (heldB_cons (by simpa using hp) hl) q

/-! ## Adoptions -/

/-- **An adoption of the call's**: the raw block at `p` published as `o`,
the reference to it the call's. -/
theorem adopt_step {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : o.2.refs = []) (hH : AllocHeader o) :
    AllocStep A (fun q => o.2.refs.count q) (single p) (gs ao rdf rc ha l ((p, o.extent) :: R) B pre [])
      (gs ao rdf rc ha ((p, o) :: l) R ((p, o.extent) :: B) pre []) :=
  .adopt List.mem_cons_self List.mem_cons_self
    (by show heapOf ao rc l p = none; rw [heapOf_ne hp]; exact lookup_none hl) hwf hrc
    (fun q => by rw [hrefs]; exact Nat.zero_le _)
    (by
      show AllocView.mk (heapOf ao rc ((p, o) :: l)) R ((p, o.extent) :: B) =
        AllocView.mk (fun x => if x = p then some o else heapOf ao rc l x)
          (((p, o.extent) :: R).erase (p, o.extent)) ((p, o.extent) :: B)
      rw [heapOf_publish hp, List.erase_cons_head])
    rfl (funext fun q => by rw [hrefs]; exact heldL_adopt hp hl q) rfl rfl rfl
    (List.erase_cons_head _ _).symm rfl hH


theorem heapOf_cons {rc : Int} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (x : Nat) :
    heapOf ao rc ((p, o) :: l) x = if x = p then some o else heapOf ao rc l x :=
  (congrFun (heapOf_publish hp) x).symm


theorem adopt_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} [DecidablePred cw]
    {hf : Nat → Nat} {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF)
    (hrc : o.1.rc = 1) (hrefs : o.2.refs = []) (hH : AllocHeader o)
    (hreads : AdoptReads (rdf pre rc) p o) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun q => o.2.refs.count q) (single p)
      (rs ao rdf rc ha ma l ((p, o.extent) :: R) B pre [] none)
      (rs ao rdf rc ha ma ((p, o) :: l) R ((p, o.extent) :: B) pre [] none) :=
  .alloc (adopt_step hp hl hwf hrc hrefs hH)
    (fun q => by rw [hrefs]; exact Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]
      rw [hrefs]; exact heldL_adopt hp hl q)
    (fun b hb hn => absurd (by simpa [rs, gs] using hb) hn)
    (mineTok_raw (fun _ => Iff.rfl)).symm
    rfl
    (fun x o' hx hx' => by
      obtain ⟨rfl, rfl⟩ := fresh_eq (H := heapOf ao rc l) (H' := heapOf ao rc ((p, o) :: l)) (p := p) (o := o)
        (fun y e => by rw [heapOf_cons hp]; simp [e]) (by rw [heapOf_cons hp]; simp) hx hx'
      exact hreads)
    (fun x o' _ hx _ => by
      change heapOf ao rc ((p, o) :: l) x = heapOf ao rc l x
      rw [heapOf_cons hp]
      have e : x ≠ p := fun e => by
        subst e; change heapOf ao rc l x = some o' at hx
        rw [heapOf_ne hp, lookup_none hl] at hx; cases hx
      simp [e])
    rfl (GState.callIdle_nil rfl) rfl rfl rfl


/-- `a` left alone: its entry, the references to it, its bytes. -/
theorem keepsA (hA : Arg ao rdf) {c p : Nat → Nat} {rc : Int} {ha ma : Nat} {l l' : List (Nat × Obj)}
    {R R' B B' : List (Nat × Nat)} {pre pre' : Nat} {pd pd' : List PendingOp} {w w' : Option Nat}
    (hc : c 0x40 = 0) (hp : p 0x40 = 0) (hw : w ≠ some 0x40) (hw' : w' ≠ some 0x40) :
    DecKeeps c p (rs ao rdf rc ha ma l R B pre pd w) (rs ao rdf rc ha ma l' R' B' pre' pd' w') 0x40 :=
  ⟨hc, hp, by simp only [rs, gs]; rw [heapOf_a, heapOf_a],
    by simp only [rs, hw, hw', ite_false, heldL, heldOf_cons_self],
    by simp only [rs, gs, heldL, heldOf_cons_self],
    fun o ho x h1 h2 => by
      simp only [rs, gs, heapOf_a, Option.some.injEq] at ho
      subst ho
      exact hA.low pre pre' rc x (by omega),
    rfl⟩

theorem keepsBut_of {c p : Nat → Nat} {s s' : RunState} {cur : DecCursor} {ex : List Nat}
    (hl : ∀ b ∈ cur.liveAddrs, b ∈ ex) (hk : DecKeeps c p s s' 0x40) :
    DecKeepsBut 0x40 cur ex c p s s' := by
  intro b hb hn
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hk
  · exact absurd (hl b hb) hn

theorem retiredKept_of {s s' : RunState} {cur : DecCursor} (h : cur.pair = none) :
    DecRetiredKept cur s s' := fun _ _ _ e => by rw [h] at e; cases e

theorem heapOf_setRc (hA : Arg ao rdf) (rc rc' : Int) (l : List (Nat × Obj)) :
    (heapOf ao rc l).setRc 0x40 rc' = heapOf ao rc' l := by
  funext x
  by_cases e : x = 0x40
  · subst e; simp only [LeanHeap.setRc, ite_true, heapOf_a, Option.map_some]; rw [hA.set]
  · simp only [LeanHeap.setRc, e, ite_false, heapOf_ne e]

theorem heldL_a {n : Nat} {l : List (Nat × Obj)} : heldL n l 0x40 = n := by
  simp only [heldL, heldOf_cons_self]

theorem heldL_ne {n m : Nat} {l : List (Nat × Obj)} {q : Nat} (h : q ≠ 0x40) : heldL n l q = heldL m l q := by
  simp only [heldL, heldOf_cons_ne h]

theorem heldL_inc (n : Nat) (l : List (Nat × Obj)) :
    heldL (n + 1) l = fun q => heldL n l q + single 0x40 q - (fun _ => 0) q := by
  simp only [heldL_eq]; exact heldB_inc 0x40 n [] _

theorem heldL_dec (n : Nat) (l : List (Nat × Obj)) :
    heldL n l = fun q => heldL (n + 1) l q + (fun _ => 0) q - single 0x40 q := by
  simp only [heldL_eq]; exact heldB_dec 0x40 n [] _

theorem countApart {rc : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    (hl : ∀ q ∈ l, 0x44 ≤ q.1) (hR : ∀ q ∈ R, 0x44 ≤ q.1) (hB : ∀ q ∈ B, 0x44 ≤ q.1) :
    AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40 :=
  ⟨fun d od hd hne => by
      change heapOf ao rc l d = some od at hd
      rw [heapOf_ne hne] at hd
      exact .inl (hl _ (mem_of_lookup hd)),
    fun q hq => .inl (hR q hq), fun b hb _ => .inl (hB b hb)⟩

theorem countWord (hA : Arg ao rdf) {rc : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    (hr : RcRange rc) (hap : decRef rc ≠ some rc → AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40) :
    CountWordAt A ⟨heapOf ao rc l, R, B⟩ (rdf pre rc) 0x40 :=
  ⟨ao rc, heapOf_a rc l, by decide, by rw [hA.rc]; exact hr, by rw [hA.rc]; exact hA.word pre rc,
    hA.ext rc, by rw [hA.rc]; exact hap⟩

/-- A count update of `a` from `rc` to `rc'`. -/
theorem rcUpdate (hA : Arg ao rdf) {f : Int → Int} {rc rc' : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} (hf : f rc = rc') :
    RcUpdate f 0x40 ⟨heapOf ao rc l, R, B⟩ (rdf pre rc) ⟨heapOf ao rc' l, R, B⟩ (rdf pre rc') :=
  ⟨ao rc, heapOf_a rc l, by
      show AllocView.mk _ _ _ = AllocView.mk _ _ _
      rw [hA.rc, hf, heapOf_setRc hA],
    hA.writes pre rc rc', by rw [hA.rc, hf]; exact hA.word pre rc'⟩


theorem acc_a (hA : Arg ao rdf) {hf : Nat → Nat} {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} {pd : List PendingOp} (h : 0 < ma + hf 0x40 ∨ rc = 0) :
    CallAccessible hf (rs ao rdf rc ha ma l R B pre pd none) 0x40 := by
  rcases h with h | h
  · exact .root (.inl (by simp only [rs, reduceCtorEq, ite_false, heldL_a]; exact h))
  · exact .root (.inr ⟨⟨ao rc, heapOf_a rc l, by rw [hA.rc]; exact h⟩, List.not_mem_nil⟩)


/-- The retain's primitive: `lean_inc_ref` of `a`, `rc₀` to `rc₁`. -/
theorem retain_prim (hA : Arg ao rdf) {rc₀ rc₁ : Int} {k pre : Nat} {l : List (Nat × Obj)}
    {R B : List (Nat × Nat)} (hap : ∀ rc, AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40)
    (hr : RcRange rc₀) (hinc : incRefN rc₀ 1 = rc₁)
    (hsk : incSkipped rc₀ 1 = 0) (hst : ¬ (Layout.rcSticky < rc₀ ∧ rc₀ < 0))
    (hinv : (gs ao rdf rc₁ (k + 1) l R B pre []).Inv) :
    EnvPrimX A (fun _ => 0) (single 0x40) (gs ao rdf rc₀ k l R B pre [])
      (gs ao rdf rc₁ (k + 1) l R B pre []) := by
  have h := PrimX.incRefN (A := A) (s := gs ao rdf rc₀ k l R B pre []) (a := 0x40) (n := 1)
    (o := ao rc₀) List.not_mem_nil (heapOf_a rc₀ l) (by rw [hA.rc]; exact hr)
    (countWord hA hr fun _ => hap rc₀) (fun _ _ _ => hap _) (by decide) (.inr (by rw [hA.rc]; exact hst))
    (rcUpdate hA (f := fun rc => incRefN rc 1) (l := l) (R := R) (B := B) (pre := pre)
      hinc)
  rw [hA.rc, hsk] at h
  exact ⟨h, heldL_inc k l, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-- The drop's primitive: `lean_dec_ref` of `a`, `rc₁` to `rc₀`, not freeing it. -/
theorem drop_prim (hA : Arg ao rdf) {rc₀ rc₁ : Int} {k pre : Nat} {l : List (Nat × Obj)}
    {R B : List (Nat × Nat)} (hap : ∀ rc, AllocView.CountApart ⟨heapOf ao rc l, R, B⟩ 0x40)
    (hr : RcRange rc₁) (hdec : decRef rc₁ = some rc₀)
    (hsk : (if (rawCount rc₁).isSome ∧ rc₀ = rc₁ then [InFlight.skippedDrop 0x40] else []) = [])
    (hinv : (gs ao rdf rc₀ k l R B pre []).Inv) :
    EnvPrimX A (single 0x40) (fun _ => 0) (gs ao rdf rc₁ (k + 1) l R B pre [])
      (gs ao rdf rc₀ k l R B pre []) := by
  have h := PrimX.decRefLive (A := A) (s := gs ao rdf rc₁ (k + 1) l R B pre []) (a := 0x40)
    (o := ao rc₁) (by show 1 ≤ heldL (k + 1) l 0x40; rw [heldL_a]; omega) (heapOf_a rc₁ l)
    (by rw [hA.rc]; exact hdec) (countWord hA hr fun _ => hap rc₁)
    ⟨ao rc₁, rc₀, heapOf_a rc₁ l, by rw [hA.rc]; exact hdec,
      rcUpdate hA (f := fun _ => rc₀) (rc := rc₁) (l := l) (R := R) (B := B) (pre := pre) rfl⟩
  rw [hA.rc, hsk] at h
  exact ⟨h, heldL_dec k l, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

theorem retain_own (hA : Arg ao rdf) {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat}
    {cw : Nat → Prop} [DecidablePred cw] {hf : Nat → Nat} {rc₀ rc₁ : Int} {k ma pre : Nat}
    {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    (hp : EnvPrimX A (fun _ => 0) (single 0x40) (gs ao rdf rc₀ k l R B pre [])
      (gs ao rdf rc₁ (k + 1) l R B pre []))
    (hQ : ∀ x, Q₀ x → 0 < rc₀ → x ≠ 0x40) (hacc : 0 < ma + hf 0x40 ∨ rc₀ = 0) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (single 0x40) (rs ao rdf rc₀ k ma l R B pre [] none)
      (rs ao rdf rc₁ (k + 1) (ma + 1) l R B pre [] none) :=
  .prim hp
    (fun x o hx ho hpos => by
      change heapOf ao rc₀ l x = some o at ho
      by_cases e : x = 0x40
      · subst e; rw [heapOf_a] at ho; cases ho; rw [hA.rc] at hpos; exact absurd rfl (hQ _ hx hpos)
      · show heapOf ao rc₁ l x = heapOf ao rc₀ l x; rw [heapOf_ne e, heapOf_ne e])
    (fun _ => Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]; exact congrFun (heldL_inc ma l) q)
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (acc_a hA hacc)
      · rcases hx with hx | hx
        · exact absurd (by show heapOf ao rc₁ l x = heapOf ao rc₀ l x; rw [heapOf_ne e, heapOf_ne e]) hx
        · rw [single_ne e] at hx; exact absurd hx (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem drop_own (hA : Arg ao rdf) {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat}
    {cw : Nat → Prop} [DecidablePred cw] {hf : Nat → Nat} {rc₀ rc₁ : Int} {k ma pre : Nat}
    {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    (hp : EnvPrimX A (single 0x40) (fun _ => 0) (gs ao rdf rc₁ (k + 1) l R B pre [])
      (gs ao rdf rc₀ k l R B pre []))
    (hQ : ∀ x, Q₀ x → 0 < rc₁ → x ≠ 0x40) :
    OwnStepS A Ψ Q₀ Q tid cw hf (single 0x40) (fun _ => 0) (rs ao rdf rc₁ (k + 1) (ma + 1) l R B pre [] none)
      (rs ao rdf rc₀ k ma l R B pre [] none) :=
  .prim hp
    (fun x o hx ho hpos => by
      change heapOf ao rc₁ l x = some o at ho
      by_cases e : x = 0x40
      · subst e; rw [heapOf_a] at ho; cases ho; rw [hA.rc] at hpos; exact absurd rfl (hQ _ hx hpos)
      · show heapOf ao rc₀ l x = heapOf ao rc₁ l x; rw [heapOf_ne e, heapOf_ne e])
    (fun q => by
      simp only [rs, reduceCtorEq, ite_false]
      by_cases e : q = 0x40
      · subst e; rw [heldL_a, single_self]; omega
      · rw [single_ne e]; exact Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]; exact congrFun (heldL_dec ma l) q)
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (acc_a hA (.inl (by omega)))
      · rcases hx with hx | hx
        · exact absurd (by show heapOf ao rc₀ l x = heapOf ao rc₁ l x; rw [heapOf_ne e, heapOf_ne e]) hx
        · exact absurd hx (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl) rfl rfl

end Lemmas

/-! ## The fills' writers -/

section Writers

variable {ao : Int → Obj} {rdf : Nat → Int → ByteReader}

variable {cw : Nat → Prop} [DecidablePred cw]

theorem park_nil {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    (q : Nat) : (gs ao rdf rc ha l R B pre []).callPark cw q = 0 := by
  simp [GState.callPark, GState.writers, gs]

theorem park_fill {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n d : Nat} (hcw : cw dst) (q : Nat) :
    (gs ao rdf rc ha l R B pre (wr dst n d)).callPark cw q = if q = dst then 1 else 0 := by
  simp [GState.callPark, GState.writers, gs, wr, PendingOp.writer?, decFillW, EdgeWriter.parked,
    IsScalar, box, hcw]

omit [DecidablePred cw] in
theorem own_of' {dst : Nat} (hcw : ∀ d, cw d ↔ d = dst) {l l' : List PendingOp}
    (h : ∀ op ∈ l ++ l', ∃ w, op = .writer w ∧ w.dst = dst) :
    ∀ op, l'.count op ≠ l.count op → ∃ w, op = .writer w ∧ cw w.dst := by
  intro op hne
  by_cases hm : op ∈ l ++ l'
  · obtain ⟨w, e, hd⟩ := h op hm
    exact ⟨w, e, (hcw _).2 hd⟩
  · simp only [List.mem_append, not_or] at hm
    rw [List.count_eq_zero_of_not_mem hm.1, List.count_eq_zero_of_not_mem hm.2] at hne
    exact absurd rfl hne

theorem start_px {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n : Nat} {hd : ObjHdr} (hdst : dst ≠ 0x40) (hH : l.lookup dst = some (hd, .array n []))
    (hrc : hd.rc = 1) (hheld : heldL ha l dst = 1)
    (hrd : ∃ rd₀, WritesOnly rd₀ (rdf pre rc) (dst + Layout.offSize) 8 ∧ ObjAt A rd₀ dst (hd, .array n []))
    (hword : WordAt (rdf pre rc) (dst + Layout.offSize) n) :
    PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre []) (gs ao rdf rc ha l R B pre (wr dst n 0)) :=
  .start (w := decFillW dst n 0) (h := hd) (cap := n) rfl rfl
    (by show heapOf ao rc l dst = _; rw [heapOf_ne hdst]; exact hH) hrd hrc (Nat.le_refl _)
    List.not_mem_nil (fun h => GState.not_reserved_nil rfl _ h) hheld (fun _ => rfl)
    (fun _ h => by simp [gs] at h) (fun _ h => by simp [gs, GState.writers] at h)
    (fun _ h => by simp [decFillW] at h)
    (fun v hv hn => by
      simp only [decFillW, EdgeOp.fill.injEq] at hv; subst hv; exact absurd (by decide) hn)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) hword

theorem start_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc : Int}
    {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat} {dst n : Nat} {hd : ObjHdr}
    (hcw : ∀ d, cw d ↔ d = dst) (hdst : dst ≠ 0x40) (hQ : ¬ Q₀ dst)
    (hH : l.lookup dst = some (hd, .array n [])) (hother : hd.other = 0) (hm : heldL 0 l dst = 1)
    (hpx : PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre []) (gs ao rdf rc ha l R B pre (wr dst n 0))) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (fun _ => 0) (rs ao rdf rc ha 0 l R B pre [] none)
      (rs ao rdf rc ha 0 l R B pre (wr dst n 0) (some dst)) :=
  .writer hpx (own_of' hcw fun op hop => by
      simp only [rs, gs, wr, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n 0)) q ≤
        (if (none : Option Nat) = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre []) q + 0
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      simp only [reduceCtorEq, ite_false]
      by_cases e : q = dst
      · subst e; simp only [ite_true]; omega
      · simp only [e, ite_false]; omega)
    (fun w hw _ => by
      simp [rs, gs, wr, GState.writers, PendingOp.writer?] at hw; subst hw; exact hQ)
    (fun w v hw _ _ _ => by
      simp [rs, gs, wr] at hw; subst hw
      exact ⟨hd, hother, by show heapOf ao rc l dst = _; rw [heapOf_ne hdst]; exact hH⟩)
    (funext fun q => by
      show (if some dst = some q then 0 else heldL 0 l q) =
        (if (none : Option Nat) = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre []) q + 0 - 0 -
            GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n 0)) q
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      by_cases e : q = dst
      · subst e; simp only [ite_true, reduceCtorEq, ite_false]; omega
      · simp only [Option.some.injEq, Ne.symm e, e, reduceCtorEq, ite_false]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl) rfl rfl

theorem finish_px {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n : Nat} {o : Obj} (hdst : dst ≠ 0x40) (hH : l.lookup dst = some o)
    (hobj : ObjAt A (rdf pre rc) dst o) :
    PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre (wr dst n n)) (gs ao rdf rc ha l R B pre []) :=
  .finish (w := decFillW dst n n) (o := o) (List.mem_singleton_self _) rfl rfl
    (by show heapOf ao rc l dst = _; rw [heapOf_ne hdst]; exact hH) hobj
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (List.erase_cons_head _ _).symm

theorem finish_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc : Int}
    {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat} {dst n : Nat}
    (hcw : ∀ d, cw d ↔ d = dst) (hm : heldL 0 l dst = 1)
    (hpx : PendStepX A (fun _ => 0) (fun _ => 0) (gs ao rdf rc ha l R B pre (wr dst n n)) (gs ao rdf rc ha l R B pre [])) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (fun _ => 0) (rs ao rdf rc ha 0 l R B pre (wr dst n n) (some dst))
      (rs ao rdf rc ha 0 l R B pre [] none) :=
  .writer hpx (own_of' hcw fun op hop => by
      simp only [rs, gs, wr, List.append_nil, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + GState.callPark cw (gs ao rdf rc ha l R B pre []) q ≤
        (if some dst = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n n)) q + 0
      rw [park_fill ((hcw dst).2 rfl), park_nil]; omega)
    (fun _ h => by simp [rs, gs, GState.writers] at h)
    (fun _ _ hw => by simp [rs, gs] at hw)
    (funext fun q => by
      show (if (none : Option Nat) = some q then 0 else heldL 0 l q) =
        (if some dst = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs ao rdf rc ha l R B pre (wr dst n n)) q + 0 - 0 -
            GState.callPark cw (gs ao rdf rc ha l R B pre []) q
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      by_cases e : q = dst
      · subst e; simp only [ite_true, reduceCtorEq, ite_false]; omega
      · simp only [Option.some.injEq, Ne.symm e, e, reduceCtorEq, ite_false]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl) rfl rfl

end Writers

section Edges

variable {ao : Int → Obj} {rdf : Nat → Int → ByteReader}

/-! ## The edges' common parts -/

theorem adopts {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : o.2.refs = []) (hH : AllocHeader o) :
    DecAdopts A (fun q => o.2.refs.count q) (single p) (rs ao rdf rc ha ma l ((p, o.extent) :: R) B pre [] none)
      (rs ao rdf rc ha ma ((p, o) :: l) R ((p, o.extent) :: B) pre [] none) p o :=
  ⟨adopt_step hp hl hwf hrc hrefs hH,
    by show heapOf ao rc l p = none; rw [heapOf_ne hp, lookup_none hl],
    by show heapOf ao rc ((p, o) :: l) p = some o; rw [heapOf_cons hp]; simp⟩

theorem chk0 {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {pd : List PendingOp} {w : Option Nat} (hpd : ∀ tid b, PendingOp.staleCheck tid b ∉ pd) (tid b : Nat) :
    (rs ao rdf rc ha ma l R B pre pd w).g.pend.count (.staleCheck tid b) = 0 :=
  List.count_eq_zero_of_not_mem (hpd tid b)

theorem nochk_nil (tid b : Nat) : PendingOp.staleCheck tid b ∉ ([] : List PendingOp) := List.not_mem_nil

theorem nochk_wr (dst n d tid b : Nat) : PendingOp.staleCheck tid b ∉ wr dst n d := by simp [wr]

theorem roles_none (cur : DecCursor) (h : cur.pair = none) (h1 : (0x40 :: cur.addrs).Nodup)
    (h2 : ∀ b ∈ 0x40 :: cur.addrs, ¬ IsScalar b) : DecRoles 0x40 cur :=
  ⟨h1, h2, fun _ _ e => by rw [h] at e; cases e⟩


end Edges



end LeanObjectModelTests.DecTraceKit
