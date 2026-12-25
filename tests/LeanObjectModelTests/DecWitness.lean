/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.RelySteps

/-!
# A full-trace witness for the decimal split path (DEC-TRACE-WITNESS)

`LeanObjectModel/DecGrammar.lean`'s `DecTraceOn`, built at a real
split-size input and fed to the theorems on it: `DecTraceOn.embed_disc`
and `DecTraceOn.sign` at the persistent reading (`traceP`, `embedP`,
`signP`), and `DecTraceOn.unshared_sign` and
`DecTraceOn.unshared_sign_env` at the lent reading (`traceL`, `signL`,
`signL_env`).
- **The input** `x₃`: `10^3072 - 1` with its lowest 1152-digit block
  shortened to `10^1134 - 1`, 160 limbs (`limbs`, `split`), whose
  skeleton is the export's retain, the root accumulator, the dividend's
  drop and three leaf fills of lengths 2, 0 and 0 (`skel`; the short
  block's 126 chunks, `chunks_short`). These are proved in the kernel
  (`decide +kernel`); the input was chosen with a Python mirror of
  `decSkel`, which nothing here relies on.
- **The run**: fifteen own edges of the call's, no other thread's. The
  retain (`incSkip` at the persistent count 0, `incImm` from 1 to 2 at the
  lent count), the accumulator's adoption, the dividend's drop, each
  fill's adoption, start, stores and finish, and the result's adoption:
  the string `Nat.repr x₃`, encoded, by a private edge
  (`DecPrivForm`'s allocator form). The call's raw blocks are its tokens
  at entry. The run does not compute the quotients: `DecTraceOn`
  constrains only the skeleton's actions and the result.
- **The length-2 fill**: its two `fillStore`s store `box 0` into the empty
  array (`e_st₀`) and then extend `[box 0]` (`e_st₁`), each writing its
  own slot's word alone (`rdOf_store`).
- **The bytes**: the reader holds every object encoded where it stands
  (`readerOf`): `a`, its count word as the retain and drop write it
  (`a_encoded`), and the call's raw blocks, each holding the object it is
  adopted as. The one exception is the length-2 fill's block, from entry
  (while it is still raw) through its adoption until its second store:
  it holds the empty array's header with the size word already 2, and
  its slots from the next store's on are unwritten (`rdP`). After the
  second store the reader is canonical.
- **Not covered**: in the decimal tests, fills of lengths 1 and 2 are
  run as concrete actions (`tests/LeanObjectModelTests/DecFill.lean`,
  `tests/LeanObjectModelTests/DecFillTwo.lean`), and this trace exercises
  length 2. No decimal test runs a fill of length 3 or more as actions or
  in a trace (`tests/LeanObjectModelTests/DecGrammar.lean` checks
  skeletons with longer fills, not their actions); outside them,
  `tests/LeanObjectModelTests/OP3Writers.lean` runs a three-element fill.
  `DecTraceOn.embed` (with `DecLaid` and `TokensOK`) is not applied.
  `signL_env` applies the env-capable theorem to a run whose edges are
  all the call's own.
-/

namespace LeanObjectModelTests.DecWitness

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (setRcBytes setRcBytes_at setRcBytes_writes)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The input -/

/-- The input: `10^3072 - 1` with its lowest 1152-digit block shortened to
`10^1134 - 1`. -/
@[irreducible] def x₃ : Nat := (10 ^ 768 - 1) * 10 ^ 2304 + (10 ^ 1152 - 1) * 10 ^ 1152 + (10 ^ 1134 - 1)

theorem limbs : decLimbs x₃ = 160 := by decide +kernel
theorem split : decSplitDigits ≤ decLimbs x₃ := by decide +kernel
theorem chunks_short : decChunks (10 ^ 1134 - 1) = 126 := by decide +kernel
theorem skel : decSkel x₃ = [.retainA .export, .allocAcc, .dropA .dividend, .fill 2, .fill 0, .fill 0] := by
  decide +kernel

/-! ## The objects -/

/-- The argument at `0x40`, at count `r`. -/
def aObj (r : Int) : Obj := (⟨r, 0, 1, Layout.tagScalarArray⟩, .sarray 1280 (bigNatBytes x₃))
/-- An empty array of capacity 0: the root accumulator, and the two empty fills. -/
def Z : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 0 [])
/-- The first fill as adopted, capacity 2, no element yet, -/
def E2 : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [])
/-- after its first store, -/
def M2 : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [box 0])
/-- and filled. -/
def F2 : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [box 0, box 0])
/-- The result. -/
def S : Obj := strObj 3073 (Nat.repr x₃)

theorem utf8 : (Nat.repr x₃).utf8ByteSize = 3072 := by decide +kernel
theorem S_extent : S.extent = 3105 := rfl
theorem S_wf : S.WF ∧ S.encode.length = S.extent := by
  have := strObj_wf (Nat.repr x₃); rw [utf8] at this; exact this
theorem aObj_extent (r : Int) : (aObj r).extent = 1304 := by
  simp only [aObj, Obj.extent, ObjHdr.elemSize, Layout.sarrayDataOff, Layout.linearMarkMask]
theorem bytes_len : (bigNatBytes x₃).length = 1280 := by decide +kernel

/-- The call's objects, the first fill filled (each raw block holds the
object it is adopted as). -/
def Ls : List (Nat × Obj) := [(0x600, Z), (0x680, F2), (0x700, Z), (0x740, Z), (0x800, S)]
/-- Every object: the call's, and `a` (its count word rewritten by `rdOf`). -/
def Lall : List (Nat × Obj) := Ls ++ [(0x40, aObj 0)]
/-- The fixed part of the reader: every object encoded where it stands. -/
def rdS : ByteReader := readerOf Lall
/-- After the fill's first `k` stores: its slots from `k` on unwritten. -/
def rdP (k : Nat) : ByteReader := fun x => if 0x698 + 8 * k ≤ x ∧ x < 0x6a8 then none else rdS x
/-- The bytes: `a`'s count word holding `rc`, the rest the call's objects,
the fill's first `k` slots written. -/
def rdOf (k : Nat) (rc : Int) : ByteReader := setRcBytes (rdP k) rc

/-- Past `a`'s count word and where the fill's first `k` slots end: the fixed part. -/
theorem rdOf_at {k : Nat} {rc : Int} {x : Nat} (h1 : 0x44 ≤ x) (h2 : ¬ (0x698 + 8 * k ≤ x ∧ x < 0x6a8)) :
    rdOf k rc x = rdS x := by
  have : ¬ (0x40 ≤ x ∧ x < 0x44) := by omega
  simp [rdOf, setRcBytes, rdP, this, h2]

theorem rdOf_eq {pre : Nat} {rc : Int} {x : Nat} (h1 : 0x44 ≤ x) (h2 : ¬ (0x698 ≤ x ∧ x < 0x6a8)) :
    rdOf pre rc x = rdS x :=
  rdOf_at h1 (by omega)

theorem rdOf_frame {pre : Nat} {rc : Int} {p : Nat} {o : Obj} (h1 : 0x44 ≤ p)
    (h2 : p + o.extent ≤ 0x698 ∨ 0x6a8 ≤ p) (h : ObjAt A rdS p o) : ObjAt A (rdOf pre rc) p o :=
  h.frame fun x hx hx' => rdOf_eq (by omega) (by omega)

/-! ## The states

A state is given by `a`'s count `rc`, the threads' and the call's
references to it (`ha`, `ma`), the call's adopted objects `l` (newest
first, each held once by the call), its raw blocks `R` (its tokens) and
the allocator blocks `B`, how many of the fill's slots are written
(`pre`), the operations in flight, and the fill destination whose
reference its writer parks (`w`). -/

def heapOf (rc : Int) (l : List (Nat × Obj)) : LeanHeap := .ofList ((0x40, aObj rc) :: l)

def heldL (n : Nat) (l : List (Nat × Obj)) : Nat → Nat := heldOf ((0x40, n) :: l.map fun q => (q.1, 1))

def gs (rc : Int) (ha : Nat) (l : List (Nat × Obj)) (R B : List (Nat × Nat)) (pre : Nat)
    (pd : List PendingOp) : GState :=
  ⟨⟨heapOf rc l, R, B⟩, rdOf pre rc, heldL ha l, [], [], [], R, [], [], pd⟩

def rs (rc : Int) (ha ma : Nat) (l : List (Nat × Obj)) (R B : List (Nat × Nat)) (pre : Nat)
    (pd : List PendingOp) (w : Option Nat) : RunState :=
  ⟨gs rc ha l R B pre pd, fun q => if w = some q then 0 else heldL ma l q, (· ∈ R), fun _ => False⟩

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

theorem heapOf_ne {rc : Int} {l : List (Nat × Obj)} {x : Nat} (h : x ≠ 0x40) :
    heapOf rc l x = l.lookup x := by
  simp [heapOf, LeanHeap.ofList, List.lookup, beq_false_of_ne h]

theorem heapOf_a (rc : Int) (l : List (Nat × Obj)) : heapOf rc l 0x40 = some (aObj rc) := by
  simp [heapOf, LeanHeap.ofList, List.lookup]

theorem lookup_none {l : List (Nat × Obj)} {x : Nat} (h : x ∉ l.map (·.1)) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨b, v⟩ := y
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [List.lookup, beq_false_of_ne h.1, ih h.2]

theorem heapOf_publish {rc : Int} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) :
    (fun x => if x = p then some o else heapOf rc l x) = heapOf rc ((p, o) :: l) := by
  funext x
  by_cases e : x = p
  · subst e; simp [heapOf, LeanHeap.ofList, List.lookup, beq_false_of_ne hp]
  · simp only [e, ite_false]
    by_cases e' : x = 0x40
    · subst e'; rw [heapOf_a, heapOf_a]
    · rw [heapOf_ne e', heapOf_ne e']; simp [List.lookup, beq_false_of_ne e]

theorem heldL_adopt {n : Nat} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1))
    (q : Nat) : heldL n ((p, o) :: l) q = heldL n l q + single p q - 0 := by
  unfold heldL
  by_cases e : q = 0x40
  · subst e; rw [heldOf_cons_self, heldOf_cons_self, single_ne (Ne.symm hp)]; rfl
  rw [heldOf_cons_ne e, heldOf_cons_ne e, List.map_cons]
  by_cases e' : q = p
  · subst e'
    rw [heldOf_cons_self, heldOf_not_mem (by simpa using hl), single_self]
  · rw [heldOf_cons_ne e', single_ne e']; rfl

/-! ## Adoptions -/

/-- **An adoption of the call's**: the raw block at `p` published as `o`,
the reference to it the call's. -/
theorem adopt_step {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : o.2.refs = []) (hH : AllocHeader o) :
    AllocStep A (fun q => o.2.refs.count q) (single p) (gs rc ha l ((p, o.extent) :: R) B pre [])
      (gs rc ha ((p, o) :: l) R ((p, o.extent) :: B) pre []) :=
  .adopt List.mem_cons_self List.mem_cons_self
    (by show heapOf rc l p = none; rw [heapOf_ne hp]; exact lookup_none hl) hwf hrc
    (fun q => by rw [hrefs]; exact Nat.zero_le _)
    (by
      show AllocView.mk (heapOf rc ((p, o) :: l)) R ((p, o.extent) :: B) =
        AllocView.mk (fun x => if x = p then some o else heapOf rc l x)
          (((p, o.extent) :: R).erase (p, o.extent)) ((p, o.extent) :: B)
      rw [heapOf_publish hp, List.erase_cons_head])
    rfl (funext fun q => by rw [hrefs]; exact heldL_adopt hp hl q) rfl rfl rfl
    (List.erase_cons_head _ _).symm rfl hH


theorem heapOf_cons {rc : Int} {l : List (Nat × Obj)} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (x : Nat) :
    heapOf rc ((p, o) :: l) x = if x = p then some o else heapOf rc l x :=
  (congrFun (heapOf_publish hp) x).symm

/-- What an adoption reads: the object encoded at once, or (the fill's
destination) its size word ahead of it. -/
def AdoptReads (rd : ByteReader) (p : Nat) (o : Obj) : Prop :=
  ObjAt A rd p o ∧ ZeroPadded rd p o ∨
    ∃ cap rd₀, o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt rd (p + Layout.offSize) n) ∧
      WritesOnly rd₀ rd (p + Layout.offSize) 8 ∧ ObjAt A rd₀ p o ∧ ZeroPadded rd₀ p o

theorem adopt_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} [DecidablePred cw]
    {hf : Nat → Nat} {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF)
    (hrc : o.1.rc = 1) (hrefs : o.2.refs = []) (hH : AllocHeader o)
    (hreads : AdoptReads (rdOf pre rc) p o) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun q => o.2.refs.count q) (single p)
      (rs rc ha ma l ((p, o.extent) :: R) B pre [] none)
      (rs rc ha ma ((p, o) :: l) R ((p, o.extent) :: B) pre [] none) :=
  .alloc (adopt_step hp hl hwf hrc hrefs hH)
    (fun q => by rw [hrefs]; exact Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]
      rw [hrefs]; exact heldL_adopt hp hl q)
    (fun b hb hn => absurd (by simpa [rs, gs] using hb) hn)
    (funext fun b => propext (by
      simp only [rs, gs, List.append_nil, List.mem_cons]
      constructor
      · intro h; exact ⟨.inl (.inr h), h⟩
      · intro h; exact h.2))
    rfl
    (fun x o' hx hx' => by
      change heapOf rc ((p, o) :: l) x = some o' at hx'
      change heapOf rc l x = none at hx
      rw [heapOf_cons hp] at hx'
      by_cases e : x = p
      · subst e; simp only [ite_true, Option.some.injEq] at hx'; subst hx'; exact hreads
      · simp only [e, ite_false] at hx'; rw [hx] at hx'; cases hx')
    (fun x o' _ hx _ => by
      change heapOf rc ((p, o) :: l) x = heapOf rc l x
      rw [heapOf_cons hp]
      have e : x ≠ p := fun e => by
        subst e; change heapOf rc l x = some o' at hx
        rw [heapOf_ne hp, lookup_none hl] at hx; cases hx
      simp [e])
    rfl (GState.callIdle_nil rfl) rfl


/-! ## The frames -/

theorem rdOf_low {pre pre' : Nat} {rc : Int} {x : Nat} (h : x < 0x698) :
    rdOf pre' rc x = rdOf pre rc x := by
  have h3 : ¬ (0x698 + 8 * pre ≤ x ∧ x < 0x6a8) := by omega
  have h3' : ¬ (0x698 + 8 * pre' ≤ x ∧ x < 0x6a8) := by omega
  simp only [rdOf, setRcBytes, rdP, h3, h3', ite_false]

/-- `a` left alone: its entry, the references to it, its bytes. -/
theorem keepsA {c p : Nat → Nat} {rc : Int} {ha ma : Nat} {l l' : List (Nat × Obj)}
    {R R' B B' : List (Nat × Nat)} {pre pre' : Nat} {pd pd' : List PendingOp} {w w' : Option Nat}
    (hc : c 0x40 = 0) (hp : p 0x40 = 0) (hw : w ≠ some 0x40) (hw' : w' ≠ some 0x40) :
    DecKeeps c p (rs rc ha ma l R B pre pd w) (rs rc ha ma l' R' B' pre' pd' w') 0x40 :=
  ⟨hc, hp, by simp only [rs, gs]; rw [heapOf_a, heapOf_a],
    by simp only [rs, hw, hw', ite_false, heldL, heldOf_cons_self],
    by simp only [rs, gs, heldL, heldOf_cons_self],
    fun o ho x h1 h2 => by
      simp only [rs, gs, heapOf_a, Option.some.injEq] at ho
      subst ho; rw [aObj_extent] at h2
      exact rdOf_low (by omega),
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

theorem zp_array {rd : ByteReader} {p cap : Nat} {h : ObjHdr} {es : List Nat} :
    ZeroPadded rd p (h, .array cap es) := fun _ _ e => by cases e

theorem zp_string {rd : ByteReader} {p cap len : Nat} {h : ObjHdr} {d : List UInt8} :
    ZeroPadded rd p (h, .string cap len d) := fun _ _ e => by cases e

/-! ## The bytes of the call's objects -/

theorem aObj_wf₀ : (aObj 0).WF := by decide +kernel

theorem Lall_wf : ∀ q ∈ Lall, q.2.WF := by
  intro q hq
  simp only [Lall, Ls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact S_wf.1
  · exact aObj_wf₀

theorem Lall_bytes {q : Nat × Obj} (hq : q ∈ Lall) : BytesAt rdS q.1 q.2.encode :=
  readerOf_bytesAt (by decide) Lall_wf (by
    intro q hq r hr hne
    simp only [Lall, Ls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq hr
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | ((try simp only [S_extent, aObj_extent]); decide)) hq

theorem objAt_Ls {q : Nat × Obj} (hq : q ∈ Ls) (hok : ObjAddrOK A q.1 q.2.extent) :
    ObjAt A rdS q.1 q.2 :=
  ObjAt.of_encode hok (Lall_wf q (List.mem_append_left _ hq)) (by
    simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> trivial) (Lall_bytes (List.mem_append_left _ hq))

theorem rcBytes_length (rc : Int) : (rcBytes rc).length = 4 := by simp [rcBytes]

theorem aObj_encode (rc : Int) : (aObj rc).encode = rcBytes rc ++ (aObj 0).encode.drop 4 := by
  simp only [aObj, Obj.encode, hdrBytes, ObjHdr.elemSize, List.append_assoc]
  rw [List.drop_left' (rcBytes_length 0)]

theorem aTail_length : ((aObj 0).encode.drop 4).length = 1300 := by decide +kernel

/-- **`a` is encoded at its count** in the reader of every cut: its count
word as `rdOf` writes it, the rest of its bytes `rdS`'s. -/
theorem objAt_a (pre : Nat) {rc : Int} (hwf : (aObj rc).WF) : ObjAt A (rdOf pre rc) 0x40 (aObj rc) :=
  ObjAt.of_encode (by rw [aObj_extent]; decide) hwf trivial (by
    rw [aObj_encode, BytesAt.append, rcBytes_length]
    refine ⟨setRcBytes_at _ rc, fun i hi => ?_⟩
    have hb := Lall_bytes (q := (0x40, aObj 0)) (by simp [Lall])
    rw [aObj_encode 0, BytesAt.append, rcBytes_length] at hb
    have h1 := aTail_length
    rw [rdOf_eq (by omega) (by omega)]
    exact hb.2 i hi)

theorem objAt_Z {p : Nat} (hp : (p, Z) ∈ Ls) (pre : Nat) (rc : Int) (h2 : p + 24 ≤ 0x698 ∨ 0x6a8 ≤ p) :
    ObjAt A (rdOf pre rc) p Z := by
  have hok : ObjAddrOK A p Z.extent := by
    simp only [Ls, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩ <;>
      first | decide | exact absurd h (by decide)
  have h1 : 0x44 ≤ p := by
    simp only [Ls, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp; omega
  exact rdOf_frame h1 h2 (objAt_Ls hp hok)

/-- `a` encoded at each count the two readings give it (0; 1 and 2). -/
theorem a_encoded (pre : Nat) : ObjAt A (rdOf pre 0) 0x40 (aObj 0) ∧
    ObjAt A (rdOf pre 1) 0x40 (aObj 1) ∧ ObjAt A (rdOf pre 2) 0x40 (aObj 2) :=
  ⟨objAt_a pre aObj_wf₀, objAt_a pre (by decide +kernel), objAt_a pre (by decide +kernel)⟩

theorem objAt_S (pre : Nat) (rc : Int) : ObjAt A (rdOf pre rc) 0x800 S :=
  rdOf_frame (by omega) (.inr (by omega))
    (objAt_Ls (q := (0x800, S)) (by simp [Ls]) (by rw [S_extent]; decide))

theorem objAt_F2 (rc : Int) : ObjAt A (rdOf 2 rc) 0x680 F2 :=
  ObjAt.frame (rd := rdS) (fun x hx _ => rdOf_at (by omega) (by omega))
    (objAt_Ls (q := (0x680, F2)) (by simp [Ls]) (by decide))


/-! ## The trace's states -/

def l1 : List (Nat × Obj) := [(0x600, Z)]
def l2 : List (Nat × Obj) := [(0x680, E2), (0x600, Z)]
def l2m : List (Nat × Obj) := [(0x680, M2), (0x600, Z)]
def l3 : List (Nat × Obj) := [(0x680, F2), (0x600, Z)]
def l4 : List (Nat × Obj) := (0x700, Z) :: l3
def l5 : List (Nat × Obj) := (0x740, Z) :: l4
def l6 : List (Nat × Obj) := (0x800, S) :: l5

def r5 : List (Nat × Nat) := [(0x800, S.extent)]
def r4 : List (Nat × Nat) := (0x740, Z.extent) :: r5
def r2 : List (Nat × Nat) := (0x700, Z.extent) :: r4
def r1 : List (Nat × Nat) := (0x680, E2.extent) :: r2
/-- The call's raw blocks at entry, its tokens. -/
def rawAll : List (Nat × Nat) := (0x600, Z.extent) :: r1

def b1 : List (Nat × Nat) := [(0x600, Z.extent)]
def b2 : List (Nat × Nat) := (0x680, E2.extent) :: b1
def b4 : List (Nat × Nat) := (0x700, Z.extent) :: b2
def b5 : List (Nat × Nat) := (0x740, Z.extent) :: b4
def b6 : List (Nat × Nat) := (0x800, S.extent) :: b5

/-- The fill writers. -/
def wr (dst n done : Nat) : List PendingOp := [.writer (decFillW dst n done)]

/-! ## Counts and holdings of `a` -/

theorem heapOf_setRc (rc rc' : Int) (l : List (Nat × Obj)) :
    (heapOf rc l).setRc 0x40 rc' = heapOf rc' l := by
  funext x
  by_cases e : x = 0x40
  · subst e; simp only [LeanHeap.setRc, ite_true, heapOf_a]; rfl
  · simp only [LeanHeap.setRc, e, ite_false, heapOf_ne e]

theorem rdOf_rc_writes (pre : Nat) (rc rc' : Int) : WritesOnly (rdOf pre rc) (rdOf pre rc') 0x40 4 := by
  intro x hx
  have : ¬ (0x40 ≤ x ∧ x < 0x44) := by omega
  simp only [rdOf, setRcBytes, this, ite_false]

theorem heldL_a {n : Nat} {l : List (Nat × Obj)} : heldL n l 0x40 = n := by
  simp only [heldL, heldOf_cons_self]

theorem heldL_ne {n m : Nat} {l : List (Nat × Obj)} {q : Nat} (h : q ≠ 0x40) : heldL n l q = heldL m l q := by
  simp only [heldL, heldOf_cons_ne h]

theorem heldL_inc (n : Nat) (l : List (Nat × Obj)) :
    heldL (n + 1) l = fun q => heldL n l q + single 0x40 q - (fun _ => 0) q := by
  funext q
  by_cases e : q = 0x40
  · subst e; simp only [heldL_a, single_self]; rfl
  · rw [heldL_ne (m := n) e, single_ne e]; rfl

theorem heldL_dec (n : Nat) (l : List (Nat × Obj)) :
    heldL n l = fun q => heldL (n + 1) l q + (fun _ => 0) q - single 0x40 q := by
  funext q
  by_cases e : q = 0x40
  · subst e; simp only [heldL_a, single_self]; omega
  · rw [heldL_ne (m := n + 1) e, single_ne e]; rfl

theorem countApart {rc : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    (hl : ∀ q ∈ l, 0x44 ≤ q.1) (hR : ∀ q ∈ R, 0x44 ≤ q.1) (hB : ∀ q ∈ B, 0x44 ≤ q.1) :
    AllocView.CountApart ⟨heapOf rc l, R, B⟩ 0x40 :=
  ⟨fun d od hd hne => by
      change heapOf rc l d = some od at hd
      rw [heapOf_ne hne] at hd
      exact .inl (hl _ (mem_of_lookup hd)),
    fun q hq => .inl (hR q hq), fun b hb _ => .inl (hB b hb)⟩

theorem countWord {rc : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    (hr : RcRange rc) (hap : decRef rc ≠ some rc → AllocView.CountApart ⟨heapOf rc l, R, B⟩ 0x40) :
    CountWordAt A ⟨heapOf rc l, R, B⟩ (rdOf pre rc) 0x40 :=
  ⟨aObj rc, heapOf_a rc l, by decide, hr, setRcBytes_at _ rc,
    by rw [aObj_extent]; decide, hap⟩

/-- A count update of `a` from `rc` to `rc'`. -/
theorem rcUpdate {f : Int → Int} {rc rc' : Int} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} (hf : f rc = rc') :
    RcUpdate f 0x40 ⟨heapOf rc l, R, B⟩ (rdOf pre rc) ⟨heapOf rc' l, R, B⟩ (rdOf pre rc') :=
  ⟨aObj rc, heapOf_a rc l, by
      show AllocView.mk _ _ _ = AllocView.mk _ _ _
      rw [show (aObj rc).1.rc = rc from rfl, hf, heapOf_setRc],
    rdOf_rc_writes pre rc rc', by rw [show (aObj rc).1.rc = rc from rfl, hf]; exact setRcBytes_at _ rc'⟩


/-! ## The retain and the drop of `a` -/

theorem apart₀ {rc : Int} : AllocView.CountApart ⟨heapOf rc [], rawAll, []⟩ 0x40 :=
  countApart (fun _ h => nomatch h) (by decide) (fun _ h => nomatch h)

theorem apart₁ {rc : Int} : AllocView.CountApart ⟨heapOf rc l1, r1, b1⟩ 0x40 :=
  countApart (by decide) (by decide) (by decide)

/-- The retain's primitive: `lean_inc_ref` of `a`, `rc₀` to `rc₁`. -/
theorem retain_prim {rc₀ rc₁ : Int} {k : Nat} (hr : RcRange rc₀) (hinc : incRefN rc₀ 1 = rc₁)
    (hsk : incSkipped rc₀ 1 = 0) (hst : ¬ (Layout.rcSticky < rc₀ ∧ rc₀ < 0))
    (hinv : (gs rc₁ (k + 1) [] rawAll [] 0 []).Inv) :
    EnvPrimX A (fun _ => 0) (single 0x40) (gs rc₀ k [] rawAll [] 0 [])
      (gs rc₁ (k + 1) [] rawAll [] 0 []) := by
  have h := PrimX.incRefN (A := A) (s := gs rc₀ k [] rawAll [] 0 []) (a := 0x40) (n := 1) (o := aObj rc₀)
    List.not_mem_nil (heapOf_a rc₀ []) hr (countWord hr fun _ => apart₀)
    (fun _ _ _ => apart₀) (by decide) (.inr hst) (rcUpdate (f := fun rc => incRefN rc 1) (l := []) (R := rawAll) (B := []) (pre := 0) hinc)
  rw [show (aObj rc₀).1.rc = rc₀ from rfl, hsk] at h
  exact ⟨h, heldL_inc k [], rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

/-- The drop's primitive: `lean_dec_ref` of `a`, `rc₁` to `rc₀`, not freeing it. -/
theorem drop_prim {rc₀ rc₁ : Int} {k : Nat} (hr : RcRange rc₁) (hdec : decRef rc₁ = some rc₀)
    (hsk : (if (rawCount rc₁).isSome ∧ rc₀ = rc₁ then [InFlight.skippedDrop 0x40] else []) = [])
    (hinv : (gs rc₀ k l1 r1 b1 0 []).Inv) :
    EnvPrimX A (single 0x40) (fun _ => 0) (gs rc₁ (k + 1) l1 r1 b1 0 [])
      (gs rc₀ k l1 r1 b1 0 []) := by
  have h := PrimX.decRefLive (A := A) (s := gs rc₁ (k + 1) l1 r1 b1 0 []) (a := 0x40) (o := aObj rc₁)
    (by show 1 ≤ heldL (k + 1) l1 0x40; rw [heldL_a]; omega) (heapOf_a rc₁ l1) hdec
    (countWord hr fun _ => apart₁)
    ⟨aObj rc₁, rc₀, heapOf_a rc₁ l1, hdec, rcUpdate (f := fun _ => rc₀) (rc := rc₁) (l := l1) (R := r1) (B := b1) (pre := 0) rfl⟩
  rw [show (aObj rc₁).1.rc = rc₁ from rfl, hsk] at h
  exact ⟨h, heldL_dec k l1, rfl, hinv, rfl, rfl, rfl, rfl, rfl⟩

theorem acc_a {hf : Nat → Nat} {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)}
    {pre : Nat} {pd : List PendingOp} (h : 0 < ma + hf 0x40 ∨ rc = 0) :
    CallAccessible hf (rs rc ha ma l R B pre pd none) 0x40 := by
  rcases h with h | h
  · exact .root (.inl (by simp only [rs, reduceCtorEq, ite_false, heldL_a]; exact h))
  · exact .root (.inr ⟨⟨aObj rc, heapOf_a rc l, h⟩, List.not_mem_nil⟩)

theorem retain_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    [DecidablePred cw] {hf : Nat → Nat} {rc₀ rc₁ : Int} {k : Nat}
    (hp : EnvPrimX A (fun _ => 0) (single 0x40) (gs rc₀ k [] rawAll [] 0 [])
      (gs rc₁ (k + 1) [] rawAll [] 0 []))
    (hQ : ∀ x, Q₀ x → 0 < rc₀ → x ≠ 0x40) (hacc : 0 < hf 0x40 ∨ rc₀ = 0) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (single 0x40) (rs rc₀ k 0 [] rawAll [] 0 [] none)
      (rs rc₁ (k + 1) 1 [] rawAll [] 0 [] none) :=
  .prim hp
    (fun x o hx ho hpos => by
      change heapOf rc₀ [] x = some o at ho
      by_cases e : x = 0x40
      · subst e; rw [heapOf_a] at ho; cases ho; exact absurd rfl (hQ _ hx hpos)
      · show heapOf rc₁ [] x = heapOf rc₀ [] x; rw [heapOf_ne e, heapOf_ne e])
    (fun _ => Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]; exact congrFun (heldL_inc 0 []) q)
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (acc_a (by omega))
      · rcases hx with hx | hx
        · exact absurd (by show heapOf rc₁ [] x = heapOf rc₀ [] x; rw [heapOf_ne e, heapOf_ne e]) hx
        · rw [single_ne e] at hx; exact absurd hx (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl)

theorem drop_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop}
    [DecidablePred cw] {hf : Nat → Nat} {rc₀ rc₁ : Int} {k : Nat}
    (hp : EnvPrimX A (single 0x40) (fun _ => 0) (gs rc₁ (k + 1) l1 r1 b1 0 [])
      (gs rc₀ k l1 r1 b1 0 []))
    (hQ : ∀ x, Q₀ x → 0 < rc₁ → x ≠ 0x40) :
    OwnStepS A Ψ Q₀ Q tid cw hf (single 0x40) (fun _ => 0) (rs rc₁ (k + 1) 1 l1 r1 b1 0 [] none)
      (rs rc₀ k 0 l1 r1 b1 0 [] none) :=
  .prim hp
    (fun x o hx ho hpos => by
      change heapOf rc₁ l1 x = some o at ho
      by_cases e : x = 0x40
      · subst e; rw [heapOf_a] at ho; cases ho; exact absurd rfl (hQ _ hx hpos)
      · show heapOf rc₀ l1 x = heapOf rc₁ l1 x; rw [heapOf_ne e, heapOf_ne e])
    (fun q => by
      simp only [rs, reduceCtorEq, ite_false]
      by_cases e : q = 0x40
      · subst e; rw [heldL_a, single_self]; exact Nat.le_refl _
      · rw [single_ne e]; exact Nat.zero_le _)
    (funext fun q => by
      simp only [rs, reduceCtorEq, ite_false]; exact congrFun (heldL_dec 0 l1) q)
    (fun x hx => by
      by_cases e : x = 0x40
      · subst e; exact .inr (acc_a (.inl (by omega)))
      · rcases hx with hx | hx
        · exact absurd (by show heapOf rc₀ l1 x = heapOf rc₁ l1 x; rw [heapOf_ne e, heapOf_ne e]) hx
        · exact absurd hx (Nat.lt_irrefl 0))
    rfl rfl (GState.callIdle_nil rfl)


/-! ## The fills' writers -/

section Writers

variable {cw : Nat → Prop} [DecidablePred cw]

theorem park_nil {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    (q : Nat) : (gs rc ha l R B pre []).callPark cw q = 0 := by
  simp [GState.callPark, GState.writers, gs]

theorem park_fill {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n d : Nat} (hcw : cw dst) (q : Nat) :
    (gs rc ha l R B pre (wr dst n d)).callPark cw q = if q = dst then 1 else 0 := by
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
    (hrd : ∃ rd₀, WritesOnly rd₀ (rdOf pre rc) (dst + Layout.offSize) 8 ∧ ObjAt A rd₀ dst (hd, .array n []))
    (hword : WordAt (rdOf pre rc) (dst + Layout.offSize) n) :
    PendStepX A (fun _ => 0) (fun _ => 0) (gs rc ha l R B pre []) (gs rc ha l R B pre (wr dst n 0)) :=
  .start (w := decFillW dst n 0) (h := hd) (cap := n) rfl rfl
    (by show heapOf rc l dst = _; rw [heapOf_ne hdst]; exact hH) hrd hrc (Nat.le_refl _)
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
    (hpx : PendStepX A (fun _ => 0) (fun _ => 0) (gs rc ha l R B pre []) (gs rc ha l R B pre (wr dst n 0))) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (fun _ => 0) (rs rc ha 0 l R B pre [] none)
      (rs rc ha 0 l R B pre (wr dst n 0) (some dst)) :=
  .writer hpx (own_of' hcw fun op hop => by
      simp only [rs, gs, wr, List.nil_append, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + GState.callPark cw (gs rc ha l R B pre (wr dst n 0)) q ≤
        (if (none : Option Nat) = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs rc ha l R B pre []) q + 0
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      simp only [reduceCtorEq, ite_false]
      by_cases e : q = dst
      · subst e; simp only [ite_true]; omega
      · simp only [e, ite_false]; omega)
    (fun w hw _ => by
      simp [rs, gs, wr, GState.writers, PendingOp.writer?] at hw; subst hw; exact hQ)
    (fun w v hw _ _ _ => by
      simp [rs, gs, wr] at hw; subst hw
      exact ⟨hd, hother, by show heapOf rc l dst = _; rw [heapOf_ne hdst]; exact hH⟩)
    (funext fun q => by
      show (if some dst = some q then 0 else heldL 0 l q) =
        (if (none : Option Nat) = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs rc ha l R B pre []) q + 0 - 0 -
            GState.callPark cw (gs rc ha l R B pre (wr dst n 0)) q
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      by_cases e : q = dst
      · subst e; simp only [ite_true, reduceCtorEq, ite_false]; omega
      · simp only [Option.some.injEq, Ne.symm e, e, reduceCtorEq, ite_false]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl)

theorem finish_px {rc : Int} {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {dst n : Nat} {o : Obj} (hdst : dst ≠ 0x40) (hH : l.lookup dst = some o)
    (hobj : ObjAt A (rdOf pre rc) dst o) :
    PendStepX A (fun _ => 0) (fun _ => 0) (gs rc ha l R B pre (wr dst n n)) (gs rc ha l R B pre []) :=
  .finish (w := decFillW dst n n) (o := o) (List.mem_singleton_self _) rfl rfl
    (by show heapOf rc l dst = _; rw [heapOf_ne hdst]; exact hH) hobj
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (List.erase_cons_head _ _).symm

theorem finish_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc : Int}
    {ha : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat} {dst n : Nat}
    (hcw : ∀ d, cw d ↔ d = dst) (hm : heldL 0 l dst = 1)
    (hpx : PendStepX A (fun _ => 0) (fun _ => 0) (gs rc ha l R B pre (wr dst n n)) (gs rc ha l R B pre [])) :
    OwnStepS A Ψ Q₀ Q tid cw hf (fun _ => 0) (fun _ => 0) (rs rc ha 0 l R B pre (wr dst n n) (some dst))
      (rs rc ha 0 l R B pre [] none) :=
  .writer hpx (own_of' hcw fun op hop => by
      simp only [rs, gs, wr, List.append_nil, List.mem_singleton] at hop
      exact ⟨_, hop, rfl⟩)
    (fun q => by
      show 0 + GState.callPark cw (gs rc ha l R B pre []) q ≤
        (if some dst = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs rc ha l R B pre (wr dst n n)) q + 0
      rw [park_fill ((hcw dst).2 rfl), park_nil]; omega)
    (fun _ h => by simp [rs, gs, GState.writers] at h)
    (fun _ _ hw => by simp [rs, gs] at hw)
    (funext fun q => by
      show (if (none : Option Nat) = some q then 0 else heldL 0 l q) =
        (if some dst = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs rc ha l R B pre (wr dst n n)) q + 0 - 0 -
            GState.callPark cw (gs rc ha l R B pre []) q
      rw [park_fill ((hcw dst).2 rfl), park_nil]
      by_cases e : q = dst
      · subst e; simp only [ite_true, reduceCtorEq, ite_false]; omega
      · simp only [Option.some.injEq, Ne.symm e, e, reduceCtorEq, ite_false]; omega)
    (fun _ h => by
      rcases h with h | h
      · exact absurd rfl h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun _ _ _ _ _ => rfl) rfl rfl (GState.callIdle_nil rfl)


/-! ### The two stores, of `box 0` into the first fill -/

/-- A store's consumed references (`d` stored before it): none, the word a scalar. -/
abbrev cSt (d : Nat) : Nat → Nat :=
  fun q => if (decFillW 0x680 2 d).movesIn (box 0) && q == box 0 then 1 else 0

theorem cSt_zero (d q : Nat) : cSt d q = 0 := by
  simp [cSt, EdgeWriter.movesIn, decFillW, IsScalar, box]

theorem heap_store {rc : Int} {l l' : List (Nat × Obj)} {o : Obj} (h0 : heapOf rc l' 0x680 = some o)
    (h : ∀ x, x ≠ 0x680 → l'.lookup x = l.lookup x) : heapOf rc l' = (heapOf rc l).set 0x680 o := by
  funext x
  by_cases e : x = 0x680
  · subst e; simp [LeanHeap.set, h0]
  · simp only [LeanHeap.set, e, ite_false]
    by_cases e' : x = 0x40
    · subst e'; rw [heapOf_a, heapOf_a]
    · rw [heapOf_ne e', heapOf_ne e']; exact h x e

/-- The first store, into the empty array, -/
theorem heap_store₀ (rc : Int) : heapOf rc l2m = (heapOf rc l2).set 0x680 (E2.1, .array 2 ([] ++ [box 0])) :=
  heap_store rfl fun x e => by simp [l2, l2m, List.lookup, beq_false_of_ne e]

/-- and the second, extending `[box 0]`. -/
theorem heap_store₁ (rc : Int) :
    heapOf rc l3 = (heapOf rc l2m).set 0x680 (E2.1, .array 2 ([box 0] ++ [box 0])) :=
  heap_store rfl fun x e => by simp [l2m, l3, List.lookup, beq_false_of_ne e]

theorem pend_store₀ : wr 0x680 2 1 = (wr 0x680 2 0).map
    (fun op => if op = .writer (decFillW 0x680 2 0) then .writer ((decFillW 0x680 2 0).stored (box 0))
      else op) := by decide

theorem pend_store₁ : wr 0x680 2 2 = (wr 0x680 2 1).map
    (fun op => if op = .writer (decFillW 0x680 2 1) then .writer ((decFillW 0x680 2 1).stored (box 0))
      else op) := by decide

theorem rdOf_two {rc : Int} {x : Nat} (h : 0x44 ≤ x) : rdOf 2 rc x = rdS x := rdOf_at h (by omega)

/-- The `k`th store writes the `k`th slot alone. -/
theorem rdOf_store {k : Nat} {rc : Int} {x : Nat} (h : ¬ (0x698 + 8 * k ≤ x ∧ x < 0x6a0 + 8 * k)) :
    rdOf (k + 1) rc x = rdOf k rc x := by
  have e : (0x698 + 8 * (k + 1) ≤ x ∧ x < 0x6a8) ↔ (0x698 + 8 * k ≤ x ∧ x < 0x6a8) := by omega
  simp only [rdOf, setRcBytes, rdP, e]

theorem word_slot₀ : WordAt rdS 0x698 (box 0) := by decide +kernel
theorem word_slot₁ : WordAt rdS 0x6a0 (box 0) := by decide +kernel

theorem store_px₀ (rc : Int) (ha : Nat) :
    PendStepX A (cSt 0) (fun _ => 0) (gs rc ha l2 r2 b2 0 (wr 0x680 2 0))
      (gs rc ha l2m r2 b2 1 (wr 0x680 2 1)) :=
  .store (w := decFillW 0x680 2 0) (h := E2.1) (cap := 2) (xs := []) (a := box 0)
    (List.mem_singleton_self _) (by decide) rfl rfl (fun _ e => by simp [decFillW] at e)
    (fun _ e => by simp only [decFillW, EdgeOp.fill.injEq] at e; exact e)
    (fun h => absurd (by decide) h) (fun h => absurd h (by decide))
    (by
      show AllocView.mk (heapOf rc l2m) r2 b2 = AllocView.mk ((heapOf rc l2).set 0x680 _) r2 b2
      rw [heap_store₀])
    (funext fun q => by
      show heldL ha l2m q = heldL ha l2 q - cSt 0 q
      rw [cSt_zero]; rfl)
    rfl rfl rfl rfl rfl rfl pend_store₀
    (fun x hx => by
      simp only [decFillW, Layout.arrayDataOff] at hx
      exact rdOf_store (k := 0) (by omega))
    (fun i hi => by
      have : i < 8 := by simpa [leBytes] using hi
      show rdOf 1 rc (0x698 + i) = _
      rw [rdOf_at (by omega) (by omega)]; exact word_slot₀ i hi)
    List.not_mem_nil rfl (by decide) (fun h => absurd h (by decide))

theorem store_px₁ (rc : Int) (ha : Nat) :
    PendStepX A (cSt 1) (fun _ => 0) (gs rc ha l2m r2 b2 1 (wr 0x680 2 1))
      (gs rc ha l3 r2 b2 2 (wr 0x680 2 2)) :=
  .store (w := decFillW 0x680 2 1) (h := E2.1) (cap := 2) (xs := [box 0]) (a := box 0)
    (List.mem_singleton_self _) (by decide) rfl rfl (fun _ e => by simp [decFillW] at e)
    (fun _ e => by simp only [decFillW, EdgeOp.fill.injEq] at e; exact e)
    (fun h => absurd (by decide) h) (fun h => absurd h (by decide))
    (by
      show AllocView.mk (heapOf rc l3) r2 b2 = AllocView.mk ((heapOf rc l2m).set 0x680 _) r2 b2
      rw [heap_store₁])
    (funext fun q => by
      show heldL ha l3 q = heldL ha l2m q - cSt 1 q
      rw [cSt_zero]; rfl)
    rfl rfl rfl rfl rfl rfl pend_store₁
    (fun x hx => by
      simp only [decFillW, Layout.arrayDataOff] at hx
      exact rdOf_store (k := 1) (by omega))
    (fun i hi => by
      have : i < 8 := by simpa [leBytes] using hi
      show rdOf 2 rc (0x6a0 + i) = _
      rw [rdOf_two (by omega)]; exact word_slot₁ i hi)
    List.not_mem_nil rfl (by decide) (fun h => absurd h (by decide))

theorem store_own {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc : Int}
    {ha d k k' : Nat} {l l' : List (Nat × Obj)} {o : Obj} (hcw : ∀ d, cw d ↔ d = 0x680)
    (hQ : ¬ Q₀ 0x680) (hQa : ∀ x, Q₀ x → x ≠ 0x680)
    (hheap : heapOf rc l' = (heapOf rc l).set 0x680 o) (hheld : heldL 0 l' = heldL 0 l)
    (hpx : PendStepX A (cSt d) (fun _ => 0) (gs rc ha l r2 b2 k (wr 0x680 2 d))
      (gs rc ha l' r2 b2 k' (wr 0x680 2 (d + 1)))) :
    OwnStepS A Ψ Q₀ Q tid cw hf (cSt d) (fun _ => 0) (rs rc ha 0 l r2 b2 k (wr 0x680 2 d) (some 0x680))
      (rs rc ha 0 l' r2 b2 k' (wr 0x680 2 (d + 1)) (some 0x680)) :=
  .writer hpx (own_of' hcw fun op hop => by
      simp only [rs, gs, wr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩)
    (fun q => by
      show cSt d q + GState.callPark cw (gs rc ha l' r2 b2 k' (wr 0x680 2 (d + 1))) q ≤
        (if some 0x680 = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs rc ha l r2 b2 k (wr 0x680 2 d)) q + 0
      rw [cSt_zero, park_fill ((hcw _).2 rfl), park_fill ((hcw _).2 rfl)]; omega)
    (fun w hw _ => by
      simp [rs, gs, wr, GState.writers, PendingOp.writer?] at hw; subst hw; exact hQ)
    (fun w _ hw _ hc _ => by
      simp [rs, gs, wr] at hw; subst hw; exact absurd hc (by simp [decFillW]))
    (funext fun q => by
      show (if some 0x680 = some q then 0 else heldL 0 l' q) =
        (if some 0x680 = some q then 0 else heldL 0 l q) +
          GState.callPark cw (gs rc ha l r2 b2 k (wr 0x680 2 d)) q + 0 - cSt d q -
            GState.callPark cw (gs rc ha l' r2 b2 k' (wr 0x680 2 (d + 1))) q
      rw [hheld, cSt_zero, park_fill ((hcw _).2 rfl), park_fill ((hcw _).2 rfl)]; omega)
    (fun x h => by
      rcases h with h | h
      · by_cases e : x = 0x680
        · subst e
          exact .inr (.inr ⟨decFillW 0x680 2 d, by simp [rs, gs, wr, GState.writers, PendingOp.writer?],
            (hcw _).2 rfl,
            .root (.inl (by simp [PendingOp.parked, decFillW, EdgeWriter.parked, IsScalar, box]))⟩)
        · exact absurd (by
            show heapOf rc l' x = heapOf rc l x
            rw [hheap]; simp [LeanHeap.set, e]) h
      · exact absurd h (Nat.lt_irrefl 0))
    (fun x _ hx _ _ => by
      have e := hQa x hx
      show heapOf rc l' x = heapOf rc l x
      rw [hheap]; simp [LeanHeap.set, e])
    rfl rfl (GState.callIdle_nil rfl)

end Writers


/-! ## The edges' common parts -/

theorem adopts {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {p : Nat} {o : Obj} (hp : p ≠ 0x40) (hl : p ∉ l.map (·.1)) (hwf : o.WF) (hrc : o.1.rc = 1)
    (hrefs : o.2.refs = []) (hH : AllocHeader o) :
    DecAdopts A (fun q => o.2.refs.count q) (single p) (rs rc ha ma l ((p, o.extent) :: R) B pre [] none)
      (rs rc ha ma ((p, o) :: l) R ((p, o.extent) :: B) pre [] none) p o :=
  ⟨adopt_step hp hl hwf hrc hrefs hH,
    by show heapOf rc l p = none; rw [heapOf_ne hp, lookup_none hl],
    by show heapOf rc ((p, o) :: l) p = some o; rw [heapOf_cons hp]; simp⟩

theorem chk0 {rc : Int} {ha ma : Nat} {l : List (Nat × Obj)} {R B : List (Nat × Nat)} {pre : Nat}
    {pd : List PendingOp} {w : Option Nat} (hpd : ∀ tid b, PendingOp.staleCheck tid b ∉ pd) (tid b : Nat) :
    (rs rc ha ma l R B pre pd w).g.pend.count (.staleCheck tid b) = 0 :=
  List.count_eq_zero_of_not_mem (hpd tid b)

theorem nochk_nil (tid b : Nat) : PendingOp.staleCheck tid b ∉ ([] : List PendingOp) := List.not_mem_nil

theorem nochk_wr (dst n d tid b : Nat) : PendingOp.staleCheck tid b ∉ wr dst n d := by simp [wr]

/-- The empty array read size first: the fill's adoption and its start. -/
def rdE : ByteReader := fun x => if 0x688 ≤ x ∧ x < 0x690 then readerOf [(0x680, E2)] x else rdP 0 x

theorem objAt_rdE : ObjAt A rdE 0x680 E2 := by decide +kernel

def rdE' (rc : Int) : ByteReader :=
  fun x => if 0x688 ≤ x ∧ x < 0x690 then readerOf [(0x680, E2)] x else rdOf 0 rc x

theorem objAt_E2 (rc : Int) : ObjAt A (rdE' rc) 0x680 E2 :=
  objAt_rdE.frame fun x hx _ => by
    have : ¬ (0x40 ≤ x ∧ x < 0x44) := by omega
    simp only [rdE', rdE, rdOf, setRcBytes, this, ite_false]

theorem size_E2 (rc : Int) : WordAt (rdOf 0 rc) (0x680 + Layout.offSize) 2 := by
  have h : WordAt rdS 0x688 2 := by decide +kernel
  intro i hi
  have : i < 8 := by simpa [leBytes] using hi
  show rdOf 0 rc (0x688 + i) = _
  rw [rdOf_eq (by omega) (by omega)]; exact h i hi

theorem writes_E2 (rc : Int) : WritesOnly (rdE' rc) (rdOf 0 rc) (0x680 + Layout.offSize) 8 :=
  fun x hx => by
    simp only [Layout.offSize] at hx
    simp only [rdE', show ¬ (0x688 ≤ x ∧ x < 0x690) by omega, ite_false]

theorem reads_E2 (rc : Int) : AdoptReads (rdOf 0 rc) 0x680 E2 :=
  .inr ⟨2, rdE' rc, rfl, ⟨2, Nat.le_refl _, size_E2 rc⟩, writes_E2 rc, objAt_E2 rc, zp_array⟩

theorem reads_Z {p : Nat} (hp : (p, Z) ∈ Ls) (pre : Nat) (rc : Int) (h2 : p + 24 ≤ 0x698 ∨ 0x6a8 ≤ p) :
    AdoptReads (rdOf pre rc) p Z :=
  .inl ⟨objAt_Z hp pre rc h2, zp_array⟩

theorem roles_none (cur : DecCursor) (h : cur.pair = none) (h1 : (0x40 :: cur.addrs).Nodup)
    (h2 : ∀ b ∈ 0x40 :: cur.addrs, ¬ IsScalar b) : DecRoles 0x40 cur :=
  ⟨h1, h2, fun _ _ e => by rw [h] at e; cases e⟩


/-! ## The fills and the result -/

/-- The word after the dividend's drop: the three fills. -/
def wT : List DecAct :=
  [.fillAlloc 2, .fillStart, .fillStore, .fillStore, .fillFinish, .fillAlloc 0, .fillStart, .fillFinish,
    .fillAlloc 0, .fillStart, .fillFinish]

def cu (k : Nat) (f : Option DecFill) : DecCursor := ⟨wT.drop k, none, none, none, f⟩

section Tail

variable (rc : Int) (ha : Nat)

def U0 : RunState := rs rc ha 0 l1 r1 b1 0 [] none
def U1 : RunState := rs rc ha 0 l2 r2 b2 0 [] none
def U2 : RunState := rs rc ha 0 l2 r2 b2 0 (wr 0x680 2 0) (some 0x680)
def U3 : RunState := rs rc ha 0 l2m r2 b2 1 (wr 0x680 2 1) (some 0x680)
def U4 : RunState := rs rc ha 0 l3 r2 b2 2 (wr 0x680 2 2) (some 0x680)
def U5 : RunState := rs rc ha 0 l3 r2 b2 2 [] none
def U6 : RunState := rs rc ha 0 l4 r4 b4 2 [] none
def U7 : RunState := rs rc ha 0 l4 r4 b4 2 (wr 0x700 0 0) (some 0x700)
def U8 : RunState := rs rc ha 0 l4 r4 b4 2 [] none
def U9 : RunState := rs rc ha 0 l5 r5 b5 2 [] none
def U10 : RunState := rs rc ha 0 l5 r5 b5 2 (wr 0x740 0 0) (some 0x740)
def U11 : RunState := rs rc ha 0 l5 r5 b5 2 [] none
def U12 : RunState := rs rc ha 0 l6 [] b6 2 [] none

/-- The fills' edges and the result's adoption. -/
def trT : List RunStep :=
  [⟨true, fun q => E2.2.refs.count q, single 0x680, U1 rc ha⟩, ⟨true, fun _ => 0, fun _ => 0, U2 rc ha⟩,
    ⟨true, cSt 0, fun _ => 0, U3 rc ha⟩, ⟨true, cSt 1, fun _ => 0, U4 rc ha⟩,
    ⟨true, fun _ => 0, fun _ => 0, U5 rc ha⟩,
    ⟨true, fun q => Z.2.refs.count q, single 0x700, U6 rc ha⟩, ⟨true, fun _ => 0, fun _ => 0, U7 rc ha⟩,
    ⟨true, fun _ => 0, fun _ => 0, U8 rc ha⟩,
    ⟨true, fun q => Z.2.refs.count q, single 0x740, U9 rc ha⟩, ⟨true, fun _ => 0, fun _ => 0, U10 rc ha⟩,
    ⟨true, fun _ => 0, fun _ => 0, U11 rc ha⟩,
    ⟨true, fun q => S.2.refs.count q, single 0x800, U12 rc ha⟩]

end Tail

section TailEdges

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc : Int} {ha : Nat}

theorem e_fa2 :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cu 0 none) (fun q => E2.2.refs.count q) (single 0x680)
      (U0 rc ha) (U1 rc ha) (.idle, cu 1 (some (.allocated 0x680 2))) :=
  ⟨.inl ⟨rfl, rfl, adopt_own (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩ (reads_E2 rc)⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillAlloc 2, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      keepsBut_of (fun _ h => by simp [cu, DecCursor.liveAddrs] at h)
        (keepsA (by rfl) (single_ne (by decide)) (by simp) (by simp)),
      retiredKept_of rfl, 0x680, E2.1, rfl, by decide,
      adopts (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩, rfl, rfl, size_E2 rc⟩⟩

theorem callW_U12 : (U1 rc ha).g.callW [] (U2 rc ha).g = [0x680] := by
  simp [GState.callW, GState.writers, U1, U2, rs, gs, wr, PendingOp.writer?, decFillW]

theorem callW_U23 : (U2 rc ha).g.callW [0x680] (U3 rc ha).g = [0x680] := by
  simp [GState.callW, GState.writers, U2, U3, rs, gs, wr, PendingOp.writer?, decFillW]

theorem callW_U34 : (U3 rc ha).g.callW [0x680] (U4 rc ha).g = [0x680] := by
  simp [GState.callW, GState.writers, U3, U4, rs, gs, wr, PendingOp.writer?, decFillW]

theorem callW_U45 : (U4 rc ha).g.callW [0x680] (U5 rc ha).g = [] := by
  simp [GState.callW, GState.writers, U4, U5, rs, gs]

theorem e_fs2 (hQ : ∀ x, Q₀ x → x = 0x40) :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cu 1 (some (.allocated 0x680 2))) (fun _ => 0) (fun _ => 0)
      (U1 rc ha) (U2 rc ha) (.idle, cu 2 (some (.started 0x680 2 0))) :=
  have hpx := start_px (rc := rc) (ha := ha) (l := l2) (R := r2) (B := b2) (pre := 0) (dst := 0x680)
    (n := 2) (hd := E2.1) (by decide) rfl rfl (by rw [heldL_ne (m := 0) (by decide)]; decide)
    ⟨rdE' rc, writes_E2 rc, objAt_E2 rc⟩ (size_E2 rc)
  ⟨.inl ⟨rfl, rfl, start_own (fun d => by rw [callW_U12]; simp) (by decide)
      (fun h => absurd (hQ _ h) (by decide)) rfl rfl (by decide) hpx⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillStart, rfl, rfl, rfl, rfl, rfl, rfl, retiredKept_of rfl, 0x680, 2, rfl, rfl, by decide,
      keepsBut_of (by decide) (keepsA rfl rfl (by simp) (by simp)), hpx, rfl⟩⟩

/-- The first store, into the empty array. -/
theorem e_st₀ (hQ : ∀ x, Q₀ x → x = 0x40) :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [0x680] (.idle, cu 2 (some (.started 0x680 2 0))) (cSt 0) (fun _ => 0)
      (U2 rc ha) (U3 rc ha) (.idle, cu 3 (some (.started 0x680 2 1))) :=
  ⟨.inl ⟨rfl, rfl, store_own (fun d => by rw [callW_U23]; simp)
      (fun h => absurd (hQ _ h) (by decide)) (fun x h => by rw [hQ x h]; decide) (heap_store₀ rc) rfl
      (store_px₀ rc ha)⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillStore, rfl, rfl, rfl, rfl, rfl, rfl, 0x680, 2, 0, rfl, rfl, by decide,
      List.mem_singleton_self _, by decide,
      keepsBut_of (by decide) (keepsA (cSt_zero _ _) rfl (by simp) (by simp)), retiredKept_of rfl,
      List.mem_singleton_self _, store_px₀ rc ha, pend_store₀⟩⟩

/-- **The second store, extending `[box 0]`.** -/
theorem e_st₁ (hQ : ∀ x, Q₀ x → x = 0x40) :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [0x680] (.idle, cu 3 (some (.started 0x680 2 1))) (cSt 1) (fun _ => 0)
      (U3 rc ha) (U4 rc ha) (.idle, cu 4 (some (.started 0x680 2 2))) :=
  ⟨.inl ⟨rfl, rfl, store_own (fun d => by rw [callW_U34]; simp)
      (fun h => absurd (hQ _ h) (by decide)) (fun x h => by rw [hQ x h]; decide) (heap_store₁ rc) rfl
      (store_px₁ rc ha)⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillStore, rfl, rfl, rfl, rfl, rfl, rfl, 0x680, 2, 1, rfl, rfl, by decide,
      List.mem_singleton_self _, by decide,
      keepsBut_of (by decide) (keepsA (cSt_zero _ _) rfl (by simp) (by simp)), retiredKept_of rfl,
      List.mem_singleton_self _, store_px₁ rc ha, pend_store₁⟩⟩

theorem e_fi2 :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [0x680] (.idle, cu 4 (some (.started 0x680 2 2))) (fun _ => 0)
      (fun _ => 0) (U4 rc ha) (U5 rc ha) (.idle, cu 5 none) :=
  ⟨.inl ⟨rfl, rfl, finish_own (fun d => by rw [callW_U45]; simp) (by decide)
      (finish_px (by decide) rfl (objAt_F2 rc))⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillFinish, rfl, rfl, rfl, rfl, rfl, rfl, rfl, retiredKept_of rfl, 0x680, 2, rfl,
      List.mem_singleton_self _, by decide, keepsBut_of (by decide) (keepsA rfl rfl (by simp) (by simp)),
      List.mem_singleton_self _, finish_px (by decide) rfl (objAt_F2 rc), (List.erase_cons_head _ _).symm⟩⟩


theorem size_Z {p : Nat} (hp : 0x44 ≤ p) (h : WordAt rdS (p + Layout.offSize) 0) :
    WordAt (rdOf 2 rc) (p + Layout.offSize) 0 := by
  intro i hi
  rw [rdOf_two (by simp only [Layout.offSize]; omega)]; exact h i hi

theorem objAt_Zf {p : Nat} (hp : (p, Z) ∈ Ls) (h2 : p + 24 ≤ 0x698 ∨ 0x6a8 ≤ p) :
    ObjAt A (rdOf 2 rc) p Z := objAt_Z hp 2 rc h2

theorem e_fa0 :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cu 5 none) (fun q => Z.2.refs.count q) (single 0x700)
      (U5 rc ha) (U6 rc ha) (.idle, cu 6 (some (.allocated 0x700 0))) :=
  ⟨.inl ⟨rfl, rfl, adopt_own (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩
      (reads_Z (by decide) 2 rc (by decide))⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillAlloc 0, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      keepsBut_of (fun _ h => by simp [cu, DecCursor.liveAddrs] at h)
        (keepsA (by rfl) (single_ne (by decide)) (by simp) (by simp)),
      retiredKept_of rfl, 0x700, Z.1, rfl, by decide,
      adopts (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩, rfl, rfl,
      size_Z (by decide) (by decide +kernel)⟩⟩

theorem e_fs0 (hQ : ∀ x, Q₀ x → x = 0x40) :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cu 6 (some (.allocated 0x700 0))) (fun _ => 0) (fun _ => 0)
      (U6 rc ha) (U7 rc ha) (.idle, cu 7 (some (.started 0x700 0 0))) :=
  have hpx := start_px (rc := rc) (ha := ha) (l := l4) (R := r4) (B := b4) (pre := 2) (dst := 0x700)
    (n := 0) (hd := Z.1) (by decide) rfl rfl (by rw [heldL_ne (m := 0) (by decide)]; decide)
    ⟨rdOf 2 rc, fun _ _ => rfl, objAt_Zf (by decide) (by decide)⟩ (size_Z (by decide) (by decide +kernel))
  ⟨.inl ⟨rfl, rfl, start_own (fun d => by
        simp [GState.callW, GState.writers, U6, U7, rs, gs, wr, PendingOp.writer?, decFillW])
      (by decide) (fun h => absurd (hQ _ h) (by decide)) rfl rfl (by decide) hpx⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillStart, rfl, rfl, rfl, rfl, rfl, rfl, retiredKept_of rfl, 0x700, 0, rfl, rfl, by decide,
      keepsBut_of (by decide) (keepsA rfl rfl (by simp) (by simp)), hpx, rfl⟩⟩

theorem e_fi0 :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [0x700] (.idle, cu 7 (some (.started 0x700 0 0))) (fun _ => 0)
      (fun _ => 0) (U7 rc ha) (U8 rc ha) (.idle, cu 8 none) :=
  have hpx := finish_px (rc := rc) (ha := ha) (l := l4) (R := r4) (B := b4) (pre := 2) (dst := 0x700)
    (n := 0) (by decide) rfl (objAt_Zf (by decide) (by decide))
  ⟨.inl ⟨rfl, rfl, finish_own (fun d => by simp [GState.callW, GState.writers, U7, U8, rs, gs])
      (by decide) hpx⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillFinish, rfl, rfl, rfl, rfl, rfl, rfl, rfl, retiredKept_of rfl, 0x700, 0, rfl,
      List.mem_singleton_self _, by decide, keepsBut_of (by decide) (keepsA rfl rfl (by simp) (by simp)),
      List.mem_singleton_self _, hpx, (List.erase_cons_head _ _).symm⟩⟩

theorem e_fa0' :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cu 8 none) (fun q => Z.2.refs.count q) (single 0x740)
      (U8 rc ha) (U9 rc ha) (.idle, cu 9 (some (.allocated 0x740 0))) :=
  ⟨.inl ⟨rfl, rfl, adopt_own (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩
      (reads_Z (by decide) 2 rc (by decide))⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillAlloc 0, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      keepsBut_of (fun _ h => by simp [cu, DecCursor.liveAddrs] at h)
        (keepsA (by rfl) (single_ne (by decide)) (by simp) (by simp)),
      retiredKept_of rfl, 0x740, Z.1, rfl, by decide,
      adopts (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩, rfl, rfl,
      size_Z (by decide) (by decide +kernel)⟩⟩

theorem e_fs0' (hQ : ∀ x, Q₀ x → x = 0x40) :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cu 9 (some (.allocated 0x740 0))) (fun _ => 0) (fun _ => 0)
      (U9 rc ha) (U10 rc ha) (.idle, cu 10 (some (.started 0x740 0 0))) :=
  have hpx := start_px (rc := rc) (ha := ha) (l := l5) (R := r5) (B := b5) (pre := 2) (dst := 0x740)
    (n := 0) (hd := Z.1) (by decide) rfl rfl (by rw [heldL_ne (m := 0) (by decide)]; decide)
    ⟨rdOf 2 rc, fun _ _ => rfl, objAt_Zf (by decide) (by decide)⟩ (size_Z (by decide) (by decide +kernel))
  ⟨.inl ⟨rfl, rfl, start_own (fun d => by
        simp [GState.callW, GState.writers, U9, U10, rs, gs, wr, PendingOp.writer?, decFillW])
      (by decide) (fun h => absurd (hQ _ h) (by decide)) rfl rfl (by decide) hpx⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillStart, rfl, rfl, rfl, rfl, rfl, rfl, retiredKept_of rfl, 0x740, 0, rfl, rfl, by decide,
      keepsBut_of (by decide) (keepsA rfl rfl (by simp) (by simp)), hpx, rfl⟩⟩

theorem e_fi0' :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [0x740] (.idle, cu 10 (some (.started 0x740 0 0))) (fun _ => 0)
      (fun _ => 0) (U10 rc ha) (U11 rc ha) (.idle, cu 11 none) :=
  have hpx := finish_px (rc := rc) (ha := ha) (l := l5) (R := r5) (B := b5) (pre := 2) (dst := 0x740)
    (n := 0) (by decide) rfl (objAt_Zf (by decide) (by decide))
  ⟨.inl ⟨rfl, rfl, finish_own (fun d => by simp [GState.callW, GState.writers, U10, U11, rs, gs])
      (by decide) hpx⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.fillFinish, rfl, rfl, rfl, rfl, rfl, rfl, rfl, retiredKept_of rfl, 0x740, 0, rfl,
      List.mem_singleton_self _, by decide, keepsBut_of (by decide) (keepsA rfl rfl (by simp) (by simp)),
      List.mem_singleton_self _, hpx, (List.erase_cons_head _ _).symm⟩⟩

/-- **The result's adoption, a private edge**: the string `Nat.repr x₃`
adopted encoded, the cursor done. -/
theorem e_res :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cu 11 none) (fun q => S.2.refs.count q) (single 0x800)
      (U11 rc ha) (U12 rc ha) (.idle, cu 11 none) :=
  ⟨.inl ⟨rfl, rfl, adopt_own (by decide) (by decide) S_wf.1 rfl rfl ⟨rfl, .inl rfl⟩
      (.inl ⟨objAt_S 2 rc, zp_string⟩)⟩,
    roles_none _ rfl (by decide) (by decide),
    .inr ⟨rfl, rfl, rfl,
      fun _ => ⟨by simp [cu, wT], by simp [cu, wT]⟩, rfl,
      .inl ⟨adopt_step (by decide) (by decide) S_wf.1 rfl rfl ⟨rfl, .inl rfl⟩, rfl, rfl,
        fun x o hx hx' => by
          change heapOf rc l5 x = none at hx
          change heapOf rc l6 x = some o at hx'
          rw [l6, heapOf_cons (by decide)] at hx'
          by_cases e : x = 0x800
          · subst e; simp only [ite_true, Option.some.injEq] at hx'; subst hx'; exact objAt_S 2 rc
          · simp only [e, ite_false] at hx'; rw [hx] at hx'; cases hx'⟩,
      by simp [WriterEdge, liveWriters, GState.callW, GState.writers, U11, U12, rs, gs], rfl,
      keepsBut_of (fun _ h => by simp [cu, DecCursor.liveAddrs] at h)
        (keepsA (by rfl) (single_ne (by decide)) (by simp) (by simp)),
      retiredKept_of rfl,
      fun b _ y i => by
        change ((heapOf rc l6 y).bind fun o => o.2.fields[i]?) = some b ↔
          ((heapOf rc l5 y).bind fun o => o.2.fields[i]?) = some b
        rw [l6, heapOf_cons (by decide)]
        by_cases e : y = 0x800
        · subst e
          have h1 : heapOf rc l5 0x800 = none := by rw [heapOf_ne (by decide)]; rfl
          simp [h1, S, strObj, ObjBody.fields]
        · simp [e]⟩⟩

end TailEdges


/-! ## The spine's guards -/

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

/-! ## The fills' run -/

theorem tail {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} (rc : Int) (ha : Nat)
    (hQ : ∀ x, Q₀ x → x = 0x40) :
    GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ Q₀ Q tid 0x40 hf) (DecEnvE tid) Q (fun _ => False)
      tid hf [] (.idle, cu 0 none) (U0 rc ha) (trT rc ha) (.idle, DecCursor.start []) := by
  refine .own e_fa2 (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own (e_fs2 hQ) (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own (e_st₀ hQ) (gChk fun b => nochk_wr _ _ _ tid b)
    (fun _ => by simp [U2, U3, rs, gs, wr, decFillW]) (gSlot fun b => nochk_wr _ _ _ tid b) ?_
  refine .own (e_st₁ hQ) (gChk fun b => nochk_wr _ _ _ tid b)
    (fun _ => by simp [U3, U4, rs, gs, wr, decFillW]) (gSlot fun b => nochk_wr _ _ _ tid b) ?_
  refine .own e_fi2 (gChk fun b => nochk_wr _ _ _ tid b)
    (fun _ => by simp [U4, U5, rs, gs, wr]) (gSlot fun b => nochk_wr _ _ _ tid b) ?_
  refine .own e_fa0 (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own (e_fs0 hQ) (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own e_fi0 (gChk fun b => nochk_wr _ _ _ tid b)
    (fun _ => by simp [U7, U8, rs, gs, wr]) (gSlot fun b => nochk_wr _ _ _ tid b) ?_
  refine .own e_fa0' (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own (e_fs0' hQ) (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own e_fi0' (gChk fun b => nochk_wr _ _ _ tid b)
    (fun _ => by simp [U10, U11, rs, gs, wr]) (gSlot fun b => nochk_wr _ _ _ tid b) ?_
  refine .own e_res (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  exact .done _ _ _


/-! ## The retain, the root accumulator, the dividend's drop -/

/-- The cursors before the fills: the root accumulator bound from its
adoption to the dividend's drop. -/
def cA : DecCursor := ⟨.accAlloc :: .decWhole .dividend :: wT, none, none, none, none⟩
def cD : DecCursor := ⟨.decWhole .dividend :: wT, some 0x600, none, none, none⟩

section Head

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

def P0 (rc : Int) (k : Nat) : RunState := rs rc k 0 [] rawAll [] 0 [] none
def P1 (rc : Int) (k : Nat) : RunState := rs rc k 1 [] rawAll [] 0 [] none
def P2 (rc : Int) (k : Nat) : RunState := rs rc k 1 l1 r1 b1 0 [] none

theorem e_acc {rc : Int} {k : Nat} :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cA) (fun q => Z.2.refs.count q) (single 0x600)
      (P1 rc k) (P2 rc k) (.idle, cD) :=
  ⟨.inl ⟨rfl, rfl, adopt_own (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩
      (reads_Z (by decide) 0 rc (by decide))⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.accAlloc, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      keepsBut_of (fun _ h => by simp [cA, DecCursor.liveAddrs] at h)
        (keepsA (by rfl) (single_ne (by decide)) (by simp) (by simp)),
      retiredKept_of rfl, 0x600, Z.1, rfl, by decide,
      adopts (by decide) (by decide) (by decide) rfl rfl ⟨rfl, .inl rfl⟩, rfl, rfl⟩⟩

theorem e_drop {rc₀ rc₁ : Int} {k : Nat}
    (hp : EnvPrimX A (single 0x40) (fun _ => 0) (gs rc₁ (k + 1) l1 r1 b1 0 [])
      (gs rc₀ k l1 r1 b1 0 []))
    (hQ : ∀ x, Q₀ x → 0 < rc₁ → x ≠ 0x40) (hdec : decRef rc₁ = some rc₀) (hw : 1 < rc₁ ∨ rc₀ = rc₁) :
    DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cD) (single 0x40) (fun _ => 0)
      (P2 rc₁ (k + 1)) (U0 rc₀ k) (.idle, cu 0 none) :=
  ⟨.inl ⟨rfl, rfl, drop_own hp hQ⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.decWhole .dividend, rfl, rfl, rfl, by simp only [ite_true]; rfl, rfl, rfl, rfl,
      fun _ => rfl, fun _ => rfl, hp,
      aObj rc₁, rc₀, heapOf_a rc₁ l1, hdec, hw, (heapOf_setRc rc₁ rc₀ l1).symm⟩⟩

end Head


/-! ## The run, its entry and its result -/

/-- The run: the retain, the root accumulator, the dividend's drop, the fills, the result. -/
def trH (rc₀ rc₁ : Int) (k : Nat) : List RunStep :=
  ⟨true, fun _ => 0, single 0x40, P1 rc₁ (k + 1)⟩ ::
    ⟨true, fun q => Z.2.refs.count q, single 0x600, P2 rc₁ (k + 1)⟩ ::
    ⟨true, single 0x40, fun _ => 0, U0 rc₀ k⟩ :: trT rc₀ k

theorem spine {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {rc₀ rc₁ : Int} {k : Nat}
    {act : DecAct}
    (h₁ : DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, DecCursor.start (act :: .accAlloc :: .decWhole .dividend :: wT))
      (fun _ => 0) (single 0x40) (P0 rc₀ k) (P1 rc₁ (k + 1)) (.idle, cA))
    (h₃ : DecOwnE A Ψ Q₀ Q tid 0x40 hf [] (.idle, cD) (single 0x40) (fun _ => 0)
      (P2 rc₁ (k + 1)) (U0 rc₀ k) (.idle, cu 0 none))
    (hQ : ∀ x, Q₀ x → x = 0x40) :
    GRunS.SeqOn A Ψ (PhaseR × DecCursor) (DecOwnE A Ψ Q₀ Q tid 0x40 hf) (DecEnvE tid) Q (fun _ => False)
      tid hf [] (.idle, DecCursor.start (act :: .accAlloc :: .decWhole .dividend :: wT)) (P0 rc₀ k)
      (trH rc₀ rc₁ k) (.idle, DecCursor.start []) := by
  refine .own h₁ (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own e_acc (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  refine .own h₃ (gChk fun b => nochk_nil tid b) (gWnil rfl) (gSlot fun b => nochk_nil tid b) ?_
  exact tail rc₀ k hQ

theorem isNat_a (rc : Int) (l : List (Nat × Obj)) : IsNat (heapOf rc l) 0x40 x₃ := by
  have hs : ¬ SmallNat x₃ := by decide +kernel
  unfold IsNat
  simp only [hs, ↓reduceIte]
  refine ⟨⟨by decide, (aObj rc).1, 1280, ?_, rfl, rfl⟩, by rw [bytes_len]; decide⟩
  rw [heapOf_a]; simp [aObj]

theorem entry (tid : Nat) (rc : Int) (k : Nat) : DecEntry tid 0x40 x₃ (P0 rc k) :=
  ⟨by simp [ClosedEntry, GState.releasers, P0, rs, gs], fun b => nochk_nil tid b, isNat_a rc [],
    by decide, split⟩

theorem trH_length (rc₀ rc₁ : Int) (k : Nat) : (trH rc₀ rc₁ k).length = 15 := rfl

theorem result (rc₀ rc₁ : Int) (k : Nat) : DecReturn (P0 rc₀ k) (trH rc₀ rc₁ k) 0x800 x₃ :=
  ⟨⟨14, ⟨true, fun q => S.2.refs.count q, single 0x800, U12 rc₀ k⟩, rfl, rfl,
      by show heapOf rc₀ l5 0x800 = none; rw [heapOf_ne (by decide)]; rfl,
      fun j hj hj' => by
        rw [trH_length] at hj'
        obtain rfl : j = 15 := by omega
        show (heapOf rc₀ l6 0x800).isSome = true
        rw [heapOf_ne (by decide)]; rfl⟩,
    by
      show IsString (heapOf rc₀ l6) 0x800 (Nat.repr x₃)
      exact ⟨by decide, S.1, 3073, by rw [heapOf_ne (by decide)]; rfl, rfl⟩,
    by show (if (none : Option Nat) = some 0x800 then 0 else heldL 0 l6 0x800) = 1; decide⟩

theorem expands {act : DecAct} (h : DecEvExp (.retainA .export) [act]) :
    DecExpands x₃ (act :: .accAlloc :: .decWhole .dividend :: wT) := by
  unfold DecExpands; rw [skel]
  show DecEvsExp _ ([act] ++ ([.accAlloc] ++ ([.decWhole .dividend] ++
    ((DecAct.fillAlloc 2 :: .fillStart :: List.replicate 2 .fillStore ++ [.fillFinish]) ++
    ((DecAct.fillAlloc 0 :: .fillStart :: List.replicate 0 .fillStore ++ [.fillFinish]) ++
    ((DecAct.fillAlloc 0 :: .fillStart :: List.replicate 0 .fillStore ++ [.fillFinish]) ++ []))))))
  exact .cons h (.cons .allocAcc (.cons (.dropWhole .dividend) (.cons (.fill 2) (.cons (.fill 0)
    (.cons (.fill 0) .nil)))))


/-! ## The persistent reading: `Q₀ = Q`, `a` at count 0 -/

/-- `a`, protected from the other threads. -/
abbrev Qa : Nat → Prop := (· = 0x40)

section Persistent

/-- The caller holds nothing of `a`: it is persistent, reached as such. -/
abbrev hfP : Nat → Nat := fun _ => 0

def wordP : List DecAct := .incSkip :: .accAlloc :: .decWhole .dividend :: wT
def trP : List RunStep := trH 0 0 0

theorem invP1 : (gs 0 (0 + 1) [] rawAll [] 0 []).Inv :=
  ⟨globalCount_of_check (l := [(0x40, aObj 0)]) (hl := [(0x40, 1)]) (L := []) (D := []) (by decide +kernel),
    fun _ h => by cases h⟩

theorem invP3 : (gs 0 0 l1 r1 b1 0 []).Inv :=
  ⟨globalCount_of_check (l := [(0x40, aObj 0), (0x600, Z)]) (hl := [(0x40, 0), (0x600, 1)]) (L := [])
    (D := []) (by decide +kernel), fun _ h => by cases h⟩

/-- The export's retain at the persistent count: `incSkip`, nothing written. -/
theorem e_retP :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, DecCursor.start wordP) (fun _ => 0) (single 0x40)
      (P0 0 0) (P1 0 (0 + 1)) (.idle, cA) :=
  have hp := retain_prim (rc₀ := 0) (rc₁ := 0) (k := 0) (by unfold RcRange; decide) (by decide) (by decide) (by decide)
    invP1
  ⟨.inl ⟨rfl, rfl, retain_own hp (fun _ _ h => absurd h (by decide)) (.inr rfl)⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.incSkip, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hp,
      ⟨aObj 0, heapOf_a 0 [], .inl rfl⟩,
      rcUpdate (f := fun rc => incRefN rc 1) (l := []) (R := rawAll) (B := []) (pre := 0) (by decide)⟩⟩

theorem e_dropP :
    DecOwnE A [] Qa Qa 0 0x40 hfP [] (.idle, cD) (single 0x40) (fun _ => 0) (P2 0 (0 + 1)) (U0 0 0)
      (.idle, cu 0 none) :=
  e_drop (drop_prim (rc₀ := 0) (rc₁ := 0) (k := 0) (by unfold RcRange; decide) (by decide) (by decide) invP3)
    (fun _ _ h => absurd h (by decide)) (by decide) (.inr rfl)

theorem held_leP (q : Nat) : (P0 0 0).mine q + hfP q ≤ (P0 0 0).g.held q := by
  show (if (none : Option Nat) = some q then 0 else heldL 0 [] q) + 0 ≤ heldL 0 [] q
  simp

theorem tlP : (P0 0 0).ThreadLocal hfP := RunState.threadLocal_of_ofList [(0x40, aObj 0)]

theorem discP₀ : Discipline Qa hfP (P0 0 0) where
  inv := ⟨globalCount_of_check (l := [(0x40, aObj 0)]) (hl := [(0x40, 0)]) (L := []) (D := [])
    (by decide +kernel), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_leP
  committed := RunState.committed_of_nil rfl held_leP
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList [(0x40, aObj 0)]
  threadLocal := tlP
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha ho h := by
    subst ha; change heapOf 0 [] 0x40 = some o at ho; rw [heapOf_a] at ho; cases ho
    exact absurd h (by decide)
  owned a o ha ho hu := by
    subst ha; change heapOf 0 [] 0x40 = some o at ho; rw [heapOf_a] at ho; cases ho
    exact absurd hu (by decide)
  staleSource _ _ h := absurd h (by simp [P0, rs, gs])
  pendingEdge := .of_nil rfl fun _ _ => rfl
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · exact List.mem_append_left _ h
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem discP : DisciplineS Qa (fun _ => False) hfP [] (P0 0 0) := DisciplineS.iff_nil.mpr discP₀

/-- **The decimal split path's trace, at the persistent reading**:
`x₃` (160 limbs) at `0x40`, persistent; the word `wordP` expanding its
skeleton; the run `trP`; the result `Nat.repr x₃` at `0x800`. -/
theorem traceP : DecTraceOn A [] Qa Qa 0 hfP 0x40 x₃ 0x800 (P0 0 0) trP wordP :=
  ⟨entry 0 0 0, expands (.retSkip .export), spine e_retP e_dropP (fun _ h => h), result 0 0 0⟩

/-- **Its embedding and sign** (`DecTraceOn.embed_disc`, `DecTraceOn.sign`). -/
theorem embedP : ∃ log, DecEmbedded A [] Qa 0 hfP 0x40 (P0 0 0) trP wordP log :=
  DecTraceOn.embed_disc traceP discP rfl rfl

theorem signP : ∃ log, DecEmbedded A [] Qa 0 hfP 0x40 (P0 0 0) trP wordP log ∧
    DecSign 0x40 (P0 0 0) trP log :=
  DecTraceOn.sign traceP discP rfl rfl

end Persistent


/-! ## The lent reading: `Q₀ = Q \ {a}`, `a` at count 1, the caller's -/

section Lent

/-- The lent reading: the call's own edges read `a` as unprotected. -/
abbrev Qlent : Nat → Prop := fun b => Qa b ∧ b ≠ 0x40
/-- The caller's one reference to `a`. -/
abbrev hfL : Nat → Nat := heldOf [(0x40, 1)]

def wordL : List DecAct := .incImm :: .accAlloc :: .decWhole .dividend :: wT
def trL : List RunStep := trH 1 2 1

theorem invL1 : (gs 2 (1 + 1) [] rawAll [] 0 []).Inv :=
  ⟨globalCount_of_check (l := [(0x40, aObj 2)]) (hl := [(0x40, 2)]) (L := []) (D := []) (by decide +kernel),
    fun _ h => by cases h⟩

theorem invL3 : (gs 1 1 l1 r1 b1 0 []).Inv :=
  ⟨globalCount_of_check (l := [(0x40, aObj 1), (0x600, Z)]) (hl := [(0x40, 1), (0x600, 1)]) (L := [])
    (D := []) (by decide +kernel), fun _ h => by cases h⟩

/-- The export's retain at the lent count: `incImm`, 1 to 2. -/
theorem e_retL :
    DecOwnE A [] Qlent Qa 0 0x40 hfL [] (.idle, DecCursor.start wordL) (fun _ => 0) (single 0x40)
      (P0 1 1) (P1 2 (1 + 1)) (.idle, cA) :=
  have hp := retain_prim (rc₀ := 1) (rc₁ := 2) (k := 1) (by unfold RcRange; decide) (by decide)
    (by decide) (by decide) invL1
  ⟨.inl ⟨rfl, rfl, retain_own hp (fun _ h _ => h.2) (.inl (by decide))⟩,
    roles_none _ rfl (by decide) (by decide),
    .inl ⟨.incImm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, hp,
      ⟨aObj 1, heapOf_a 1 [], by decide⟩,
      rcUpdate (f := fun rc => incRefN rc 1) (l := []) (R := rawAll) (B := []) (pre := 0) (by decide)⟩⟩

/-- The dividend's drop, 2 to 1. -/
theorem e_dropL :
    DecOwnE A [] Qlent Qa 0 0x40 hfL [] (.idle, cD) (single 0x40) (fun _ => 0) (P2 2 (1 + 1)) (U0 1 1)
      (.idle, cu 0 none) :=
  e_drop (drop_prim (rc₀ := 1) (rc₁ := 2) (k := 1) (by unfold RcRange; decide) (by decide) (by decide)
    invL3) (fun _ h _ => h.2) (by decide) (.inl (by decide))

theorem held_leL (q : Nat) : (P0 1 1).mine q + hfL q ≤ (P0 1 1).g.held q := by
  show (if (none : Option Nat) = some q then 0 else heldL 0 [] q) + heldOf [(0x40, 1)] q ≤ heldL 1 [] q
  simp only [reduceCtorEq, ite_false]
  by_cases e : q = 0x40
  · subst e; rw [heldL_a, heldL_a, heldOf_cons_self]; decide
  · rw [heldL_ne (m := 1) e, heldOf_cons_ne e]; simp [heldOf, List.lookup]

theorem tlL : (P0 1 1).ThreadLocal hfL := RunState.threadLocal_of_ofList [(0x40, aObj 1)]

theorem callAccL : CallAccessible hfL (P0 1 1) 0x40 := acc_a (.inl (by decide))

theorem discL₀ : Discipline Qa hfL (P0 1 1) where
  inv := ⟨globalCount_of_check (l := [(0x40, aObj 1)]) (hl := [(0x40, 1)]) (L := []) (D := [])
    (by decide +kernel), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_leL
  committed := RunState.committed_of_nil rfl held_leL
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList [(0x40, aObj 1)]
  threadLocal := tlL
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha ho h := by
    subst ha; change heapOf 1 [] 0x40 = some o at ho; rw [heapOf_a] at ho; cases ho
    exact absurd h (by decide)
  owned a o ha ho hu := by subst ha; exact tlL _ o callAccL ho hu
  staleSource _ _ h := absurd h (by simp [P0, rs, gs])
  pendingEdge := .of_nil rfl fun _ _ => rfl
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · exact List.mem_append_left _ h
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem discL : DisciplineS Qa (fun _ => False) hfL [] (P0 1 1) := DisciplineS.iff_nil.mpr discL₀

/-- **The decimal split path's trace, at the lent reading**: `x₃` at
`0x40` at count 1, the caller's one reference; the word `wordL`; the run
`trL`, every edge the call's. -/
theorem traceL : DecTraceOn A [] Qlent Qa 0 hfL 0x40 x₃ 0x800 (P0 1 1) trL wordL :=
  ⟨entry 0 1 1, expands (.retImm .export), spine e_retL e_dropL (fun _ h => h.1), result 1 2 1⟩

theorem seqL : ∀ st ∈ trL, st.own = true := by simp [trL, trH, trT]

/-- **Its sign, sequentially** (`DecTraceOn.unshared_sign`). -/
theorem signL : ∃ log, DecProv A [] Qlent Qa 0 hfL 0x40 (P0 1 1) trL wordL log ∧
    tempEvSkips 0x40 log = [] ∧ DecSign 0x40 (P0 1 1) trL log :=
  DecTraceOn.unshared_sign traceL seqL (heapOf_a 1 []) (by decide) (by decide)

/-- **and by the env-capable theorem** (`DecTraceOn.unshared_sign_env`), here applied to a run
whose edges are all the call's own (`seqL`). -/
theorem signL_env :
    (∀ k, ∃ o, (RunStep.last (P0 1 1) (trL.take k)).g.V.heap 0x40 = some o ∧ 0 < o.1.rc) ∧
    ∃ log, DecProv A [] Qlent Qa 0 hfL 0x40 (P0 1 1) trL wordL log ∧
      tempEvSkips 0x40 log = [] ∧ DecSign 0x40 (P0 1 1) trL log :=
  DecTraceOn.unshared_sign_env traceL discL (by decide) (heapOf_a 1 []) (by decide) (by decide)

end Lent

end LeanObjectModelTests.DecWitness
