/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.DecGrammar

/-!
# The decimal path's narrowed arms on complete concrete steps (OP3-5-WRITERS-DEC)

`LeanObjectModel/DecGrammar.lean`'s `zeroDecProj` arm and `DecPrivForm`'s
copy disjunct, on whole steps: every premise of the arm met, the
post-state's global invariant included, from bytes that encode the view.
`DecGrammar.lean`'s tests (`DecNarrowTests`) supply the fixtures: the
zero `zeroObj`, its deletion `zdel`, the arrays `fullArr` and `roomArr`
and the push growth `push`.
- **The zero's last drop**: the runtime's free of the zero
  (`PrimX.decRef`, from a block of its extent) is a complete `zeroDecProj`
  action. A free of a larger block, by an unsized `mi_free`
  (`PrimX.miFree`), meets the arm as it was before `AllocBacked` and
  `DecRef` were required (`OldZeroDecProj`, a local definition), and the
  arm rejects it.
- **Push growth**: the runtime's growth of a full exclusive array
  (`PrimX.copyArray` with `expand = true`) is a complete private form. A
  same-capacity copy (`expand = false`) of an exclusive array with room,
  and one of a full exclusive array, are each a whole primitive in the
  copy's domain and meet the copy disjunct as it was before it was
  narrowed (`OldCopy`, a local definition); the private form rejects
  both. The full array's case differs from the admitted growth only in
  the flag.
-/

namespace LeanObjectModel.DecNarrowFull

open LeanObjectModel LeanObjectModel.DecNarrowTests LeanObjectModelTests.GlobalInv

/-! ## One object at `0x40` -/

/-- The view holding `o` alone, at `0x40`, in a block of `m` bytes. -/
def Vof (o : Obj) (m : Nat) : AllocView := ⟨fun c => if c = 0x40 then some o else none, [], [(0x40, m)]⟩

theorem heapOf (o : Obj) (m : Nat) : (Vof o m).heap = LeanHeap.ofList [(0x40, o)] := by
  funext c
  by_cases h : c = 0x40
  · subst h; rfl
  · simp [Vof, LeanHeap.ofList, List.lookup, h, beq_false_of_ne h]

theorem heap_eq_some {o oc : Obj} {m c : Nat} (h : (Vof o m).heap c = some oc) : c = 0x40 ∧ oc = o := by
  simp only [Vof] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem heap_ne {o : Obj} {m c : Nat} (h : c ≠ 0x40) : (Vof o m).heap c = none := by
  simp [Vof, h]

/-- Bytes encoding the view exist, for an object list the heap's checks
pass on, in a block holding it at an object address. -/
theorem wfOf (o : Obj) (m : Nat) (hl : HeapListOK PA [(0x40, o)]) (hm : o.extent ≤ m)
    (ha : ObjAddrOK PA 0x40 m) : ∃ rd, (Vof o m).WF PA rd := by
  obtain ⟨rd, henc, hW⟩ := HeapListOK.encodes_within (A := PA) (l := [(0x40, o)]) (by simp) hl
  refine ⟨rd, by rw [heapOf]; exact henc, List.nodup_nil, fun b hb => by simp [Vof] at hb,
    by simp [Vof], fun b hb => ?_, hW⟩
  simp only [Vof, List.mem_singleton] at hb; subst hb
  refine ⟨⟨o, by simp [Vof], hm⟩, fun c oc hc hne => ?_, fun q hq => by simp [Vof] at hq, ha⟩
  exact absurd (heap_eq_some hc).1 hne

/-- Its global invariant, the one reference held, from the heap's check. -/
theorem invOf (o : Obj) (m : Nat) (hc : Check [(0x40, o)] [(0x40, 1)] [] []) :
    GlobalInv (Vof o m) (heldOf [(0x40, 1)]) [] [] :=
  ⟨by show GlobalCount (Vof o m).heap _ _ _; rw [heapOf]; exact globalCount_of_check hc,
    fun _ h => by cases h⟩

theorem heldOf_one_ne {q : Nat} (h : q ≠ 0x40) : heldOf [(0x40, 1)] q = 0 := by
  simp [heldOf, List.lookup, beq_false_of_ne h]

/-- The state before: the view, its bytes, the one reference held. -/
def gOf (o : Obj) (m : Nat) (rd : ByteReader) : GState :=
  ⟨Vof o m, rd, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

def sOf (o : Obj) (m : Nat) (rd : ByteReader) : RunState :=
  ⟨gOf o m rd, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- A state after: the view `V'`, bytes `rd'`, the references `held'`. -/
def sAfter (V' : AllocView) (rd' : ByteReader) (held' : Nat → Nat) : RunState :=
  ⟨⟨V', rd', held', [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-! ## The zero's last drop -/

/-- The cursor at the zero's last drop: the zero bound at `0x40`, no pair. -/
def cZ : DecCursor := ⟨[.zeroDecProj], none, none, some 0x40, none⟩

/-- The cursor after it: nothing bound. -/
def cZ' : DecCursor := ⟨[], none, none, none, none⟩

/-- After the runtime's drop: the zero deleted, its block gone. -/
def Vz' (m : Nat) : AllocView :=
  { Vof zeroObj m with heap := fun _ => none, blocks := (Vof zeroObj m).blocks.filter fun b => b.1 ∉ [0x40] }

/-- After an `mi_free` of the zero's block. -/
def Vm (m : Nat) : AllocView := (Vof zeroObj m).freeObj 0x40

theorem Vm_heap (m : Nat) : (Vm m).heap = LeanHeap.ofList [] := by
  funext c
  by_cases h : c = 0x40
  · subst h; simp [Vm, AllocView.freeObj, LeanHeap.erase, LeanHeap.ofList]
  · simp [Vm, AllocView.freeObj, LeanHeap.erase, LeanHeap.ofList, Vof, h]

theorem held_drop : heldOf [] = fun q => heldOf [(0x40, 1)] q + 0 - single 0x40 q := by
  funext q
  by_cases h : q = 0x40
  · subst h; decide
  · simp [single, h, heldOf]

/-- Bytes encoding the zero alone exist, in a block of its extent and in
`m` its extent or its extent plus 8. -/
theorem wfZ : ∃ rd, (Vof zeroObj zeroObj.extent).WF PA rd :=
  wfOf zeroObj _ (by decide) (Nat.le_refl _) (by decide)

theorem wfZ8 : ∃ rd, (Vof zeroObj (zeroObj.extent + 8)).WF PA rd :=
  wfOf zeroObj _ (by decide) (by omega) (by decide)

/-- The runtime's drop of the zero, a whole primitive in its domain
(`PrimX.decRef`), the post-state's invariant included. -/
theorem envDec {rd : ByteReader} (hV : (Vof zeroObj zeroObj.extent).WF PA rd) :
    EnvPrimX PA (single 0x40) (fun _ => 0) (gOf zeroObj zeroObj.extent rd)
      (sAfter (Vz' zeroObj.extent) rd (heldOf [])).g := by
  have pre : DropPreGlobal PA (heldOf [(0x40, 1)]) (heldOf [(0x40, 1)]) [] [] 0x40
      (Vof zeroObj zeroObj.extent) rd := by
    refine ⟨invOf _ _ (by decide), fun _ => Nat.le_refl _, by decide, DropLedgerOK.nil _ _,
      hV.dropCountWords rfl, hV.dropFrees fun c _ o ho => ?_⟩
    obtain ⟨rfl, rfl⟩ := heap_eq_some ho
    exact ⟨by simp [AllocBacked, Vof, zeroObj], fun h => absurd rfl h, fun _ _ => by simp [zeroObj]⟩
  have drop : DecRef 0x40 (Vof zeroObj zeroObj.extent) rd (.ok (Vz' zeroObj.extent, rd)) :=
    ⟨zeroObj, by simp [Vof], [0x40], fun _ => none, zdel, rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ h => by cases h⟩
  have skips : DropSkips (Vof zeroObj zeroObj.extent).heap (fun _ => none) 0x40 [] := by
    refine .inr ⟨[0x40], zdel, by simp, fun c => ?_⟩
    by_cases h : c = 0x40
    · subst h; simp [deletionSkipped, Vof]
    · simp [deletionSkipped, Vof, h]
  exact ⟨.decRef (own := heldOf [(0x40, 1)]) (L₂ := []) pre drop (by simp) skips, held_drop, rfl,
    ⟨globalCount_of_check (l := []) (hl := []) (L := []) (D := []) (by decide), fun _ h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- **The zero's last drop, as the runtime takes it, is a complete
`zeroDecProj` action**: the zero bound, no pair, `a` (`0x80`) and nothing
else bound kept, the whole drop a primitive of its domain from a block of
the zero's extent (`AllocBacked`), freeing it (`DecRef`). -/
theorem zeroProj_ok {rd : ByteReader} (hV : (Vof zeroObj zeroObj.extent).WF PA rd)
    (tid : Nat) (hf : Nat → Nat) (W : List Nat) :
    DecActOp PA tid 0x80 hf W .idle (single 0x40) (fun _ => 0) (sOf zeroObj zeroObj.extent rd)
      (sAfter (Vz' zeroObj.extent) rd (heldOf [])) .idle cZ cZ' .zeroDecProj := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by intro _ _ _ h; cases h), 0x40, zeroObj, rfl, by decide,
    ?_, fun _ => rfl, fun _ => rfl, envDec hV, by simp [sOf, gOf, Vof], rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [sOf, gOf, AllocBacked, Vof, zeroObj],
    ⟨zeroObj, by simp [sOf, gOf, Vof], [0x40], fun _ => none, zdel, rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ h => by cases h⟩⟩
  intro b hb hx
  simp only [cZ, DecCursor.liveAddrs, Option.toList, List.nil_append, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨by decide, rfl, by simp [sAfter, Vz', sOf, gOf, Vof], rfl, rfl,
      fun o h => by simp [sOf, gOf, Vof] at h, rfl⟩
  · exact absurd List.mem_cons_self hx

/-- and so a complete action of the cursor, at bytes that encode the
view. -/
example (tid : Nat) (hf : Nat → Nat) (W : List Nat) :
    ∃ rd, (Vof zeroObj zeroObj.extent).WF PA rd ∧
      DecAction PA tid 0x80 hf W .idle (single 0x40) (fun _ => 0) (sOf zeroObj zeroObj.extent rd)
        (sAfter (Vz' zeroObj.extent) rd (heldOf [])) .idle cZ cZ' := by
  obtain ⟨rd, hV⟩ := wfZ
  exact ⟨rd, hV, .zeroDecProj, rfl, zeroProj_ok hV tid hf W⟩

/-- **The arm without its block and drop clauses** (a local test
definition): `zeroDecProj` without `AllocBacked s.g.V z o ∧ DecRef z …`. -/
def OldZeroDecProj (A : AddrProfile) (a : Nat) (φ : PhaseR) (c p : Nat → Nat) (s s' : RunState)
    (φ' : PhaseR) (cur cur' : DecCursor) : Prop :=
  φ = .idle ∧ φ' = .idle ∧ cur.pair = none ∧ cur'.acc = cur.acc ∧ cur'.pair = cur.pair ∧
    cur'.zero = none ∧ cur'.fill = cur.fill ∧ DecRetiredKept cur s s' ∧
    ∃ z o, cur.zero = some z ∧ z ≠ a ∧ DecKeepsBut a cur [z] c p s s' ∧
      (∀ q, c q = single z q) ∧ (∀ q, p q = 0) ∧
      EnvPrimX A c p s.g s'.g ∧ s.g.V.heap z = some o ∧ o.1.rc = 1 ∧ o.2 = .sarray 0 [] ∧
      o.1.other = 1 ∧ o.1.tag = Layout.tagScalarArray ∧ s'.g.V.heap z = none ∧ s'.g.L = s.g.L

/-- The references an unsized `mi_free` of the zero produces: none. -/
def pM : Nat → Nat := fun q => zeroObj.2.refs.count q - ([] : List InFlight).count (.stale 0x40 q)

theorem pM_zero (q : Nat) : pM q = 0 := by simp [pM, zeroObj, ObjBody.refs, ObjBody.fields]

/-- An unsized `mi_free` of the zero's block, 8 bytes larger than its
extent (`PrimX.miFree`, `sz = none`): a whole primitive of its domain,
the post-state's invariant included. -/
theorem envMi {rd : ByteReader} (hV : (Vof zeroObj (zeroObj.extent + 8)).WF PA rd) :
    EnvPrimX PA (single 0x40) pM (gOf zeroObj (zeroObj.extent + 8) rd)
      (sAfter (Vm (zeroObj.extent + 8)) rd (heldOf [])).g := by
  have hb : (0x40, zeroObj.extent + 8) ∈ (Vof zeroObj (zeroObj.extent + 8)).blocks := by simp [Vof]
  refine ⟨.miFree (s := gOf zeroObj (zeroObj.extent + 8) rd) (p := 0x40) (own := heldOf [(0x40, 1)])
      (sz := none) (op := zeroObj)
      ⟨⟨invOf _ _ (by decide), fun _ => Nat.le_refl _, by decide, StaleOnly.nil _,
        ⟨_, hb, hV.2.2.2.2.1 _ hb, hV.soleBlock hb⟩, zeroObj, by simp [gOf, Vof], rfl⟩,
        fun _ h => (nomatch h), fun q hq => by simp [gOf, Vof] at hq⟩
      (by simp [gOf, Vof]) (.inr ⟨zeroObj, _, by simp [gOf, Vof], hb, rfl, fun _ _ => rfl⟩),
    ?_, rfl, ⟨?_, fun _ h => by cases h⟩, rfl, rfl, rfl, rfl, rfl⟩
  · funext q
    show heldOf [] q = heldOf [(0x40, 1)] q + pM q - single 0x40 q
    rw [pM_zero]
    exact congrFun held_drop q
  · show GlobalCount (Vm (zeroObj.extent + 8)).heap _ _ _
    rw [Vm_heap]
    exact globalCount_of_check (l := []) (hl := []) (L := []) (D := []) (by decide)

/-- **A free of a larger block is admitted by the arm without its block
and drop clauses and rejected by the arm**: the unsized `mi_free` meets
every premise of `OldZeroDecProj`, but the zero is not backed at its extent. -/
theorem zeroProj_oversized {rd : ByteReader} (hV : (Vof zeroObj (zeroObj.extent + 8)).WF PA rd) :
    OldZeroDecProj PA 0x80 .idle (single 0x40) pM (sOf zeroObj (zeroObj.extent + 8) rd)
        (sAfter (Vm (zeroObj.extent + 8)) rd (heldOf [])) .idle cZ cZ' ∧
      ∀ tid hf W, ¬ DecActOp PA tid 0x80 hf W .idle (single 0x40) pM
        (sOf zeroObj (zeroObj.extent + 8) rd) (sAfter (Vm (zeroObj.extent + 8)) rd (heldOf []))
        .idle cZ cZ' .zeroDecProj := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by intro _ _ _ h; cases h), 0x40, zeroObj, rfl, by decide,
    ?_, fun _ => rfl, pM_zero, envMi hV, by simp [sOf, gOf, Vof], rfl, rfl, rfl, rfl,
    by simp [sAfter, Vm, AllocView.freeObj, LeanHeap.erase], rfl⟩, ?_⟩
  · intro b hb hx
    simp only [cZ, DecCursor.liveAddrs, Option.toList, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨by decide, pM_zero _,
        by simp [sAfter, Vm, AllocView.freeObj, LeanHeap.erase, sOf, gOf, Vof], rfl, rfl,
        fun o h => by simp [sOf, gOf, Vof] at h, rfl⟩
    · exact absurd List.mem_cons_self hx
  · intro tid hf W h
    obtain ⟨-, -, -, -, -, -, -, -, z, o, hz, -, -, -, -, -, ho, -, -, -, -, -, -, hAB, -⟩ := h
    simp only [cZ, Option.some.injEq] at hz; subst hz
    simp only [sOf, gOf, Vof, ite_true, Option.some.injEq] at ho; subst ho
    simp [sOf, gOf, AllocBacked, Vof, zeroObj] at hAB

/-- Both cases at bytes that encode their views. -/
example : (∃ rd, (Vof zeroObj zeroObj.extent).WF PA rd) ∧
    ∃ rd, (Vof zeroObj (zeroObj.extent + 8)).WF PA rd := ⟨wfZ, wfZ8⟩

/-! ## Push growth and same-capacity copies -/

/-- The references after a copy of `0x40` into `0x1000`. -/
def heldC : Nat → Nat := fun q => heldOf [(0x40, 1)] q + single 0x1000 q - single 0x40 q

/-- **An exclusive copy of the array at `0x40` into `0x1000` is a whole
primitive of its domain** (`PrimX.copyArray`), with either flag, the
post-state's invariant included (`CopyArrayPreGlobal.copy`). -/
theorem envCopy {o : Obj} {h : ObjHdr} {cap : Nat} {es : List Nat} {ex : Bool}
    {rd rd' : ByteReader} {V' : AllocView}
    (hob : o = (h, .array cap es)) (hrc : h.rc = 1) (hV : (Vof o o.extent).WF PA rd)
    (hchk : Check [(0x40, o)] [(0x40, 1)] [] [])
    (hbd : Layout.arrayDataOff + 8 * expandCap cap ex < 2 ^ 64)
    (hrun : CopyExpandArray PE 0x40 ex (Vof o o.extent) rd (.ok (0x1000, V', rd'))) :
    EnvPrimX PA (single 0x40) (single 0x1000) (gOf o o.extent rd) (sAfter V' rd' heldC).g := by
  subst hob
  have hA : (Vof (h, .array cap es) (Obj.extent (h, .array cap es))).heap 0x40 =
      some (h, .array cap es) := by simp [Vof]
  have hbk : (0x40, Obj.extent (h, .array cap es)) ∈
      (Vof (h, .array cap es) (Obj.extent (h, .array cap es))).blocks := by simp [Vof]
  have hpre : CopyArrayPreGlobal PA (heldOf [(0x40, 1)]) (heldOf [(0x40, 1)]) [] [] 0x40 ex
      (Vof (h, .array cap es) (Obj.extent (h, .array cap es))) rd :=
    ⟨invOf _ _ hchk, fun _ => Nat.le_refl _, by decide, h, cap, es, hA,
      (hV.1.objAt hA).arraySourceAt, hbd, fun x hx => (nomatch hx),
      fun _ => ⟨StaleOnly.nil _, hbk, hV.2.2.2.2.1 _ hbk, hV.soleBlock hbk⟩, fun h' => absurd hrc h'⟩
  have hext : ∀ c oc, (Vof (h, .array cap es) (Obj.extent (h, .array cap es))).heap c = some oc →
      8 ≤ oc.extent := fun _ _ hc => Obj.extent_ge (hV.1.objAt hc).2.1
  have hrr : ∀ c oc, (Vof (h, .array cap es) (Obj.extent (h, .array cap es))).heap c = some oc →
      RcRange oc.1.rc := fun _ _ hc => Obj.rcRange (hV.1.objAt hc).2.1
  obtain ⟨hdr, cap', es', ha, -, -, L', -, hL', hG, -, -, -⟩ := hpre.copy hext hrr hrun
  rw [hA] at ha; cases ha
  rw [hL' hrc] at hG
  refine ⟨.copyArray (own := heldOf [(0x40, 1)]) (L₂ := []) hpre (fun o' ho' => ?_) hext hrr hrun
    (by simp) (fun _ _ _ => rfl) ⟨_, hA, fun _ => rfl, fun h' => absurd hrc h'⟩,
    rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩
  rw [show (gOf (h, .array cap es) (Obj.extent (h, .array cap es)) rd).V.heap 0x40 =
    some (h, .array cap es) from hA] at ho'
  cases ho'; exact .inl hrc

/-- **The copy disjunct before its narrowing to growth** (a local test
definition): any copy, of either flag, of an array at count 1. -/
def OldCopy (A : AddrProfile) (s s' : RunState) : Prop :=
  ∃ (E : RuntimeEnv A) (x r : Nat) (ex : Bool) (o : Obj), s.g.V.heap x = some o ∧ o.1.rc = 1 ∧
    CopyExpandArray E x ex s.g.V s.g.rd (.ok (r, s'.g.V, s'.g.rd))

/-- **The runtime's push growth is a complete private form**: the
primitive in its domain (`envCopy`) and the narrowed copy disjunct. -/
theorem push_priv {rd : ByteReader} (hV : V₀.WF PA rd) (Q₀ : Nat → Prop) :
    DecPrivForm PA Q₀ (single 0x40) (single 0x1000) (sOf fullArr fullArr.extent rd)
      (sAfter V₁ (writeBytes rd 0x1000 grown.encode) heldC) :=
  .inr (.inr ⟨envCopy rfl rfl hV (by decide) (by decide) (push rd),
    .inr (.inr (.inr (.inl ⟨PE, 0x40, 0x1000, 2, fullArr.1, [box 1, box 2],
      by simp [sOf, gOf, Vof, fullArr], rfl, rfl, push rd⟩)))⟩)

theorem wf₀ : ∃ rd, V₀.WF PA rd := wfOf fullArr _ (by decide) (Nat.le_refl _) (by decide)

example (Q₀ : Nat → Prop) : ∃ rd, V₀.WF PA rd ∧
    DecPrivForm PA Q₀ (single 0x40) (single 0x1000) (sOf fullArr fullArr.extent rd)
      (sAfter V₁ (writeBytes rd 0x1000 grown.encode) heldC) := by
  obtain ⟨rd, hV⟩ := wf₀
  exact ⟨rd, hV, push_priv hV Q₀⟩

/-- **A copy rejected by the private form**, from its effect: a fresh
object at `0x1000` and the array at `0x40` gone is no allocator step
(one address at a time), no in-place update (it keeps `0x40`), no count
primitive (no new object), no string copy (`0x40` holds no string); the
copy disjunct is to be excluded case by case. -/
theorem reject {o co : Obj} {m : Nat} {rd : ByteReader} {s' : RunState} {Q₀ : Nat → Prop}
    {c p : Nat → Nat}
    (H1 : s'.g.V.heap 0x1000 = some co) (H3 : s'.g.V.heap 0x40 = none)
    (hns : ∀ h cap len data, o ≠ (h, .string cap len data))
    (hcopy : ¬ ∃ (E : RuntimeEnv PA) (x r cap : Nat) (h : ObjHdr) (es : List Nat),
      (sOf o m rd).g.V.heap x = some (h, .array cap es) ∧ h.rc = 1 ∧ es.length = cap ∧
      CopyExpandArray E x true (sOf o m rd).g.V (sOf o m rd).g.rd (.ok (r, s'.g.V, s'.g.rd))) :
    ¬ DecPrivForm PA Q₀ c p (sOf o m rd) s' := by
  have H0 : (sOf o m rd).g.V.heap 0x1000 = none := heap_ne (by decide)
  have H2 : (sOf o m rd).g.V.heap 0x40 = some o := by simp [sOf, gOf, Vof]
  have setRc_none : ∀ (x : Nat) (rc : Int),
      (sOf o m rd).g.V.heap.setRc x rc 0x1000 = none := fun x rc => by
    unfold LeanHeap.setRc
    split
    · next e => rw [← e, H0]; rfl
    · exact H0
  rintro (⟨hA, -, -, -⟩ | ⟨y, oy, oy', hU, -⟩ | ⟨-, ⟨x, -, -, hinc⟩ | ⟨x, -, -, hdl⟩ | ⟨x, -, -, hdr⟩ |
      hcp | ⟨E, x, cap, r, hcs⟩⟩)
  · have := (hA.adopt_new H0 H1).2.2.2.1 0x40 (by decide)
    rw [H3, H2] at this; cases this
  · have hv := congrFun (congrArg AllocView.heap hU.view) 0x40
    rw [H3] at hv
    simp only [LeanHeap.set] at hv
    split at hv
    · cases hv
    · rw [H2] at hv; cases hv
  · obtain ⟨ox, -, hV', -⟩ := hinc
    have := congrFun (congrArg AllocView.heap hV') 0x1000
    rw [H1] at this
    simp only at this
    rw [setRc_none] at this; cases this
  · obtain ⟨ox, rc', -, -, ox', -, hV', -⟩ := hdl
    have := congrFun (congrArg AllocView.heap hV') 0x1000
    rw [H1] at this
    simp only at this
    rw [setRc_none] at this; cases this
  · obtain ⟨ox, -, hm⟩ := hdr
    split at hm
    · split at hm
      · obtain ⟨hV', -⟩ := hm
        rw [hV', H0] at H1; cases H1
      · obtain ⟨ox', -, hV', -⟩ := hm
        have := congrFun (congrArg AllocView.heap hV') 0x1000
        rw [H1] at this
        simp only at this
        rw [setRc_none] at this; cases this
    · obtain ⟨F, H', hdel, hV', -⟩ := hm
      have := congrFun (congrArg AllocView.heap hV') 0x1000
      rw [H1] at this
      simp only at this
      rw [hdel.absent _ H0] at this; cases this
  · exact hcopy hcp
  · obtain ⟨h, cap0, len, data, hx, -⟩ := hcs
    obtain ⟨-, e⟩ := heap_eq_some hx
    exact hns _ _ _ _ e.symm

/-! ### (i) A same-capacity copy of an exclusive array with room -/

/-- The array with room alone at `0x40`. -/
abbrev Vr : AllocView := Vof roomArr roomArr.extent

/-- Its copy at its own capacity. -/
def cR : Obj := copyArrayObj roomArr.1 (expandCap 4 false) [box 1, box 2]

/-- After the copy: the copy at `0x1000`, the original's block freed. -/
def V₁R : AllocView := (Vr.addObj 0x1000 cR).freeObj 0x40

/-- The copy itself (`lean_copy_expand_array(a, false)`): fresh block,
encoded copy, the exclusive original freed. -/
theorem runR (rd : ByteReader) :
    CopyExpandArray PE 0x40 false Vr rd (.ok (0x1000, V₁R, writeBytes rd 0x1000 cR.encode)) := by
  have hlen : cR.encode.length ≤ cR.extent := by decide
  have hw : WritesOnly rd (writeBytes rd 0x1000 cR.encode) 0x1000 cR.extent := fun x hx =>
    writeBytes_writesOnly rd 0x1000 cR.encode x (by omega)
  refine ⟨roomArr.1, 4, [box 1, box 2], by simp [Vof, roomArr], ?_⟩
  simp only
  refine ⟨⟨by decide, (by decide : PA.RangeOK 0x1000 cR.extent), by decide, ?_, ?_, ?_⟩,
    writeBytes rd 0x1000 cR.encode, hw,
    ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt rd 0x1000 cR.encode), ?_⟩
  · intro a o h
    simp only [Vof] at h
    split at h
    · cases h; subst_vars; decide
    · cases h
  · intro b hb; simp [Vof] at hb
  · intro b hb
    simp only [Vof, List.mem_singleton] at hb; subst hb; decide
  · exact ⟨rfl, fun _ _ => rfl⟩

theorem wfR : ∃ rd, Vr.WF PA rd := wfOf roomArr _ (by decide) (Nat.le_refl _) (by decide)

/-- **The same-capacity copy of an array with room is admitted by the
private form before its narrowing to growth** (a whole primitive of its
domain, and the old copy disjunct) **and rejected by the private form**
(the array is not full). -/
theorem room_copy {rd : ByteReader} (hV : Vr.WF PA rd) :
    (EnvPrimX PA (single 0x40) (single 0x1000) (sOf roomArr roomArr.extent rd).g
        (sAfter V₁R (writeBytes rd 0x1000 cR.encode) heldC).g ∧
      OldCopy PA (sOf roomArr roomArr.extent rd) (sAfter V₁R (writeBytes rd 0x1000 cR.encode) heldC)) ∧
    ∀ Q₀ c p, ¬ DecPrivForm PA Q₀ c p (sOf roomArr roomArr.extent rd)
      (sAfter V₁R (writeBytes rd 0x1000 cR.encode) heldC) := by
  refine ⟨⟨envCopy rfl rfl hV (by decide) (by decide) (runR rd),
    PE, 0x40, 0x1000, false, roomArr, by simp [sOf, gOf, Vof], rfl, runR rd⟩, fun Q₀ c p => ?_⟩
  refine reject (co := cR)
    (by simp [sAfter, V₁R, AllocView.freeObj, AllocView.addObj, LeanHeap.erase, LeanHeap.set])
    (by simp [sAfter, V₁R, AllocView.freeObj, AllocView.addObj, LeanHeap.erase])
    (fun _ _ _ _ e => by simp [roomArr] at e) ?_
  rintro ⟨E, x, r, cap, h, es, hx, -, hlen, -⟩
  obtain ⟨-, e⟩ := heap_eq_some hx
  simp only [roomArr, Prod.mk.injEq, ObjBody.array.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  simp at hlen

/-! ### (ii) A same-capacity copy of a full exclusive array -/

/-- The full array's copy at its own capacity. -/
def cF : Obj := copyArrayObj fullArr.1 (expandCap 2 false) [box 1, box 2]

/-- After the copy: the copy at `0x1000`, the original's block freed. -/
def V₁F : AllocView := (V₀.addObj 0x1000 cF).freeObj 0x40

/-- The copy itself, of the full array, with the flag `false`. -/
theorem runF (rd : ByteReader) :
    CopyExpandArray PE 0x40 false V₀ rd (.ok (0x1000, V₁F, writeBytes rd 0x1000 cF.encode)) := by
  have hlen : cF.encode.length ≤ cF.extent := by decide
  have hw : WritesOnly rd (writeBytes rd 0x1000 cF.encode) 0x1000 cF.extent := fun x hx =>
    writeBytes_writesOnly rd 0x1000 cF.encode x (by omega)
  refine ⟨fullArr.1, 2, [box 1, box 2], by simp [V₀, fullArr], ?_⟩
  simp only
  refine ⟨⟨by decide, (by decide : PA.RangeOK 0x1000 cF.extent), by decide, ?_, ?_, ?_⟩,
    writeBytes rd 0x1000 cF.encode, hw,
    ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt rd 0x1000 cF.encode), ?_⟩
  · intro a o h
    simp only [V₀] at h
    split at h
    · cases h; subst_vars; decide
    · cases h
  · intro b hb; simp [V₀] at hb
  · intro b hb
    simp only [V₀, List.mem_singleton] at hb; subst hb; decide
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- **The same-capacity copy of a full exclusive array is admitted by the
private form before its narrowing to growth and rejected by the private
form**: the source is the one the admitted growth copies (`push_priv`),
full and exclusive, so only the flag differs; a copy with the flag
`true` would put a copy of capacity 6 at `0x1000`, this one has
capacity 2. -/
theorem full_copy {rd : ByteReader} (hV : V₀.WF PA rd) :
    (EnvPrimX PA (single 0x40) (single 0x1000) (sOf fullArr fullArr.extent rd).g
        (sAfter V₁F (writeBytes rd 0x1000 cF.encode) heldC).g ∧
      OldCopy PA (sOf fullArr fullArr.extent rd) (sAfter V₁F (writeBytes rd 0x1000 cF.encode) heldC)) ∧
    ∀ Q₀ c p, ¬ DecPrivForm PA Q₀ c p (sOf fullArr fullArr.extent rd)
      (sAfter V₁F (writeBytes rd 0x1000 cF.encode) heldC) := by
  refine ⟨⟨envCopy rfl rfl hV (by decide) (by decide) (runF rd),
    PE, 0x40, 0x1000, false, fullArr, by simp [sOf, gOf, Vof], rfl, runF rd⟩, fun Q₀ c p => ?_⟩
  refine reject (co := cF)
    (by simp [sAfter, V₁F, AllocView.freeObj, AllocView.addObj, LeanHeap.erase, LeanHeap.set])
    (by simp [sAfter, V₁F, AllocView.freeObj, AllocView.addObj, LeanHeap.erase])
    (fun _ _ _ _ e => by simp [fullArr] at e) ?_
  rintro ⟨E, x, r, cap, h, es, hx, -, -, hc⟩
  obtain ⟨rfl, -⟩ := heap_eq_some hx
  obtain ⟨h₂, cap₂, es₂, hx₂, hrest⟩ := hc
  obtain ⟨-, e⟩ := heap_eq_some hx₂
  simp only [fullArr, Prod.mk.injEq, ObjBody.array.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨-, rd₁, -, -, hif⟩ := hrest
  split at hif
  case isFalse hne => exact absurd rfl hne
  have hh := congrFun (congrArg AllocView.heap hif.1) 0x1000
  simp only [sAfter, V₁F, AllocView.freeObj, AllocView.addObj, LeanHeap.erase, LeanHeap.set] at hh
  by_cases er : (0x1000 : Nat) = r
  · subst er
    simp [cF, copyArrayObj, expandCap] at hh
  · simp [er, sOf, gOf, Vof] at hh

example (Q₀ : Nat → Prop) : ∃ rd, V₀.WF PA rd ∧
    DecPrivForm PA Q₀ (single 0x40) (single 0x1000) (sOf fullArr fullArr.extent rd)
      (sAfter V₁ (writeBytes rd 0x1000 grown.encode) heldC) ∧
    ¬ DecPrivForm PA Q₀ (single 0x40) (single 0x1000) (sOf fullArr fullArr.extent rd)
      (sAfter V₁F (writeBytes rd 0x1000 cF.encode) heldC) := by
  obtain ⟨rd, hV⟩ := wf₀
  exact ⟨rd, hV, push_priv hV Q₀, (full_copy hV).2 Q₀ _ _⟩

end LeanObjectModel.DecNarrowFull
