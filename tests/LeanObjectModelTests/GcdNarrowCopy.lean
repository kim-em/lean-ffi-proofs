/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.DecGrammar

/-!
# The gcd call's narrowed private forms on whole concrete steps

`LeanObjectModel/GcdGrammar.lean`'s private edge (`GcdPriv`, its forms
`GcdPrivForm`), stated at the trace's own predicate, `GcdStep`'s private
disjunct, on concrete state pairs whose step is the runtime's primitive:
- **1, the persistent empty scalar array's copy**: `ByteArray.extract`'s
  copy into the persistent empty destination (`ByteArray.empty`,
  `.sarray 0 []` at count 0): the load's unit increment at count 0 (a
  no-op, `DecPrivForm`'s `IncRefN x 1` clause) supplies the reference,
  then `lean_copy_sarray_nonlinear` copies into a fresh block and drops
  the persistent source, writing nothing (`GcdPrivForm`'s copy
  disjunct). Both admitted, the cursor kept.
- **1n, the copy of a non-persistent scalar array**: the same copy of an
  empty scalar array at count 1, which the drop ending the copy frees.
  `OldCopyS`, any scalar-array copy consuming its source's reference and
  producing the copy's, regardless of the source's count, admits it;
  `GcdPrivForm` rejects it (`DecPrivForm` has no scalar-array copy, and
  the copy disjunct asks count 0).
- **5n, a private drop funded from a guarded physical field**: at a
  live state pair `[f₀, f₁]`, `f₀` persistent (count 0), the deletion of
  an unbound `x` whose field 0 names `f₀` (`lean_dec_ref` freeing `x`, a
  whole `DecRef`, `DecPrivForm`'s). Its decrement of `f₀` is silent: at
  count 0 it writes no count and logs nothing, so every binding is kept
  (`GcdKeepsBut` holds) and only the field `(x, 0)` naming `f₀` is gone.
  `OldPriv`, `GcdPriv` without its field guard, admits it; the guard at
  `f₀`, `(x, 0)`, rejects it. The array push and pop forms would not
  isolate the guard: `GcdKeepsBut` rejects them first (a push consumes
  the pushed reference, `single f₀`).
-/

namespace LeanObjectModel.GcdNarrowCopy

open LeanObjectModel
open LeanObjectModel.DecNarrowTests (PA PE)
open LeanObjectModelTests.GlobalInv (heldOf Check globalCount_of_check)

/-! ## Views of object lists -/

/-- Each object of `l` in a block of its extent. -/
def blk (l : List (Nat × Obj)) : List (Nat × Nat) := l.map fun p => (p.1, p.2.extent)

/-- The view of the object list `l`, nothing pending. -/
def vOf (l : List (Nat × Obj)) : AllocView := ⟨.ofList l, [], blk l⟩

/-- **The view of a checked object list is consistent with its bytes**
(`readerOf`). -/
theorem wfList (l : List (Nat × Obj)) (hnd : (l.map (·.1)).Nodup) (hl : HeapListOK PA l) :
    (vOf l).WF PA (readerOf l) := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨(encodes_ofList_iff hnd _).mpr ⟨fun p hp => ?_, h2, h3⟩, List.nodup_nil,
    fun b hb => (nomatch hb), ?_, fun b hb => ?_, HeapListOK.readerOf_within ⟨h1, h2, h3⟩⟩
  · obtain ⟨hok, hwf, hen⟩ := h1 p hp
    exact .of_encode hok hwf hen (readerOf_bytesAt hnd (fun q hq => (h1 q hq).2.1) h3 hp)
  · simpa [vOf, blk, List.map_map, Function.comp_def] using hnd
  · simp only [vOf, blk, List.mem_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    exact ⟨⟨p.2, (lookup_eq_some_iff hnd).2 hp, Nat.le_refl _⟩,
      fun c oc hc hne => h3 p hp (c, oc) ((lookup_eq_some_iff hnd).1 hc) (Ne.symm hne),
      fun q hq => (nomatch hq), (h1 p hp).1⟩

/-- What a view of an object list holds. -/
theorem ofList_mem {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup) {c : Nat} {o : Obj}
    (h : LeanHeap.ofList l c = some o) : (c, o) ∈ l :=
  (lookup_eq_some_iff hnd).1 h

/-- Not a sealed object. -/
def notSealed : ObjBody → Bool
  | .sealed .. => false
  | _ => true

/-- **What a drop can free from a list's view is allocator-backed**, at a
packable address, not a task: every object of the list, in its block. -/
theorem frees_of {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (hp : ∀ p ∈ l, p.1 < 2 ^ 48 ∧ notSealed p.2.2 = true) {H : LeanHeap} {a : Nat} :
    ∀ c, DropExhausts H a c → ∀ o, (vOf l).heap c = some o →
      AllocBacked (vOf l) c o ∧ (c ≠ a → Packable c) ∧ ∀ size fs, o.2 ≠ .sealed .task size fs := by
  intro c _ o ho
  have hm := ofList_mem hnd ho
  have hb : (c, o.extent) ∈ (vOf l).blocks := List.mem_map.2 ⟨(c, o), hm, rfl⟩
  obtain ⟨hpk, hs⟩ := hp _ hm
  refine ⟨?_, fun _ => hpk, fun size fs he => by simp [he, notSealed] at hs⟩
  unfold AllocBacked
  split <;> first | exact ⟨_, hb⟩ | exact hb

/-- An object added to a list's view is the list's head. -/
theorem addObj_heap (l : List (Nat × Obj)) (p : Nat) (o : Obj) :
    ((vOf l).addObj p o).heap = .ofList ((p, o) :: l) := by
  funext c
  by_cases h : c = p
  · subst h; simp [AllocView.addObj, LeanHeap.set, LeanHeap.ofList, List.lookup]
  · simp [AllocView.addObj, LeanHeap.set, LeanHeap.ofList, List.lookup, vOf, h, beq_false_of_ne h]

/-- A sublist's view keeps the objects it holds (a deletion's
survivors, at their counts). -/
theorem kept_of_sub {l l' : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (hnd' : (l'.map (·.1)).Nodup) (hs : ∀ p ∈ l', p ∈ l) {c : Nat} {o o' : Obj}
    (h : LeanHeap.ofList l c = some o) (h' : LeanHeap.ofList l' c = some o') : o' = o :=
  Option.some.inj (((lookup_eq_some_iff hnd).2 (hs _ (ofList_mem hnd' h'))).symm.trans h)

/-- and holds no object the list's view does not. -/
theorem absent_of_sub {l l' : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (hnd' : (l'.map (·.1)).Nodup) (hs : ∀ p ∈ l', p ∈ l) {c : Nat}
    (h : LeanHeap.ofList l c = none) : LeanHeap.ofList l' c = none := by
  cases h' : LeanHeap.ofList l' c with
  | none => rfl
  | some o' => exact nomatch h.symm.trans ((lookup_eq_some_iff hnd).2 (hs _ (ofList_mem hnd' h')))

/-! ## Objects -/

/-- The persistent empty scalar array (`ByteArray.empty`). -/
def eObj : Obj := (⟨0, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 0 [])

/-- An empty scalar array at count 1. -/
def eObj₁ : Obj := (⟨1, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 0 [])

/-- The heap operand `a`, a big number (a scalar array), at count 1. -/
def nObj : Obj := (⟨1, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray 8 [1, 0, 0, 0, 0, 0, 0, 0])

/-- The copy's capacity. -/
abbrev capC : Nat := 8

/-- The copy of an empty scalar array (of one-byte elements) at
capacity 8: `copySarrayObj`'s, whatever the source's count. -/
def cC : Obj := (⟨1, objectCsSz, 1, Layout.tagScalarArray⟩, .sarray capC [])

/-- The operands: `a` the heap number at `0x80`, `b` the small `3`
(the scalar `box 3`); `a` tracked. -/
def gC : GcdArgs := ⟨0x80, box 3, 2 ^ 64, 3, .a⟩

theorem gC_heapOps : gC.heapOps = [0x80] := by decide

/-- The cursor: `a` resolved, nothing else bound, the word done. -/
def cur₁ : GcdCursor := { GcdCursor.start [] with ra := some 0x80 }

theorem roles₁ : GcdRoles gC cur₁ := by unfold GcdRoles; decide

theorem addrs₁ : gC.heapOps ++ cur₁.liveAddrs = [0x80, 0x80] := by decide

/-- A run state of the view `V`, bytes `rd` and holdings `held`, the
call's the same. -/
def stOf (V : AllocView) (rd : ByteReader) (held : Nat → Nat) : RunState :=
  ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, held, fun _ => False, fun _ => False, none⟩

/-! ## 1. The persistent empty scalar array's copy -/

/-- The source `x` at `0x40` and the operand at `0x80`. -/
def l₀ : List (Nat × Obj) := [(0x40, eObj), (0x80, nObj)]

def V₀ : AllocView := vOf l₀

def rd₀ : ByteReader := readerOf l₀

theorem nd₀ : (l₀.map (·.1)).Nodup := by decide

theorem wf₀ : V₀.WF PA rd₀ := wfList l₀ nd₀ (by decide)

/-- Before the load: the operand alone held. -/
def heldL : Nat → Nat := heldOf [(0x80, 1)]

/-- After it: one reference to `x` too. -/
def held₀ : Nat → Nat := heldOf [(0x40, 1), (0x80, 1)]

/-- After the copy: `x`'s reference consumed, the copy's produced. -/
def held₁ : Nat → Nat := fun q => held₀ q + single 0x1000 q - single 0x40 q

/-- The copy written into the fresh block `0x1000`. -/
def V₁ : AllocView := V₀.addObj 0x1000 (cC)

def rd₁ : ByteReader := writeBytes rd₀ 0x1000 (cC).encode

theorem heap₁ : V₁.heap = LeanHeap.ofList ((0x1000, cC) :: l₀) := addObj_heap _ _ _

theorem held₀_eq : held₀ = fun q => heldL q + single 0x40 q - 0 := by
  funext q
  by_cases h : q = 0x40
  · subst h; decide
  · by_cases h' : q = 0x80
    · subst h'; decide
    · simp [held₀, heldL, heldOf, List.lookup, single, h, beq_false_of_ne h, beq_false_of_ne h']

theorem held₁_eq : held₁ = heldOf [(0x80, 1), (0x1000, 1)] := by
  funext q
  by_cases h : q = 0x40
  · subst h; decide
  · by_cases h' : q = 0x80
    · subst h'; decide
    · by_cases h'' : q = 0x1000
      · subst h''; decide
      · simp [held₁, held₀, heldOf, List.lookup, single, h, h'', beq_false_of_ne h,
          beq_false_of_ne h', beq_false_of_ne h'']

theorem incRefN_zero : incRefN 0 1 = 0 := by decide

/-- **The load's increment at count 0 writes and changes nothing**
(`lean_inc_ref` of a persistent object). -/
theorem load_inc : IncRefN 0x40 1 V₀ rd₀ (.ok (V₀, rd₀)) := by
  obtain ⟨o, ho, -, -, hb, -⟩ := wf₀.countWordAt (c := 0x40) (o := eObj) rfl
  cases ho
  refine ⟨eObj, rfl, ?_, fun _ _ => rfl, ?_⟩
  · show V₀ = { V₀ with heap := V₀.heap.setRc 0x40 (incRefN 0 1) }
    rw [incRefN_zero]
    cases hV : V₀ with
    | mk H P B =>
      have hH : H = V₀.heap := by rw [hV]
      congr 1
      funext c
      by_cases h : c = 0x40
      · subst h; rw [hH]; rfl
      · simp [LeanHeap.setRc, h]
  · show BytesAt rd₀ 0x40 (rcBytes (incRefN 0 1))
    rw [incRefN_zero]; exact hb

/-- **The load is a whole primitive of its domain** (`PrimX.incRefN`, a
persistent object's no-op), the invariant after it included. -/
theorem load_env : EnvPrimX PA (fun _ => 0) (single 0x40) (stOf V₀ rd₀ heldL).g (stOf V₀ rd₀ held₀).g :=
  ⟨.incRefN (o := eObj) List.not_mem_nil rfl (by unfold RcRange; decide) (wf₀.countWordAt rfl)
      (fun o ho hne => by cases ho; exact absurd incRefN_zero hne) (by decide) (.inr (by decide))
      load_inc,
    held₀_eq, rfl,
    ⟨globalCount_of_check (l := l₀) (hl := [(0x40, 1), (0x80, 1)]) (by decide), fun _ h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- **The load is accepted at the call site**: `GcdStep`'s private
disjunct, through `DecPrivForm`'s `IncRefN x 1` clause, the operand and
the cursor kept. -/
theorem load_ok (Q₀ : Nat → Prop) (hf : Nat → Nat) :
    GcdStep PA Q₀ 0 hf gC [] .idle (fun _ => 0) (single 0x40) (stOf V₀ rd₀ heldL) (stOf V₀ rd₀ held₀)
      .idle cur₁ cur₁ :=
  ⟨roles₁, .inr ⟨rfl, rfl, rfl, fun _ _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
    .inl (.inr (.inr ⟨load_env, .inl ⟨0x40, fun _ => rfl, fun _ => rfl, load_inc⟩⟩)),
    by simp [WriterEdge, stOf, liveWriters, GState.callW, GState.writers], rfl,
    fun b hb _ => by
      rw [addrs₁] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
      subst hb
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, rfl⟩,
    fun _ hb => by simp [cur₁, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start] at hb,
    fun _ _ _ _ => Iff.rfl⟩⟩

/-- The copy's block is fresh. -/
theorem fresh (l : List (Nat × Obj)) (hnd : (l.map (·.1)).Nodup)
    (hl : ∀ p ∈ l, p.1 + p.2.extent ≤ 0x1000) :
    (vOf l).FreshBlock PE cC.extent 0x1000 := by
  refine ⟨by decide, (by decide : PA.RangeOK 0x1000 cC.extent), by decide,
    fun a o ha => .inr (hl (a, o) (ofList_mem hnd ha)), fun b hb => (nomatch hb), fun b hb => ?_⟩
  simp only [vOf, blk, List.mem_map] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  exact .inr (hl p hp)

/-- The copy written, in its block. -/
theorem copy_written (rd : ByteReader) :
    WritesOnly rd (writeBytes rd 0x1000 cC.encode) 0x1000 cC.extent ∧
      ObjAt PA (writeBytes rd 0x1000 cC.encode) 0x1000 cC := by
  have hlen : cC.encode.length ≤ cC.extent := by decide
  exact ⟨fun x hx => writeBytes_writesOnly rd 0x1000 cC.encode x (by omega),
    ObjAt.of_encode (by decide) (by decide) (by decide) (writeBytes_bytesAt rd 0x1000 cC.encode)⟩

theorem below₀ : ∀ p ∈ l₀, p.1 + p.2.extent ≤ 0x1000 := by decide

/-- **The runtime's copy of the persistent empty array**: the copy into
a fresh block, then the drop of the persistent source, a no-op. -/
theorem copy_run : CopySarray PE 0x40 capC V₀ rd₀ (.ok (0x1000, V₁, rd₁)) := by
  obtain ⟨hw, ho⟩ := copy_written rd₀
  exact ⟨eObj.1, 0, [], rfl, fresh l₀ nd₀ below₀, rd₁, hw, ho, eObj, rfl, rfl, rfl⟩

/-- **The copy is a whole primitive of its domain** (`PrimX.copySarray`),
the invariant after it included. -/
theorem copy_env : EnvPrimX PA (single 0x40) (single 0x1000) (stOf V₀ rd₀ held₀).g (stOf V₁ rd₁ held₁).g := by
  have hA : V₀.heap 0x40 = some eObj := rfl
  have hpre : CopySarrayPreGlobal PA held₀ held₀ [] [] 0x40 capC V₀ rd₀ :=
    ⟨⟨eObj.1, 0, [], hA, wf₀.1.objAt hA, by decide, by decide⟩,
      ⟨⟨globalCount_of_check (l := l₀) (hl := [(0x40, 1), (0x80, 1)]) (by decide),
        fun _ h => by cases h⟩,
      fun _ => Nat.le_refl _, by decide, DropLedgerOK.nil _ _, wf₀.dropCountWords rfl,
      wf₀.dropFrees (frees_of nd₀ (by decide))⟩⟩
  have hext : ∀ c o, V₀.heap c = some o → 8 ≤ o.extent := fun c o ho =>
    (by decide : ∀ p ∈ l₀, 8 ≤ p.2.extent) _ (ofList_mem nd₀ ho)
  refine ⟨.copySarray (own := held₀) (L₂ := []) hpre hext copy_run (fun _ h => nomatch h)
    ⟨cC, rfl, .inl ⟨eObj, eObj, rfl, rfl, rfl⟩⟩, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, fun _ h => by cases h⟩
  show GlobalCount V₁.heap held₁ [] []
  rw [heap₁, held₁_eq]
  exact globalCount_of_check (by decide)

/-- `V₁` is `V₀` but at the copy's block. -/
theorem heap₁_ne {y : Nat} (h : y ≠ 0x1000) : V₁.heap y = V₀.heap y := by
  simp [V₁, AllocView.addObj, LeanHeap.set, h]

/-- **The copy is accepted at the call site**: `GcdStep`'s private
disjunct, through `GcdPrivForm`'s copy disjunct (the source persistent,
`rc = 0`), the operand, its bytes and every field naming it kept, the
cursor kept. -/
theorem copy_ok (Q₀ : Nat → Prop) (hf : Nat → Nat) :
    GcdStep PA Q₀ 0 hf gC [] .idle (single 0x40) (single 0x1000) (stOf V₀ rd₀ held₀)
      (stOf V₁ rd₁ held₁) .idle cur₁ cur₁ :=
  ⟨roles₁, .inr ⟨rfl, rfl, rfl, fun _ _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
    .inr ⟨copy_env, PE, 0x40, capC, 0x1000, eObj.1, rfl, rfl, fun _ => rfl, fun _ => rfl, copy_run⟩,
    by simp [WriterEdge, stOf, liveWriters, GState.callW, GState.writers], rfl,
    fun b hb _ => by
      rw [addrs₁] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
      subst hb
      refine ⟨rfl, rfl, heap₁_ne (by decide), rfl, rfl, fun o ho x _ hx => ?_, rfl⟩
      cases Option.some.inj (ho : some nObj = some o)
      have : nObj.extent = 32 := by decide
      exact writeBytes_writesOnly rd₀ 0x1000 _ x (.inl (by omega)),
    fun _ hb => by simp [cur₁, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start] at hb,
    fun b _ y i => by
      by_cases hy : y = 0x1000
      · subst hy; exact Iff.rfl.trans (by
          show (cC.2.fields[i]? = some b) ↔ (none : Option Nat) = some b
          simp [cC, ObjBody.fields])
      · simp only [stOf, heap₁_ne hy]⟩⟩

/-! ## 1n. The copy of a non-persistent scalar array -/

/-- **The copy form without its count** (a local test definition): any
scalar-array copy consuming its source's reference and producing the
copy's, the source at any count. -/
def OldCopyS (A : AddrProfile) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  ∃ (E : RuntimeEnv A) (x cap r : Nat), (∀ q, c q = single x q) ∧ (∀ q, p q = single r q) ∧
    CopySarray E x cap s.g.V s.g.rd (.ok (r, s'.g.V, s'.g.rd))

/-- The source at count 1, and the operand. -/
def lN : List (Nat × Obj) := [(0x40, eObj₁), (0x80, nObj)]

def VN : AllocView := vOf lN

def rdN : ByteReader := readerOf lN

theorem ndN : (lN.map (·.1)).Nodup := by decide

/-- The view the drop starts from: the copy added. -/
def VNa : AllocView := VN.addObj 0x1000 (cC)

def lNa : List (Nat × Obj) := (0x1000, cC) :: lN

theorem ndNa : (lNa.map (·.1)).Nodup := by decide

theorem heapNa : VNa.heap = LeanHeap.ofList lNa := addObj_heap _ _ _

/-- After the drop: the source freed. -/
def lNd : List (Nat × Obj) := [(0x1000, cC), (0x80, nObj)]

theorem ndNd : (lNd.map (·.1)).Nodup := by decide

def VN' : AllocView :=
  { VNa with heap := .ofList lNd, blocks := VNa.blocks.filter fun b => b.1 ∉ [0x40] }

def rdN' : ByteReader := writeBytes rdN 0x1000 (cC).encode

/-- **The drop ending the copy frees the source** (a deletion of it
alone: it has no field). -/
theorem delN : Deletion (.ofList lNa) 0x40 [0x40] (.ofList lNd) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, rfl⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨eObj₁, rfl, by decide +revert⟩
  freed := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := fun c o hc hF => by
    have hm := ofList_mem ndNa hc
    simp only [lNa, lN, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact absurd (List.mem_singleton_self _) hF
    · exact ⟨1, by decide, rfl⟩
  absent := fun _ => absent_of_sub ndNa ndNd (by decide)

/-- What the deletion keeps has its count. -/
theorem keptN {c : Nat} {o o' : Obj} (h : LeanHeap.ofList lNa c = some o)
    (h' : LeanHeap.ofList lNd c = some o') : o' = o := kept_of_sub ndNa ndNd (by decide) h h'

/-- **The runtime's copy of the empty array at count 1**: the copy into
a fresh block, then the drop freeing the source. -/
theorem copyN_run : CopySarray PE 0x40 capC VN rdN (.ok (0x1000, VN', rdN')) := by
  obtain ⟨hw, ho⟩ := copy_written rdN
  exact ⟨eObj₁.1, 0, [], rfl, fresh lN ndN (by decide), rdN', hw, ho, eObj₁, rfl,
    [0x40], .ofList lNd, by show Deletion VNa.heap _ _ _; rw [heapNa]; exact delN, rfl,
    fun _ _ _ _ => rfl, fun c o _ h h' hne => absurd (congrArg (·.1.rc) (keptN (by
      have h₂ : VNa.heap c = some o := h
      rwa [heapNa] at h₂) h')) hne⟩

/-- **The copy of the empty array at count 1** is admitted by `OldCopyS`
and rejected at the call site: no form of `GcdPrivForm` admits it
(`DecPrivForm` has no scalar-array copy; the copy disjunct asks the
source persistent, `rc = 0`). -/
theorem copyN_rejected (Q₀ : Nat → Prop) (hf : Nat → Nat) (held held' : Nat → Nat) :
    OldCopyS PA (single 0x40) (single 0x1000) (stOf VN rdN held) (stOf VN' rdN' held') ∧
      ¬ GcdStep PA Q₀ 0 hf gC [] .idle (single 0x40) (single 0x1000) (stOf VN rdN held)
        (stOf VN' rdN' held') .idle cur₁ cur₁ := by
  refine ⟨⟨PE, 0x40, capC, 0x1000, fun _ => rfl, fun _ => rfl, copyN_run⟩, ?_⟩
  rintro ⟨-, ⟨pre, act, cur, hrest, -⟩ | ⟨-, -, -, -, hform, -⟩⟩
  · simp [cur₁, GcdCursor.start] at hrest
  rcases hform with hD | ⟨-, E, x, cap, r, h, hx, hrc, hc, -, -⟩
  · rcases hD with ⟨hA, -⟩ | ⟨y, o, o', hU, -⟩ | ⟨-, ⟨x, hc0, -, -⟩ | ⟨x, -, hp0, -⟩ | ⟨x, -, hp0, -⟩ |
        ⟨E, x, r, cap, h, es, hx, -⟩ | ⟨E, x, cap, r, hcs⟩⟩
    · rcases hA.heap 0x40 with he | ⟨hn, -⟩ | ⟨o, ho, -, -, -, hp⟩
      · exact (by decide : ¬ VN'.heap 0x40 = VN.heap 0x40) he
      · exact (by decide : ¬ VN.heap 0x40 = none) hn
      · cases Option.some.inj (ho : some eObj₁ = some o)
        exact absurd (hp 0x1000) (by decide)
    · have := congrArg AllocView.blocks hU.view
      exact (by decide : ¬ VN'.blocks = VN.blocks) this
    · exact absurd (hc0 0x40) (by decide)
    · exact absurd (hp0 0x1000) (by decide)
    · exact absurd (hp0 0x1000) (by decide)
    · have hm := ofList_mem ndN (hx : LeanHeap.ofList lN x = some _)
      simp [lN, eObj₁, nObj] at hm
    · obtain ⟨h, c0, len, d, hx, -⟩ := hcs
      have hm := ofList_mem ndN (hx : LeanHeap.ofList lN x = some _)
      simp [lN, eObj₁, nObj] at hm
  · have hx0 : x = 0x40 := by
      have h₁ := hc 0x40
      rw [single_self] at h₁
      unfold single at h₁
      split at h₁
      · next e => exact e.symm
      · exact absurd h₁ (by decide)
    subst hx0
    have e := congrArg Prod.fst (Option.some.inj (hx : some eObj₁ = some (h, .sarray 0 [])))
    subst e
    exact absurd hrc (by decide)

/-! ## 5n. A private drop funded from a guarded physical field -/

/-- A pair of fields `[f₀, f₁]`, 24 bytes. -/
def pairObj : Obj := (⟨1, 24, 2, 0⟩, .ctor [0x40, 0x80] [])

/-- An unbound object `x` whose one field names `f₀`. -/
def xObj : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

/-- The live state pair `q = 0x100` of `f₀ = 0x40` (persistent: the
empty scalar array at count 0) and `f₁ = 0x80`; the unbound `x = 0x200`
naming `f₀`. -/
def l₅ : List (Nat × Obj) := [(0x40, eObj), (0x80, nObj), (0x100, pairObj), (0x200, xObj)]

def V₅ : AllocView := vOf l₅

def rd₅ : ByteReader := readerOf l₅

theorem nd₅ : (l₅.map (·.1)).Nodup := by decide

theorem wf₅ : V₅.WF PA rd₅ := wfList l₅ nd₅ (by decide)

/-- After `x`'s deletion. -/
def l₅' : List (Nat × Obj) := [(0x40, eObj), (0x80, nObj), (0x100, pairObj)]

theorem nd₅' : (l₅'.map (·.1)).Nodup := by decide

def V₅' : AllocView :=
  { V₅ with heap := .ofList l₅', blocks := V₅.blocks.filter fun b => b.1 ∉ [0x200] }

/-- The references: the call's to the pair and to `x`. -/
def held₅ : Nat → Nat := heldOf [(0x100, 1), (0x200, 1)]

/-- After the drop of `x`. -/
def held₅' : Nat → Nat := fun q => held₅ q + 0 - single 0x200 q

theorem held₅'_eq : held₅' = heldOf [(0x100, 1)] := by
  funext q
  by_cases h : q = 0x100
  · subst h; decide
  · by_cases h' : q = 0x200
    · subst h'; decide
    · simp [held₅', held₅, heldOf, List.lookup, single, h', beq_false_of_ne h, beq_false_of_ne h']

/-- The cursor: the state pair live, the operands small. -/
def g₅ : GcdArgs := ⟨box 3, box 5, 3, 5, .a⟩

def cur₅ : GcdCursor := { GcdCursor.start [] with st := some (.live 0x100 0x40 0x80) }

theorem roles₅ : GcdRoles g₅ cur₅ := by unfold GcdRoles; decide

theorem addrs₅ : g₅.heapOps ++ cur₅.liveAddrs = [0x100, 0x40, 0x80] := by decide

/-- **`x`'s deletion**: `x` freed, its field's decrement of the
persistent `f₀` leaving its count 0. -/
theorem del₅ : Deletion (.ofList l₅) 0x200 [0x200] (.ofList l₅') where
  nodup := by decide
  head := rfl
  lifo := ⟨1, rfl⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨xObj, rfl, by decide +revert⟩
  freed := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; rfl
  survivors := fun c o hc hF => by
    have hm := ofList_mem nd₅ hc
    simp only [l₅, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact absurd (List.mem_singleton_self _) hF
  absent := fun _ => absent_of_sub nd₅ nd₅' (by decide)

/-- What the deletion keeps has its count. -/
theorem kept₅ {c : Nat} {o o' : Obj} (h : LeanHeap.ofList l₅ c = some o)
    (h' : LeanHeap.ofList l₅' c = some o') : o' = o := kept_of_sub nd₅ nd₅' (by decide) h h'

/-- **The runtime's drop of `x`** (`lean_dec_ref`, freeing it): no
write but its block, no count but `x`'s changed. -/
theorem drop₅ : DecRef 0x200 V₅ rd₅ (.ok (V₅', rd₅)) :=
  ⟨xObj, rfl, [0x200], .ofList l₅', del₅, rfl, fun _ _ _ _ => rfl,
    fun _ _ _ h h' hne => absurd (congrArg (·.1.rc) (kept₅ h h')) hne⟩

/-- **The drop is a whole primitive of its domain** (`PrimX.decRef`), the
invariant after it included. -/
theorem env₅ : EnvPrimX PA (single 0x200) (fun _ => 0) (stOf V₅ rd₅ held₅).g (stOf V₅' rd₅ held₅').g := by
  have pre : DropPreGlobal PA held₅ held₅ [] [] 0x200 V₅ rd₅ :=
    ⟨⟨globalCount_of_check (l := l₅) (hl := [(0x100, 1), (0x200, 1)]) (by decide),
        fun _ h => by cases h⟩,
      fun _ => Nat.le_refl _, by decide, DropLedgerOK.nil _ _, wf₅.dropCountWords rfl,
      wf₅.dropFrees (frees_of nd₅ (by decide))⟩
  have skips : DropSkips V₅.heap V₅'.heap 0x200 [] :=
    .inr ⟨[0x200], del₅, by simp, fun c => by
      show 0 = deletionSkipped (.ofList l₅) [0x200] c
      by_cases h1 : c = 0x40
      · subst h1; decide
      by_cases h2 : c = 0x80
      · subst h2; decide
      by_cases h3 : c = 0x100
      · subst h3; decide
      by_cases h4 : c = 0x200
      · subst h4; decide
      simp [deletionSkipped, LeanHeap.ofList, l₅, List.lookup, beq_false_of_ne h1,
        beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]⟩
  refine ⟨.decRef (own := held₅) (L₂ := []) pre drop₅ (by simp) skips, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, fun _ h => by cases h⟩
  show GlobalCount (.ofList l₅') held₅' [] []
  rw [held₅'_eq]
  exact globalCount_of_check (by decide)

/-- **The private edge without its field guard** (a local test
definition): `GcdPriv` without its last clause, the per-source,
per-index guard on every field naming a heap operand or a live
binding. -/
def OldPriv (A : AddrProfile) (Q₀ : Nat → Prop) (tid : Nat) (g : GcdArgs) (W : List Nat)
    (cur : GcdCursor) (c p : Nat → Nat) (s s' : RunState) : Prop :=
  (∀ r rest, cur.rest ≠ .inc r .land :: rest ∧ cur.rest ≠ .dec r .relLand :: rest) ∧
  GcdPrivForm A Q₀ c p s s' ∧ ¬ WriterEdge tid W s s' ∧ s'.g.pend = s.g.pend ∧
  GcdKeepsBut g cur [] c p s s' ∧ GcdRawKept cur [] s s'

/-- What the drop keeps: every object but `x`. -/
theorem heap₅ {b : Nat} (hb : b ≠ 0x200) : V₅'.heap b = V₅.heap b := by
  by_cases h1 : b = 0x40
  · subst h1; rfl
  by_cases h2 : b = 0x80
  · subst h2; rfl
  by_cases h3 : b = 0x100
  · subst h3; rfl
  simp [V₅', V₅, vOf, LeanHeap.ofList, l₅, l₅', List.lookup, beq_false_of_ne h1,
    beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne hb]

/-- **`x`'s drop at the live pair** is admitted by `OldPriv` (a whole
`DecRef` primitive, `DecPrivForm`'s; the pair, `f₀` and `f₁` kept: the
decrement of the persistent `f₀` writes no count and logs nothing) and
rejected at the call site by the field guard at `f₀`: the field of `x`
at index 0 named `f₀` before the drop and is gone after it. -/
theorem drop_guarded (Q₀ : Nat → Prop) (hf : Nat → Nat) :
    OldPriv PA Q₀ 0 g₅ [] cur₅ (single 0x200) (fun _ => 0) (stOf V₅ rd₅ held₅) (stOf V₅' rd₅ held₅') ∧
      ¬ GcdStep PA Q₀ 0 hf g₅ [] .idle (single 0x200) (fun _ => 0) (stOf V₅ rd₅ held₅)
        (stOf V₅' rd₅ held₅') .idle cur₅ cur₅ := by
  refine ⟨⟨fun _ _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
    .inl (.inr (.inr ⟨env₅, .inr (.inr (.inl ⟨0x200, fun _ => rfl, fun _ => rfl, drop₅⟩))⟩)),
    by simp [WriterEdge, stOf, liveWriters, GState.callW, GState.writers], rfl,
    fun b hb _ => ?_, fun _ hb => by simp [cur₅, GcdCursor.rawBlocks, GcdPair.block, GcdCursor.start] at hb⟩, ?_⟩
  · have hne : b ≠ 0x200 := by
      rw [addrs₅] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    have hc : single 0x200 b = 0 := by simp [single, hne]
    have hh : held₅' b = held₅ b := by simp [held₅', hc]
    exact ⟨hc, rfl, heap₅ hne, hh, hh, fun _ _ _ _ _ => rfl, rfl⟩
  rintro ⟨-, ⟨pre, act, cur, hrest, -⟩ | ⟨-, -, -, -, -, -, -, -, -, hguard⟩⟩
  · simp [cur₅, GcdCursor.start] at hrest
  have hmem : (0x40 : Nat) ∈ g₅.heapOps ++ cur₅.liveAddrs := by rw [addrs₅]; decide
  exact absurd ((hguard 0x40 hmem 0x200 0).2 rfl) (by decide)

end LeanObjectModel.GcdNarrowCopy
