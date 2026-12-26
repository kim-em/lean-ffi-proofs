/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Tests for the decimal trace's fill, at a concrete cut (OP3-5-WRITERS-DEC)

`LeanObjectModel/DecGrammar.lean`, the fill of `lean_mk_array(1, box(0))`
(Div.c:3302, object.cpp:2402-2421) at `0x100`, the argument `a` at `0x500`:
- **The fill's edges at the size-first cut** (`start_op`, `store_op`,
  `finish_op`): from the cut after `fillAlloc` (the empty array of capacity
  1 adopted, its size word already 1, `g₀`), the writer's start, its one
  store of `box 0` and its finish are the `fillStart`, `fillStore` and
  `fillFinish` actions, the cursor's fill `.allocated`, then `.started`, then
  none.
- **No private edge at that cut** (`alloc_old`, `alloc_rejected`): a raw
  allocation at the same cut is a private edge under the form that
  excluded only a started fill (`OldDecPriv`, this file's copy of the
  earlier `DecPriv`), and none under `DecPriv`, which requires no fill
  bound. (This supersedes the fill-cursor example in
  `tests/LeanObjectModelTests/DecGrammar.lean`, `DecPrivAdoptTests`, whose
  state is no post-`fillAlloc` cut.)
-/

namespace LeanObjectModelTests.DecFill

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-- The fill destination as adopted: capacity 1, no element yet. -/
def E : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [])
/-- and filled. -/
def F : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [box 0])

def lE : List (Nat × Obj) := [(0x100, E)]
def lF : List (Nat × Obj) := [(0x100, F)]

/-- The bytes at the cut: the adopted array, its size word already 1. -/
def rd₁ : ByteReader := fun x => if 0x108 ≤ x ∧ x < 0x110 then readerOf lF x else readerOf lE x

def V₀ : AllocView := ⟨.ofList lE, [], [(0x100, 32)]⟩
def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x100 (E.1, .array 1 ([] ++ [box 0])) }

def w₀ : EdgeWriter := decFillW 0x100 1 0

/-- The cut after `fillAlloc`. -/
def g₀ : GState := ⟨V₀, rd₁, fun q => if q = 0x100 then 1 else 0, [], [], [], [], [], [], []⟩
/-- After the writer's start, -/
def g₁ : GState := { g₀ with pend := [.writer w₀] }
/-- its store, -/
def g₂ : GState :=
  { g₁ with V := V₁, rd := readerOf lF,
            held := fun q => g₁.held q - if w₀.movesIn (box 0) && q == box 0 then 1 else 0,
            pend := [.writer (w₀.stored (box 0))] }
/-- and its finish. -/
def g₃ : GState := { g₂ with pend := [] }

def st (g : GState) : RunState := ⟨g, fun q => if q = 0x100 then 1 else 0, fun _ => False, fun _ => False, none⟩

/-- The cursors: the fill bound `.allocated`, `.started` at 0 and 1 stored, then unbound. -/
def cur₀ (rest : List DecAct) : DecCursor :=
  ⟨.fillStart :: .fillStore :: .fillFinish :: rest, none, none, none, some (.allocated 0x100 1)⟩
def cur₁ (rest : List DecAct) : DecCursor :=
  ⟨.fillStore :: .fillFinish :: rest, none, none, none, some (.started 0x100 1 0)⟩
def cur₂ (rest : List DecAct) : DecCursor :=
  ⟨.fillFinish :: rest, none, none, none, some (.started 0x100 1 1)⟩
def cur₃ (rest : List DecAct) : DecCursor := ⟨rest, none, none, none, none⟩

theorem stored_eq : w₀.stored (box 0) = decFillW 0x100 1 1 := by decide

/-- The adopted array and the filled one differ in the size word and the slot alone. -/
theorem lF_lE {x : Nat} (h1 : ¬ (0x108 ≤ x ∧ x < 0x110)) (h2 : x < 0x118 ∨ 0x120 ≤ x) :
    readerOf lF x = readerOf lE x := by
  by_cases hx : 0x100 ≤ x ∧ x < 0x120
  · have key : ∀ k < 32, ¬ (8 ≤ k ∧ k < 16) → (k < 24 ∨ 32 ≤ k) →
        readerOf lF (0x100 + k) = readerOf lE (0x100 + k) := by decide
    have e : x = 0x100 + (x - 0x100) := by omega
    rw [e]; exact key _ (by omega) (by omega) (by omega)
  · have hE : E.encode.length = 24 := by decide
    have hF : F.encode.length = 32 := by decide
    have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 32) := by omega
    have hn' : ¬ (0x100 ≤ x ∧ x < 0x100 + 24) := by omega
    simp only [readerOf, lF, lE, List.find?_cons, hE, hF, hn, hn', decide_false]

theorem start : PendStepX A (fun _ => 0) (fun _ => 0) g₀ g₁ :=
  .start (w := w₀) (h := E.1) (cap := 1) rfl rfl rfl
    ⟨readerOf lE, fun x hx => by
      show rd₁ x = readerOf lE x
      unfold rd₁
      rw [ite_eq_right (by simp only [Layout.offSize, w₀, decFillW] at hx; omega)], by decide⟩
    rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv hs => by cases hv; exact absurd (by decide) hs)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (by decide)

theorem store : PendStepX A (fun q => if w₀.movesIn (box 0) && q == box 0 then 1 else 0) (fun _ => 0)
    g₁ g₂ :=
  .store (w := w₀) (h := E.1) (cap := 1) (xs := []) (a := box 0) (List.mem_singleton_self _)
    (by decide) rfl rfl (fun _ e => by cases e) (fun _ e => by cases e; rfl)
    (fun h => absurd (by decide) h) (fun h => absurd h (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl
    (fun x hx => by
      simp only [w₀, decFillW, Layout.arrayDataOff] at hx
      show readerOf lF x = rd₁ x
      unfold rd₁
      by_cases h : 0x108 ≤ x ∧ x < 0x110
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact lF_lE h (by omega))
    (by decide) List.not_mem_nil rfl (by decide) (fun h => absurd h (by decide))

theorem finish : PendStepX A (fun _ => 0) (fun _ => 0) g₂ g₃ :=
  .finish (w := w₀.stored (box 0)) (o := F) (List.mem_singleton_self _) rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)

/-- `a` (`0x500`, absent) kept by every step here: nothing at it changes. -/
theorem keeps {c p : Nat → Nat} {g g' : GState} (hc : c 0x500 = 0) (hp : p 0x500 = 0)
    (hH : g.V.heap 0x500 = none) (hH' : g'.V.heap 0x500 = none) (hh : g'.held 0x500 = g.held 0x500)
    (hL : g'.L = g.L) : DecKeeps c p (st g) (st g') 0x500 :=
  ⟨hc, hp, by simp only [st, hH, hH'], rfl, hh, fun o ho => by simp [st, hH] at ho,
    by simp only [st, hL]⟩

theorem keepsBut {c p : Nat → Nat} {g g' : GState} {cur : DecCursor} (hl : cur.liveAddrs = [0x100])
    (hk : DecKeeps c p (st g) (st g') 0x500) : DecKeepsBut 0x500 cur [0x100] c p (st g) (st g') := by
  intro b hb hnot
  rw [hl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hk
  · simp at hnot

/-- **The writer's start is the `fillStart` action** at the size-first cut. -/
theorem start_op {tid : Nat} {hf : Nat → Nat} (rest : List DecAct) :
    DecActOp A tid 0x500 hf [] .idle (fun _ => 0) (fun _ => 0) (st g₀) (st g₁) .idle
      (cur₀ rest) (cur₁ rest) .fillStart :=
  ⟨rfl, rfl, rfl, rfl, rfl, (fun _ _ _ h => by cases h), 0x100, 1, rfl, rfl, by decide,
    keepsBut rfl (keeps rfl rfl rfl rfl rfl rfl), start, rfl⟩

/-- **Its store is the `fillStore` action.** -/
theorem store_op {tid : Nat} {hf : Nat → Nat} (rest : List DecAct) :
    DecActOp A tid 0x500 hf [0x100] .idle (fun q => if w₀.movesIn (box 0) && q == box 0 then 1 else 0)
      (fun _ => 0) (st g₁) (st g₂) .idle (cur₁ rest) (cur₂ rest) .fillStore :=
  ⟨rfl, rfl, rfl, rfl, rfl, 0x100, 1, 0, rfl, rfl, by decide, List.mem_singleton_self _, by decide,
    keepsBut rfl (keeps (by decide) rfl rfl rfl (by decide) rfl), (fun _ _ _ h => by cases h),
    List.mem_singleton_self _, store, by decide⟩

/-- **Its finish is the `fillFinish` action**, the fill unbound after it. -/
theorem finish_op {tid : Nat} {hf : Nat → Nat} (rest : List DecAct) :
    DecActOp A tid 0x500 hf [0x100] .idle (fun _ => 0) (fun _ => 0) (st g₂) (st g₃) .idle
      (cur₂ rest) (cur₃ rest) .fillFinish :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ _ h => by cases h), 0x100, 1, rfl,
    List.mem_singleton_self _, by decide, keepsBut rfl (keeps rfl rfl rfl rfl rfl rfl),
    by decide, finish, by decide⟩

/-! ## No private edge at the cut -/

/-- The earlier private edge, which excluded only a started fill
(local to this file, for the comparison). -/
def OldDecPriv (A : AddrProfile) (Q₀ : Nat → Prop) (tid a : Nat) (W : List Nat) (cur : DecCursor)
    (c p : Nat → Nat) (s s' : RunState) : Prop :=
  (∀ rest, cur.rest ≠ .incLand :: rest ∧ cur.rest ≠ .relLand :: rest) ∧
  (∀ dst n done, cur.fill ≠ some (.started dst n done)) ∧
  DecPrivForm A Q₀ c p s s' ∧ ¬ WriterEdge tid W s s' ∧ s'.g.pend = s.g.pend ∧
  DecKeepsBut a cur [] c p s s' ∧ DecRetiredKept cur s s' ∧
  ∀ b ∈ a :: cur.liveAddrs, ∀ (y i : Nat), ((s'.g.V.heap y).bind fun o => o.2.fields[i]?) = some b ↔
    ((s.g.V.heap y).bind fun o => o.2.fields[i]?) = some b

/-- A raw allocation of 16 bytes at `0x200`, at the cut. -/
def gR : GState := { g₀ with V := { V₀ with pending := [(0x200, 16)] }, raw := [(0x200, 16)] }

theorem raw : AllocStep A (fun _ => 0) (fun _ => 0) g₀ gR :=
  .alloc (p := 0x200) (n := 16) (by decide) (by decide)
    ⟨(fun a o h => by
      have : a = 0x100 ∧ o = E := by
        by_cases e : a = 0x100
        · subst e; exact ⟨rfl, by simpa [g₀, V₀, LeanHeap.ofList, lE, List.lookup] using h.symm⟩
        · simp [g₀, V₀, LeanHeap.ofList, lE, List.lookup, beq_false_of_ne e] at h
      obtain ⟨rfl, rfl⟩ := this; decide),
     (fun b hb => by simp [g₀, V₀] at hb),
     (fun b hb => by simp only [g₀, V₀, List.mem_singleton] at hb; subst hb; decide)⟩
    rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl (by unfold Packable; decide) (by decide)

theorem keeps_raw (b : Nat) : DecKeeps (fun _ => 0) (fun _ => 0) (st g₀) (st gR) b :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, rfl⟩

/-- **The earlier form admits the inserted allocation at the cut**, -/
theorem alloc_old {tid : Nat} (rest : List DecAct) :
    OldDecPriv A (fun _ => False) tid 0x500 [0x100] (cur₀ rest) (fun _ => 0) (fun _ => 0) (st g₀) (st gR) :=
  ⟨fun _ => ⟨(fun h => by simp [cur₀] at h), (fun h => by simp [cur₀] at h)⟩, (fun _ _ _ h => by cases h),
    .inl ⟨raw, rfl, rfl, (fun x o h h' => by simp only [st, gR, g₀] at h h'; rw [h] at h'; cases h')⟩,
    by simp [WriterEdge, st, g₀, gR, liveWriters, GState.callW, GState.writers], rfl,
    (fun b _ _ => keeps_raw b), (fun _ _ _ h => by cases h), fun _ _ _ _ => Iff.rfl⟩

/-- **and `DecPriv` does not**: the fill is bound. -/
theorem alloc_rejected {tid : Nat} (rest : List DecAct) :
    ¬ DecPriv A (fun _ => False) tid 0x500 [0x100] (cur₀ rest) (fun _ => 0) (fun _ => 0) (st g₀) (st gR) :=
  fun h => by
    have h2 := h.2.1
    simp [cur₀] at h2

end LeanObjectModelTests.DecFill
