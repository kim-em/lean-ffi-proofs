/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# Tests for the decimal trace's fill at length 2, at a concrete cut (DEC-TRACE-WITNESS)

`LeanObjectModel/DecGrammar.lean`, the fill of `lean_mk_array(2, box(0))`
(Div.c:3302, object.cpp:2402-2421) at `0x100`, the argument `a` at `0x500`,
as `tests/LeanObjectModelTests/DecFill.lean` does it at length 1:
- **The fill's edges at the size-first cut** (`start_op`, `store₀_op`,
  `store₁_op`, `finish_op`): from the cut after `fillAlloc 2` (the empty
  array of capacity 2 adopted, its size word already 2, `g₀`), the
  writer's start, its two stores of `box 0` and its finish are the
  `fillStart`, `fillStore`, `fillStore` and `fillFinish` actions.
- **The second store extends a nonempty prefix**: it starts from the
  array holding the first slot (`[box 0]`, cursor 1), writes only the
  second slot's word (`0x120`, `store₁`'s `WritesOnly`), and leaves the
  first slot's word as the first store wrote it (`slot₀_kept`).
-/

namespace LeanObjectModelTests.DecFillTwo

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-- The fill destination as adopted: capacity 2, no element yet. -/
def E : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [])
/-- and filled. -/
def F : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [box 0, box 0])

def lE : List (Nat × Obj) := [(0x100, E)]
def lF : List (Nat × Obj) := [(0x100, F)]

/-- The bytes at the cut: the adopted array, its size word already 2. -/
def rd₁ : ByteReader := fun x => if 0x108 ≤ x ∧ x < 0x110 then readerOf lF x else readerOf lE x
/-- After the first store: its slot written too. -/
def rd₂ : ByteReader := fun x =>
  if 0x108 ≤ x ∧ x < 0x110 ∨ 0x118 ≤ x ∧ x < 0x120 then readerOf lF x else readerOf lE x
/-- After the second: the filled array. -/
def rd₃ : ByteReader := readerOf lF

def V₀ : AllocView := ⟨.ofList lE, [], [(0x100, 40)]⟩
def V₁ : AllocView := { V₀ with heap := V₀.heap.set 0x100 (E.1, .array 2 ([] ++ [box 0])) }
def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x100 (E.1, .array 2 ([box 0] ++ [box 0])) }

def w₀ : EdgeWriter := decFillW 0x100 2 0
def w₁ : EdgeWriter := decFillW 0x100 2 1

/-- The cut after `fillAlloc 2`. -/
def g₀ : GState := ⟨V₀, rd₁, fun q => if q = 0x100 then 1 else 0, [], [], [], [], [], [], []⟩
/-- After the writer's start, -/
def g₁ : GState := { g₀ with pend := [.writer w₀] }
/-- its first store, -/
def g₂ : GState :=
  { g₁ with V := V₁, rd := rd₂,
            held := fun q => g₁.held q - if w₀.movesIn (box 0) && q == box 0 then 1 else 0,
            pend := [.writer (w₀.stored (box 0))] }
/-- its second, -/
def g₃ : GState :=
  { g₂ with V := V₂, rd := rd₃,
            held := fun q => g₂.held q - if w₁.movesIn (box 0) && q == box 0 then 1 else 0,
            pend := [.writer (w₁.stored (box 0))] }
/-- and its finish. -/
def g₄ : GState := { g₃ with pend := [] }

def st (g : GState) : RunState := ⟨g, fun q => if q = 0x100 then 1 else 0, fun _ => False, fun _ => False, none⟩

/-- The cursors: the fill bound `.allocated`, `.started` at 0, 1 and 2 stored, then unbound. -/
def cur₀ (rest : List DecAct) : DecCursor :=
  ⟨.fillStart :: .fillStore :: .fillStore :: .fillFinish :: rest, none, none, none,
    some (.allocated 0x100 2)⟩
def cur₁ (rest : List DecAct) : DecCursor :=
  ⟨.fillStore :: .fillStore :: .fillFinish :: rest, none, none, none, some (.started 0x100 2 0)⟩
def cur₂ (rest : List DecAct) : DecCursor :=
  ⟨.fillStore :: .fillFinish :: rest, none, none, none, some (.started 0x100 2 1)⟩
def cur₃ (rest : List DecAct) : DecCursor :=
  ⟨.fillFinish :: rest, none, none, none, some (.started 0x100 2 2)⟩
def cur₄ (rest : List DecAct) : DecCursor := ⟨rest, none, none, none, none⟩

theorem stored₀ : w₀.stored (box 0) = w₁ := by decide
theorem stored₁ : w₁.stored (box 0) = decFillW 0x100 2 2 := by decide

/-- The adopted array and the filled one differ in the size word and the slots alone. -/
theorem lF_lE {x : Nat} (h1 : ¬ (0x108 ≤ x ∧ x < 0x110)) (h2 : x < 0x118 ∨ 0x128 ≤ x) :
    readerOf lF x = readerOf lE x := by
  by_cases hx : 0x100 ≤ x ∧ x < 0x128
  · have key : ∀ k < 40, ¬ (8 ≤ k ∧ k < 16) → (k < 24 ∨ 40 ≤ k) →
        readerOf lF (0x100 + k) = readerOf lE (0x100 + k) := by decide
    have e : x = 0x100 + (x - 0x100) := by omega
    rw [e]; exact key _ (by omega) (by omega) (by omega)
  · have hE : E.encode.length = 24 := by decide
    have hF : F.encode.length = 40 := by decide
    have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 40) := by omega
    have hn' : ¬ (0x100 ≤ x ∧ x < 0x100 + 24) := by omega
    simp only [readerOf, lF, lE, List.find?_cons, hE, hF, hn, hn', decide_false]

theorem start : PendStepX A (fun _ => 0) (fun _ => 0) g₀ g₁ :=
  .start (w := w₀) (h := E.1) (cap := 2) rfl rfl rfl
    ⟨readerOf lE, fun x hx => by
      show rd₁ x = readerOf lE x
      unfold rd₁
      rw [ite_eq_right (by simp only [Layout.offSize, w₀, decFillW] at hx; omega)], by decide⟩
    rfl (by decide) List.not_mem_nil
    (fun h => GState.not_reserved_nil rfl _ h) rfl (fun _ => rfl) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun v hv hs => by cases hv; exact absurd (by decide) hs)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (by decide)

/-- The first store, into the empty array: slot 0 (`0x118`). -/
theorem store₀ : PendStepX A (fun q => if w₀.movesIn (box 0) && q == box 0 then 1 else 0) (fun _ => 0)
    g₁ g₂ :=
  .store (w := w₀) (h := E.1) (cap := 2) (xs := []) (a := box 0) (List.mem_singleton_self _)
    (by decide) rfl rfl (fun _ e => by cases e) (fun _ e => by cases e; rfl)
    (fun h => absurd (by decide) h) (fun h => absurd h (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl
    (fun x hx => by
      simp only [w₀, decFillW, Layout.arrayDataOff] at hx
      show rd₂ x = rd₁ x
      unfold rd₂ rd₁
      by_cases h : 0x108 ≤ x ∧ x < 0x110
      · simp only [h, and_self, true_or, ite_true]
      · have h' : ¬ (0x118 ≤ x ∧ x < 0x120) := by omega
        simp only [h, h', or_self, ite_false])
    (by decide) List.not_mem_nil rfl (by decide) (fun h => absurd h (by decide))

/-- **The second store extends the nonempty prefix**: from the array
holding `[box 0]` at cursor 1, it writes slot 1 (`0x120`) alone. -/
theorem store₁ : PendStepX A (fun q => if w₁.movesIn (box 0) && q == box 0 then 1 else 0) (fun _ => 0)
    g₂ g₃ :=
  .store (w := w₁) (h := E.1) (cap := 2) (xs := [box 0]) (a := box 0)
    (by show PendingOp.writer w₁ ∈ [.writer (w₀.stored (box 0))]; rw [stored₀]; exact List.mem_singleton_self _)
    (by decide) rfl rfl (fun _ e => by cases e) (fun _ e => by cases e; rfl)
    (fun h => absurd (by decide) h) (fun h => absurd h (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl
    (by show [PendingOp.writer (w₁.stored (box 0))] = [PendingOp.writer (w₀.stored (box 0))].map _
        rw [stored₀]; decide)
    (fun x hx => by
      simp only [w₁, decFillW, Layout.arrayDataOff] at hx
      show readerOf lF x = rd₂ x
      unfold rd₂
      by_cases h : 0x108 ≤ x ∧ x < 0x110 ∨ 0x118 ≤ x ∧ x < 0x120
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact lF_lE (by omega) (by omega))
    (by decide) List.not_mem_nil rfl (by decide) (fun h => absurd h (by decide))

/-- The first slot's word, as the first store wrote it, is kept by the second. -/
theorem slot₀_kept : WordAt g₂.rd 0x118 (box 0) ∧ WordAt g₃.rd 0x118 (box 0) := by decide

theorem finish : PendStepX A (fun _ => 0) (fun _ => 0) g₃ g₄ :=
  .finish (w := w₁.stored (box 0)) (o := F) (List.mem_singleton_self _) rfl rfl rfl (by decide)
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
  ⟨rfl, rfl, rfl, rfl, rfl, (fun _ _ _ h => by cases h), 0x100, 2, rfl, rfl, by decide,
    keepsBut rfl (keeps rfl rfl rfl rfl rfl rfl), start, rfl⟩

/-- **Its first store is a `fillStore` action**, from no element stored, -/
theorem store₀_op {tid : Nat} {hf : Nat → Nat} (rest : List DecAct) :
    DecActOp A tid 0x500 hf [0x100] .idle (fun q => if w₀.movesIn (box 0) && q == box 0 then 1 else 0)
      (fun _ => 0) (st g₁) (st g₂) .idle (cur₁ rest) (cur₂ rest) .fillStore :=
  ⟨rfl, rfl, rfl, rfl, rfl, 0x100, 2, 0, rfl, rfl, by decide, List.mem_singleton_self _, by decide,
    keepsBut rfl (keeps (by decide) rfl rfl rfl (by decide) rfl), (fun _ _ _ h => by cases h),
    List.mem_singleton_self _, store₀, by decide⟩

/-- **and its second another**, from one stored: the prefix extended. -/
theorem store₁_op {tid : Nat} {hf : Nat → Nat} (rest : List DecAct) :
    DecActOp A tid 0x500 hf [0x100] .idle (fun q => if w₁.movesIn (box 0) && q == box 0 then 1 else 0)
      (fun _ => 0) (st g₂) (st g₃) .idle (cur₂ rest) (cur₃ rest) .fillStore :=
  ⟨rfl, rfl, rfl, rfl, rfl, 0x100, 2, 1, rfl, rfl, by decide, List.mem_singleton_self _, by decide,
    keepsBut rfl (keeps (by decide) rfl rfl rfl (by decide) rfl), (fun _ _ _ h => by cases h),
    by decide, store₁, by decide⟩

/-- **Its finish is the `fillFinish` action**, the fill unbound after it. -/
theorem finish_op {tid : Nat} {hf : Nat → Nat} (rest : List DecAct) :
    DecActOp A tid 0x500 hf [0x100] .idle (fun _ => 0) (fun _ => 0) (st g₃) (st g₄) .idle
      (cur₃ rest) (cur₄ rest) .fillFinish :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ _ h => by cases h), 0x100, 2, rfl,
    List.mem_singleton_self _, by decide, keepsBut rfl (keeps rfl rfl rfl rfl rfl rfl),
    by decide, finish, by decide⟩

end LeanObjectModelTests.DecFillTwo
