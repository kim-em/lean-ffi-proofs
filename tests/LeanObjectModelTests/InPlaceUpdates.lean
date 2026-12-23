/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel

/-!
# In-place updates: the premises where they have force

- `UpdateStep.padded` on a constructor with padding: a box of one byte
  (`UInt8`), its scalar area one byte and seven of padding (`pad`: the
  encoding, `Obj.encode`, stops at the scalar area). An update
  of the byte whose output reader dirties a padding byte still encodes
  the new object (`ObjAt` does not read padding) and writes only the
  object's storage (`WritesOnly`), and `padded` alone rejects it; the
  same update leaving the padding zero is an `UpdateStep`
  (`update_clean`).
- `UpdateKeepQ`'s same-target exemption (the frame-independent rule
  `UpdateStep` asked before KEEPS): an array holding a reference to a
  protected multi-threaded box, its slot swapped for another reference
  to the box (`lean_array_uset` of the same pointer), keeps an edge to
  it and is an `UpdateStep` meeting `UpdateKeepQ` with the box protected
  (`update_swap`, through the exemption); storing `lean_box(0)` instead
  takes out the array's last edge to the box, and no `UpdateStep`
  meeting `UpdateKeepQ` does that (`not_update_drop`). Since KEEPS the
  retention an update keeps is its actor's rule (`UpdateKeeps`); the
  rules side by side are in `KeepsUpdate.lean`.
- `UpdateAct.push`: `lean_array_push`'s in-place path appends within
  the capacity, the pushed reference the thread's; a full array has no
  push.
- The count arms: `RelyCount` tracks a count above the stuck band and
  keeps one in it; `InPlaceStep` floors a single-threaded count at the
  caller's references.
- `UpdateAct.string`: a string valid as UTF-8 with its length in
  characters stays so; an update to bytes that are not UTF-8, or to a
  wrong length, is not an update of a valid string; one already not
  UTF-8 is bounded by its storage alone.
-/

namespace LeanObjectModelTests.InPlaceUpdates

open LeanObjectModel

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Padding -/

/-- A single-threaded box of the byte `b`: one scalar byte, seven of
padding. -/
def P (b : UInt8) : Obj := (⟨1, 16, 0, 0⟩, .ctor [] [b])

example : (P 7).extent = 16 := by decide

def lP₀ : List (Nat × Obj) := [(0x300, P 7)]
def lP₁ : List (Nat × Obj) := [(0x300, P 9)]

/-- A box's bytes with its padding (`0x309` to `0x30f`, which
`readerOf` leaves unread) zero. -/
def pad (rd : ByteReader) : ByteReader := fun x => if 0x309 ≤ x ∧ x < 0x310 then some 0 else rd x

def rd₀ : ByteReader := pad (readerOf lP₀)
def rd₁ : ByteReader := pad (readerOf lP₁)

/-- The update's output reader, a padding byte (`0x309`) dirtied. -/
def rdDirty : ByteReader := fun x => if x = 0x309 then some 5 else rd₁ x

theorem objAt₀ : ObjAt A rd₀ 0x300 (P 7) := by decide
theorem objAt₁ : ObjAt A rd₁ 0x300 (P 9) := by decide

/-- The dirtied reader still holds the new box: `ObjAt` reads its
header and its byte, not its padding. -/
theorem objAt_dirty : ObjAt A rdDirty 0x300 (P 9) := by decide

theorem writes_dirty : WritesOnly rd₀ rdDirty 0x300 (P 7).extent := by
  intro x hx
  have h7 : (P 7).encode.length = 9 := by decide
  have h9 : (P 9).encode.length = 9 := by decide
  have he : (P 7).extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x300 ≤ x ∧ x < 0x300 + 9) := by omega
  have hp : ¬ (0x309 ≤ x ∧ x < 0x310) := by omega
  have hx9 : x ≠ 0x309 := by omega
  simp only [rdDirty, rd₀, rd₁, pad, readerOf, lP₀, lP₁, List.find?_cons, h7, h9, hn, hp,
    decide_false, hx9, ite_false]

/-- A box's padding read as zero from a reader of its encoding. -/
theorem padded_of {rd : ByteReader} {b : UInt8} (h : ∀ x, 0x309 ≤ x → x < 0x310 → rd x = some 0) :
    ZeroPadded rd 0x300 (P b) := by
  intro objs sc e x h1 h2
  simp only [P, ObjBody.ctor.injEq] at e; obtain ⟨rfl, rfl⟩ := e
  have he : (P b).extent = 16 := by simp [P, Obj.extent, align8, Layout.ctorObjsOff]
  simp only [he, List.length_nil, List.length_singleton, Layout.ctorObjsOff] at h1 h2
  exact h x (by omega) (by omega)

theorem padded₀ : ZeroPadded rd₀ 0x300 (P 7) :=
  padded_of fun x h1 h2 => by simp [rd₀, pad, h1, h2]

theorem padded₁ : ZeroPadded rd₁ 0x300 (P 9) :=
  padded_of fun x h1 h2 => by simp [rd₁, pad, h1, h2]

/-- The byte's update is an `UpdateAct` (`lean_ctor_set_uint8`). -/
theorem actP : UpdateAct (P 7) (P 9) (fun _ => 0) (fun _ => 0) :=
  .layout (objs := []) (sc := [7]) (tag := 0) rfl (by decide) rfl

/-- **The padding premise has force**: an update from a zero-padded
state whose output reader dirties padding meets every other byte
condition (`objAt_dirty`, `writes_dirty`, the object changed), but is
no `UpdateStep`. -/
theorem not_update_dirty {Q : Nat → Prop} {c p : Nat → Nat} {g g' : GState}
    (hrd : g.rd = rd₀) (hrd' : g'.rd = rdDirty) :
    ¬ UpdateStep A Q c p g g' 0x300 (P 7) (P 9) := fun h => by
  have := h.padded (hrd ▸ padded₀) [] [9] rfl 0x309 (by decide) (by decide)
  rw [hrd'] at this
  exact absurd this (by decide)

theorem writes_clean : WritesOnly rd₀ rd₁ 0x300 (P 7).extent := by
  intro x hx
  have h7 : (P 7).encode.length = 9 := by decide
  have h9 : (P 9).encode.length = 9 := by decide
  have he : (P 7).extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x300 ≤ x ∧ x < 0x300 + 9) := by omega
  have hp : ¬ (0x309 ≤ x ∧ x < 0x310) := by omega
  simp only [rd₀, rd₁, pad, readerOf, lP₀, lP₁, List.find?_cons, h7, h9, hn, hp, decide_false,
    ite_false]

def VP : AllocView := ⟨.ofList lP₀, [], [(0x300, 16)]⟩

def gP₀ : GState := ⟨VP, rd₀, fun _ => 1, [], [], [], [], [], [], []⟩

def gP₁ : GState := ⟨{ VP with heap := VP.heap.set 0x300 (P 9) }, rd₁, fun _ => 1, [], [], [], [], [], [], []⟩

/-- **The same update leaving the padding zero is an `UpdateStep`**: the
padding premise rejects the dirtied reader, not the update. -/
theorem update_clean : UpdateStep A (fun _ => False) (fun _ => 0) (fun _ => 0) gP₀ gP₁ 0x300 (P 7) (P 9) where
  obj := rfl
  act := actP
  guard := by simp [Obj.UpdateGuard, P]
  notQ := id
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le _ := Nat.zero_le _
  recv := .inl (by decide)
  view := rfl
  held := funext fun _ => rfl
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writes_clean
  objAt _ := objAt₁
  padded _ := padded₁

/-! ## `UpdateKeepQ`'s same-target exemption -/

/-- A single-threaded array of one slot, holding `w`. -/
def Arr (w : Nat) : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 1 [w])

/-- The protected box, multi-threaded. -/
def B : Obj := (⟨-2, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The swap: the slot's reference to the box replaced by another
reference to it, the old one taken out and the new one put in. -/
theorem actSwap : UpdateAct (Arr 0x40) (Arr 0x40) (single 0x40) (single 0x40) := by
  have h := UpdateAct.store (o := Arr 0x40) (SlotStore.array (i := 0) (u := 0x40) (v := 0x40) rfl)
  simpa [Arr, ObjBody.refWord, IsScalar] using h

/-- Its `UpdateKeepQ` obligation holds whatever is protected: the array keeps
a stable edge to the box. -/
theorem keepQ_swap {Q : Nat → Prop} {H : LeanHeap} {L : List InFlight} :
    ∀ u, 0 < (Arr 0x40).2.stable.refs.count u → (Arr 0x40).2.stable.refs.count u = 0 →
      ∀ a oa, Q a → H a = some oa → oa.1.rc < 0 → ¬ OwnedReach H.stable L (fun _ => True) (· = u) a :=
  fun _ hu h0 => absurd h0 (Nat.ne_of_gt hu)

def lK : List (Nat × Obj) := [(0x40, B), (0x200, Arr 0x40)]

def VK : AllocView := ⟨.ofList lK, [], [(0x40, 16), (0x200, 24)]⟩

def gK : GState := ⟨VK, readerOf lK, fun _ => 1, [], [], [], [], [], [], []⟩

def gK' : GState := { gK with V := { VK with heap := VK.heap.set 0x200 (Arr 0x40) } }

/-- The swap as an `UpdateStep`. -/
theorem update_swap_step : UpdateStep A (· = 0x40) (single 0x40) (single 0x40) gK gK' 0x200 (Arr 0x40)
    (Arr 0x40) where
  obj := rfl
  act := actSwap
  guard := by simp [Obj.UpdateGuard, Arr]
  notQ := by decide
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le q := by simp only [single, gK]; split <;> omega
  recv := .inl (by decide)
  view := rfl
  held := funext fun q => by simp only [gK', gK, single]; split <;> omega
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes _ _ := rfl
  objAt := id
  padded := id

/-- **The swap is an `UpdateStep` meeting `UpdateKeepQ`** with the box
protected and multi-threaded: the exemption, not the protection's
absence, admits it. -/
theorem update_swap : UpdateStep A (· = 0x40) (single 0x40) (single 0x40) gK gK' 0x200 (Arr 0x40)
      (Arr 0x40) ∧ UpdateKeepQ (· = 0x40) gK (Arr 0x40) (Arr 0x40) :=
  ⟨update_swap_step, keepQ_swap⟩

example : gK.V.heap 0x40 = some B ∧ B.1.rc < 0 := ⟨rfl, by decide⟩

/-- Storing `lean_box(0)` instead takes the box's reference out, the
array keeping no edge to it. -/
theorem actDrop : UpdateAct (Arr 0x40) (Arr 1) (fun _ => 0) (single 0x40) := by
  have h := UpdateAct.store (o := Arr 0x40) (SlotStore.array (i := 0) (u := 0x40) (v := 1) rfl)
  simpa [Arr, ObjBody.refWord, IsScalar] using h

/-- **The exemption is the only way past `UpdateKeepQ`**: with the box
protected and multi-threaded, no `UpdateStep` meeting `UpdateKeepQ`
takes the array's last stable edge to it (the statement before KEEPS,
when `UpdateStep` carried the rule as `keepQ`, restated with the rule
named; `KeepsUpdate.lean` has such a drop admitted by `UpdateKeeps` when
the frame retains the box another way). -/
theorem not_update_drop {Q : Nat → Prop} {c : Nat → Nat} {g g' : GState} (hq : Q 0x40)
    (hB : g.V.heap 0x40 = some B) :
    ¬ (UpdateStep A Q c (single 0x40) g g' 0x200 (Arr 0x40) (Arr 1) ∧
      UpdateKeepQ Q g (Arr 0x40) (Arr 1)) := fun ⟨_, h⟩ =>
  h 0x40 (by decide) (by decide) 0x40 B hq hB (by decide) (.root rfl)

/-! ## `UpdateKeepQ` follows stable slots only (HKEEP)

The array at `0x200` holds the unforced thunk `0x80`, whose closure
`0xC0` captures the protected multi-threaded box. Storing `lean_box(0)`
into the array's slot empties its last stable slot to the thunk; the
thunk reaches the box only through its closure slot, which is not
stable. The rule over every slot and owning edge rejects the store; the
stable-slot rule, `UpdateKeepQ`, admits it, and the store is an
`UpdateStep` meeting it (`update_thk`). -/

def thk : Obj := (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0xC0])

def clo : Obj := (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 2 [0x40])

def lT : List (Nat × Obj) := [(0x40, B), (0x80, thk), (0xC0, clo), (0x200, Arr 0x80)]

/-- In the stable heap, nothing is reached from the thunk but itself. -/
theorem stable_from_thk {x : Nat}
    (h : OwnedReach (LeanHeap.ofList lT).stable [] (fun _ => True) (· = 0x80) x) : x = 0x80 := by
  induction h with
  | root h => exact h
  | edge _ hy hlt _ ih =>
    subst ih
    obtain ⟨o, ho, rfl⟩ := LeanHeap.stable_some hy
    rw [show LeanHeap.ofList lT 0x80 = some thk by decide] at ho; cases ho
    simp [thk, ObjBody.stable, ObjBody.refs] at hlt

/-- The rule over every slot and owning edge rejects the store: the
array's slot to the thunk is its last, and the thunk reaches the box
through its closure. -/
example : ¬ ∀ u, 0 < single 0x80 u → (Arr 1).2.refs.count u = 0 → ∀ a oa, a = 0x40 →
    LeanHeap.ofList lT a = some oa → oa.1.rc < 0 →
    ¬ OwnedReach (LeanHeap.ofList lT) [] (fun _ => True) (· = u) a := fun hk =>
  hk 0x80 (by decide) (by decide) 0x40 B rfl (by decide) (by decide)
    (.edge (y := 0xC0) (.edge (y := 0x80) (x := 0xC0) (.root rfl) (o := thk) (by decide) (by decide) trivial)
      (o := clo) (by decide) (by decide) trivial)

def lT' : List (Nat × Obj) := [(0x40, B), (0x80, thk), (0xC0, clo), (0x200, Arr 1)]

def VT : AllocView := ⟨.ofList lT, [], [(0x40, 16), (0x80, 24), (0xC0, 32), (0x200, 32)]⟩

def gT : GState := ⟨VT, readerOf lT, fun _ => 1, [], [], [], [], [], [], []⟩

def gT' : GState :=
  { gT with V := { VT with heap := VT.heap.set 0x200 (Arr 1) }, rd := readerOf lT',
            held := fun q => 1 + single 0x80 q }

theorem actDropT : UpdateAct (Arr 0x80) (Arr 1) (fun _ => 0) (single 0x80) := by
  have h := UpdateAct.store (o := Arr 0x80) (SlotStore.array (i := 0) (u := 0x80) (v := 1) rfl)
  simpa [Arr, ObjBody.refWord, IsScalar] using h

theorem writesT : WritesOnly (readerOf lT) (readerOf lT') 0x200 (Arr 0x80).extent := by
  intro x hx
  have hB : B.encode.length = 16 := by decide
  have ht : thk.encode.length = 24 := by decide
  have hc : clo.encode.length = 32 := by decide
  have h8 : (Arr 0x80).encode.length = 32 := by decide
  have h1 : (Arr 1).encode.length = 32 := by decide
  have he : (Arr 0x80).extent = 32 := by decide
  rw [he] at hx
  have hn : ¬ (0x200 ≤ x ∧ x < 0x200 + 32) := by omega
  simp only [readerOf, lT, lT', List.find?_cons, hB, ht, hc, h8, h1, hn, decide_false]

/-- The store as an `UpdateStep`. -/
theorem update_thk_step : UpdateStep A (· = 0x40) (fun _ => 0) (single 0x80) gT gT' 0x200 (Arr 0x80) (Arr 1) where
  obj := rfl
  act := actDropT
  guard := by simp [Obj.UpdateGuard, Arr]
  notQ := by decide
  notD := List.not_mem_nil
  noStale _ := rfl
  consumed_le _ := Nat.zero_le _
  recv := .inl (by decide)
  view := rfl
  held := funext fun q => by simp [gT', gT]
  ledger := rfl
  D := rfl
  dels := rfl
  raw := rfl
  resv := rfl
  marks := rfl
  pend := rfl
  writes := writesT
  objAt _ := by decide
  padded _ _ _ h := by simp [Arr] at h

/-- **The store is an `UpdateStep` meeting `UpdateKeepQ`** with the box
protected and multi-threaded: the rule follows stable slots only, and
the thunk reaches nothing through them. -/
theorem update_thk : UpdateStep A (· = 0x40) (fun _ => 0) (single 0x80) gT gT' 0x200 (Arr 0x80) (Arr 1) ∧
    UpdateKeepQ (· = 0x40) gT (Arr 0x80) (Arr 1) := by
  refine ⟨update_thk_step, fun u hu _ a _ ha _ _ hr => ?_⟩
  have e : u = 0x80 := Classical.byContradiction fun e => by
    simp [Arr, ObjBody.stable, ObjBody.refs, ObjBody.fields] at hu
    exact e hu.1
  subst e ha
  exact absurd (stable_from_thk (show OwnedReach (LeanHeap.ofList lT).stable [] _ _ _ from hr)) (by decide)

/-! ## `lean_array_push` in place -/

/-- An array of capacity 2 holding the box, with room for one more. -/
def Arr2 (xs : List Nat) : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 xs)

/-- Pushing another reference to the box: the pushed reference the
thread's. -/
theorem actPush : UpdateAct (Arr2 [0x40]) (Arr2 [0x40, 0x40]) (single 0x40) (fun _ => 0) := by
  have h := UpdateAct.push (o := Arr2 [0x40]) (v := 0x40) rfl (by decide)
  simpa [Arr2, ObjBody.refWord, IsScalar] using h

/-- It keeps the extent and balances the array's references. -/
example : (Arr2 [0x40, 0x40]).extent = (Arr2 [0x40]).extent := actPush.extent

/-- A full array has no in-place push: `lean_array_push` copies it. -/
theorem not_push_full {o' : Obj} {c p : Nat → Nat} (h : UpdateAct (Arr2 [0x40, 0x40]) o' c p)
    (hsz : o'.2 = .array 2 [0x40, 0x40, 1]) : False := by
  cases h with
  | push he hl => simp [Arr2] at he; obtain ⟨rfl, rfl⟩ := he; simp at hl
  | store hs => cases hs with
    | array _ =>
      simp only [ObjBody.array.injEq] at hsz
      have := congrArg List.length hsz.2; simp at this
  | layout he => simp [Arr2] at he
  | sarray he => simp [Arr2] at he
  | string he => simp [Arr2] at he
  | rewrite _ _ _ hwf _ =>
    obtain ⟨hd, b⟩ := o'
    simp only at hsz; subst hsz
    exact absurd hwf.2.2.2.2.2.2.2 (by decide)

/-! ## The count arms -/

/-- `RelyCount` tracks a multi-threaded count above the stuck band, -/
example : RelyCount 0 (Layout.rcStuckSt + 1) (Layout.rcStuckSt + 2) := by
  unfold RelyCount; simp [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]
/-- which does not enter the band, -/
example : ¬ RelyCount 0 (Layout.rcStuckSt + 1) Layout.rcStuckSt := by
  unfold RelyCount; simp [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]
/-- and keeps a count at the band's boundary, stuck. -/
example : ¬ RelyCount 0 Layout.rcStuckSt (Layout.rcStuckSt + 1) := by
  unfold RelyCount; simp [Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax]

/-- The array at counts 2 and 1. -/
def ArrRc (rc : Int) : Obj := (⟨rc, 0, 0, Layout.tagArray⟩, .array 1 [0x40])

/-- `InPlaceStep`'s floor: a drop from 2 to 1 with the body kept is the
call's when the caller holds one reference, -/
example : InPlaceStep 1 (ArrRc 2) (ArrRc 1) :=
  .inl ⟨rfl, rfl, rfl, rfl, .inl ⟨by decide, by decide, .inl ⟨by decide, by decide⟩⟩⟩

/-- not when it holds both. -/
example : ¬ InPlaceStep 2 (ArrRc 2) (ArrRc 1) := by
  rintro (⟨-, -, -, -, ⟨-, -, h | h⟩ | h⟩ | ⟨hg, -⟩ | ⟨-, -, ⟨size, w, hth⟩ | ⟨size, v, v', hth, -⟩, -⟩)
  · exact absurd h.2 (by decide)
  · exact absurd h (by simp [ArrRc, Layout.rcStuckSt, Layout.intMin, Layout.rcIncMax])
  · unfold RelyCount at h; simp [ArrRc, Layout.rcStuckSt] at h
  · simp [Obj.UpdateGuard, ArrRc] at hg
  · simp [ArrRc] at hth
  · simp [ArrRc] at hth

/-! ## A string's length in characters -/

/-- `"é"` in UTF-8, two bytes, one character, -/
example : Utf8Length [0xC3, 0xA9] 1 := by decide
/-- not two; -/
example : ¬ Utf8Length [0xC3, 0xA9] 2 := by decide
/-- a lone continuation byte is not UTF-8. -/
example (n : Nat) : ¬ Utf8Length [0xA9] n := by
  have : String.fromUTF8? ⟨[(0xA9 : UInt8)].toArray⟩ = none := by decide
  simp [Utf8Length, this]

/-- A string of `"é"` at capacity 8. -/
def Str (len : Nat) (data : List UInt8) : Obj :=
  (⟨1, 0, 0, Layout.tagString⟩, .string 8 len data)

/-- Appending `"a"` in place (`lean_string_push`), the length one more, -/
example : UpdateAct (Str 1 [0xC3, 0xA9]) (Str 2 [0xC3, 0xA9, 0x61]) (fun _ => 0) (fun _ => 0) :=
  .string rfl (by decide) (by decide) fun _ => by decide

/-- while the same bytes with the length kept are not an update of the
valid string. -/
theorem not_string_len {c p : Nat → Nat}
    (h : UpdateAct (Str 1 [0xC3, 0xA9]) (Str 1 [0xC3, 0xA9, 0x61]) c p) : False := by
  cases h with
  | string he _ _ hu =>
    simp only [Str, ObjBody.string.injEq] at he; obtain ⟨-, rfl, rfl⟩ := he
    exact absurd (hu (by decide)) (by decide)
  | store hs => cases hs
  | rewrite _ _ _ _ hu => exact absurd (hu _ _ _ _ _ _ rfl rfl (by decide)) (by decide)

/-- A valid string's bytes rewritten to bytes that are not UTF-8 (a
lead byte twice), the length fitting, are not an update; -/
theorem not_string_malformed {c p : Nat → Nat}
    (h : UpdateAct (Str 1 [0xC3, 0xA9]) (Str 1 [0xC3, 0xC3]) c p) : False := by
  cases h with
  | string he _ _ hu =>
    simp only [Str, ObjBody.string.injEq] at he; obtain ⟨-, rfl, rfl⟩ := he
    exact absurd (hu (by decide)) (by decide)
  | store hs => cases hs
  | rewrite _ _ _ _ hu => exact absurd (hu _ _ _ _ _ _ rfl rfl (by decide)) (by decide)

/-- a string already not UTF-8 is bounded by its storage alone. -/
example : UpdateAct (Str 1 [0xA9]) (Str 2 [0xA9, 0x61]) (fun _ => 0) (fun _ => 0) :=
  .string rfl (by decide) (by decide) fun h => absurd h (by
    have : String.fromUTF8? ⟨[(0xA9 : UInt8)].toArray⟩ = none := by decide
    simp [Utf8Length, this])

/-! ## An in-place append (`lean_string_append`) -/

/-- Appending `"a"` (one byte, one character) to `"é"` in place is an
update (`UpdateAct.stringAppend_iff`): the bytes concatenated, the
lengths added; -/
example : UpdateAct (Str 1 [0xC3, 0xA9]) (Str 2 [0xC3, 0xA9, 0x61]) (fun _ => 0) (fun _ => 0) :=
  (UpdateAct.stringAppend_iff (d₂ := [0x61]) (len₂ := 1) (by decide)).mpr
    ⟨by decide, by decide, rfl, rfl⟩

/-- while appending a right operand built unchecked, `"é"`'s bytes with a
cached length of 2, is not: the result's cached length, 3, is not its
characters' count, 2. -/
theorem not_append_unchecked {c p : Nat → Nat} :
    ¬ UpdateAct (Str 1 [0x61]) (Str 3 [0x61, 0xC3, 0xA9]) c p := fun h =>
  absurd ((UpdateAct.stringAppend_iff (d₂ := [0xC3, 0xA9]) (len₂ := 2) (by decide)).mp h).2.1
    (by decide)

/-- Such an operand is no `String`'s object (`IsString.not_of_not_utf8Length`),
so no `String.append` whose arguments represent their values is passed
it. -/
example (s : String) :
    ¬ IsString (fun w => if w = 0x80 then some (Str 2 [0xC3, 0xA9]) else none) 0x80 s :=
  IsString.not_of_not_utf8Length (hdr := ⟨1, 0, 0, Layout.tagString⟩) (cap := 8) rfl (by decide) s

/-! ## `String` values' objects, updated at full capacity -/

/-- A heap of `"é"` at `0x80` (capacity 6) and `"€"` at `0x100`. -/
def SH : LeanHeap := fun w =>
  if w = 0x80 then some (⟨1, 0, 0, Layout.tagString⟩, .string 6 1 [0xC3, 0xA9])
  else if w = 0x100 then some (⟨1, 0, 0, Layout.tagString⟩, .string 4 1 [0xE2, 0x82, 0xAC])
  else none

theorem isE : IsString SH 0x80 "é" := ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 6, by decide, rfl⟩
theorem isEuro : IsString SH 0x100 "€" := ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 4, by decide, rfl⟩

/-- **`"é" ++ "€"` in place, using the whole capacity**: five bytes and
the NUL in six (`UpdateAct.stringAppend_of_isString`), the result the
concatenation's object, two characters (`IsString.stringAppend`); -/
example : UpdateAct (⟨1, 0, 0, Layout.tagString⟩, .string 6 1 [0xC3, 0xA9])
      (⟨1, 0, 0, Layout.tagString⟩, .string 6 2 [0xC3, 0xA9, 0xE2, 0x82, 0xAC])
      (fun _ => 0) (fun _ => 0) ∧
    IsString (SH.set 0x80 (⟨1, 0, 0, Layout.tagString⟩, .string 6 2 [0xC3, 0xA9, 0xE2, 0x82, 0xAC]))
      0x80 ("é" ++ "€") :=
  ⟨UpdateAct.stringAppend_of_isString isE isEuro (o := (⟨1, 0, 0, Layout.tagString⟩,
      .string 6 1 [0xC3, 0xA9])) rfl rfl rfl (by decide),
    isE.stringAppend isEuro rfl rfl⟩

/-- one byte more does not fit (no room for the NUL). -/
example {c p : Nat → Nat} : ¬ UpdateAct (⟨1, 0, 0, Layout.tagString⟩, .string 5 1 [0xC3, 0xA9])
    (⟨1, 0, 0, Layout.tagString⟩, .string 5 2 [0xC3, 0xA9, 0xE2, 0x82, 0xAC]) c p := fun h =>
  absurd ((UpdateAct.stringAppend_iff (d₂ := [0xE2, 0x82, 0xAC]) (len₂ := 1)
    (by decide)).mp h).1 (by decide)

/-- A heap of `"a"` at `0x80`, capacity 6. -/
def PH : LeanHeap := fun w =>
  if w = 0x80 then some (⟨1, 0, 0, Layout.tagString⟩, .string 6 1 [0x61]) else none

/-- **Pushing a four-byte character in place** (`IsString.stringPush`),
`lean_string_push`'s guard `m_size + 4 ≤ m_capacity` met exactly: the
character's four bytes appended, the length one more, the result
`"a".push '😀'`'s object. -/
example : UpdateAct (⟨1, 0, 0, Layout.tagString⟩, .string 6 1 [0x61])
      (⟨1, 0, 0, Layout.tagString⟩, .string 6 2 [0x61, 0xF0, 0x9F, 0x98, 0x80])
      (fun _ => 0) (fun _ => 0) ∧
    IsString (PH.set 0x80 (⟨1, 0, 0, Layout.tagString⟩, .string 6 2 [0x61, 0xF0, 0x9F, 0x98, 0x80]))
      0x80 ("a".push '😀') := by
  have he : String.utf8EncodeChar '😀' = [0xF0, 0x9F, 0x98, 0x80] := by decide
  have h := (show IsString PH 0x80 "a" from ⟨by decide, ⟨1, 0, 0, Layout.tagString⟩, 6, by decide, rfl⟩).stringPush
    (hdr := ⟨1, 0, 0, Layout.tagString⟩) (cap := 6) rfl '😀' (by decide)
  rw [he] at h; exact h

end LeanObjectModelTests.InPlaceUpdates
