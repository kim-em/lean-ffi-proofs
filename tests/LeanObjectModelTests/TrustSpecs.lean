/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import LeanObjectModel
import LeanObjectModelTests.RCChecks

/-!
# The trusted specifications, read on small cases

docs/TRUST.md trusts some definitions as specifications: what an extern
must do, or what the other threads are allowed to do, rather than facts
about the runtime. Their evidence is that they say what their rows say.
Each test here takes one such definition on a small heap and shows it
accepting a case its row allows and rejecting one its row excludes:
- the RC discipline (`RC.lean`, `Basic.lean`): `Support` and `edgesFrom`,
  `RCSound`, `RCSoundMT`, `CountStep`, `RCBalanced`, `DeletionClosure`,
  `Reachable`, `FrameOK`, and the argument lists (`Own`, `BorrowedLive`,
  `BorrowedArg`, `ownedRefs`, `resultRef`);
- the other threads' count moves (`Interference.lean`): `RelyCount` and
  `RelyCountStrict`, and where they differ;
- the empty heap (`Heap.lean`), at which kim-em/lean-c-ffi-proofs reads a
  scalar spec;
- the value domain of an object instance (`LeanRepr.Dom`).
-/

namespace LeanObjectModelTests.TrustSpecs

open LeanObjectModel RCChecks

/-! ## The RC discipline

`H₀`: an object `0x40` with one field `0x80`, and `0x80` with no
fields; `0x40` single-threaded at 1, `0x80` at 2 (the field's reference
and one held outside). `H₁`: the drop of `0x40`'s one reference, which
frees it and lowers `0x80` to 1. `H₂`: the same free, with `0x80`'s
count left at 2. -/

def oA : Obj := (⟨1, 24, 1, 0⟩, .ctor [0x80] [])
def oB (rc : Int) : Obj := (⟨rc, 16, 0, 0⟩, .ctor [] [])

def l₀ : List (Nat × Obj) := [(0x40, oA), (0x80, oB 2)]
def l₁ : List (Nat × Obj) := [(0x80, oB 1)]
def l₂ : List (Nat × Obj) := [(0x80, oB 2)]
def H₀ : LeanHeap := LeanHeap.ofList l₀
def H₁ : LeanHeap := LeanHeap.ofList l₁
def H₂ : LeanHeap := LeanHeap.ofList l₂

theorem refs_oA : oA.2.refs = [0x80] := by decide
theorem refs_oB (rc : Int) : (oB rc).2.refs = [] := rfl

/-- `RCSound`'s bound at every address of `S`, as `rcSoundMTB` is
`RCSoundMT`'s. -/
def rcSoundB (H : LeanHeap) (S : List Nat) (ext : Nat → Nat) : Bool :=
  S.all fun a => match H a with
    | some o => match rcKind o.1.rc with
      | .st n => decide (edgesFrom H S a + ext a ≤ n)
      | _ => true
    | none => true

theorem rcSound_of_B {H : LeanHeap} {S : List Nat} {ext : Nat → Nat} (hS : Support H S)
    (h : rcSoundB H S ext = true) : RCSound H ext := by
  refine ⟨S, hS, fun a o n ha hn => ?_⟩
  have := List.all_eq_true.1 h a (hS.2 a (by simp [ha]))
  simpa [ha, hn] using this

/-- The references held outside the heap: one to each object. -/
def ext₀ (a : Nat) : Nat := if a = 0x40 ∨ a = 0x80 then 1 else 0

/-- The consumed reference: one to `0x40`. -/
def cons₀ (a : Nat) : Nat := if a = 0x40 then 1 else 0

theorem supp₀ : Support H₀ [0x40, 0x80] := support_ofList (l := l₀) (by decide)
theorem supp₁ : Support H₁ [0x80] := support_ofList (l := l₁) (by decide)
theorem supp₂ : Support H₂ [0x80] := support_ofList (l := l₂) (by decide)

/-- A support must list every object: `[0x40]` misses `0x80`. -/
theorem not_supp : ¬ Support H₀ [0x40] := fun h => by
  have := h.2 0x80 (by decide)
  simp at this

/-- `edgesFrom` counts the references from the objects of the support:
`0x40`'s field is the one reference to `0x80`, and none is to `0x40`. -/
theorem edges₀ : edgesFrom H₀ [0x40, 0x80] 0x80 = 1 ∧ edgesFrom H₀ [0x40, 0x80] 0x40 = 0 := by
  decide

/-- Whatever support is used, `0x80` has one reference in `H₀`. -/
theorem edges₀_any {S : List Nat} (hS : Support H₀ S) : edgesFrom H₀ S 0x80 = 1 := by
  rw [edgesFrom_support hS supp₀]; decide

/-- **`RCSound` accepts** `H₀` with one reference held outside to each
object: `0x80`'s count 2 is its field's reference and the outside one. -/
theorem rcSound₀ : RCSound H₀ ext₀ :=
  (rcSoundMT_of_B supp₀ (by decide)).toRCSound

/-- **`RCSound` rejects** a second outside reference to `0x80`, which its
count 2 does not cover. -/
theorem not_rcSound₀ : ¬ RCSound H₀ (fun a => if a = 0x80 then 2 else 0) := by
  rintro ⟨S, hS, h⟩
  have := h 0x80 (oB 2) 2 (by decide) (by decide)
  rw [edges₀_any hS] at this
  simp at this

/-- `0x80` multi-threaded, at `-1`. -/
def lm : List (Nat × Obj) := [(0x40, oA), (0x80, oB (-1))]
def Hm : LeanHeap := LeanHeap.ofList lm
theorem suppm : Support Hm [0x40, 0x80] := support_ofList (l := lm) (by decide)

theorem edgesm_any {S : List Nat} (hS : Support Hm S) : edgesFrom Hm S 0x80 = 1 := by
  rw [edgesFrom_support hS suppm]; decide

/-- **`RCSound` says nothing of a multi-threaded count**: `0x80` at `-1`
with one outside reference besides the field's is accepted, which
`RCSoundMT` rejects. -/
theorem rcSound_mt : RCSound Hm (fun a => if a = 0x80 then 1 else 0) :=
  rcSound_of_B suppm (by decide)

/-- **`RCSoundMT` rejects** it: a multi-threaded count of 1 covers the
field's reference (`rcSoundMT_mt`) or one held outside, but not their
sum. -/
theorem not_rcSoundMT_mt : ¬ RCSoundMT Hm (fun a => if a = 0x80 then 1 else 0) := by
  rintro ⟨S, hS, h⟩
  have := h 0x80 (oB (-1)) 1 (by decide) (by decide)
  rw [edgesm_any hS] at this
  simp at this

/-- **`RCSoundMT` accepts** the multi-threaded count of 1 covering the
field's reference alone. -/
theorem rcSoundMT_mt : RCSoundMT Hm (fun _ => 0) :=
  rcSoundMT_of_B suppm (by decide)

def ls : List (Nat × Obj) := [(0x40, oA), (0x80, oB Layout.rcSticky)]
def Hs : LeanHeap := LeanHeap.ofList ls
/-- **`RCSoundMT` exempts a frozen count**: `0x80` at `LEAN_RC_STICKY`,
with `2 ^ 31` references held outside, more than the count's magnitude
`2 ^ 31 - 2 ^ 28` (so no reading of it as a tracked count covers them). -/
theorem rcSoundMT_sticky : RCSoundMT Hs (fun a => if a = 0x80 then 2 ^ 31 else 0) :=
  rcSoundMT_of_B (support_ofList (l := ls) (by decide)) (by decide)

/-- **`CountStep`**: a tracked count moves exactly by the change, a
saturated one may absorb it, a persistent one never moves, and a
persistent count does not become a tracked one. -/
theorem countStep_cases :
    CountStep (.st 2) (.st 1) (-1) ∧ ¬ CountStep (.st 2) (.st 2) (-1) ∧
      CountStep (.mt 3) (.mt 2) (-1) ∧ ¬ CountStep (.mt 3) (.mt 3) (-1) ∧
      CountStep (.st 5) .stuckSt 1 ∧ CountStep (.mt 3) .mtStickyDrop 1 ∧
      CountStep .persistent .persistent 1 ∧ ¬ CountStep .persistent (.st 1) 1 ∧
      ¬ CountStep (.st 1) (.mt 1) 0 := by
  decide

/-- **`RCBalanced` accepts the drop** `H₀ → H₁` consuming one reference to
`0x40`: `0x40` is freed at a count equal to its references plus the
consumed one, and `0x80`'s count falls with its field reference. -/
theorem rcBalanced_drop : RCBalanced H₀ H₁ cons₀ (fun _ => 0) :=
  rcBalanced_of_B (F := [0x40]) supp₀ supp₁ (by decide)

/-- **`RCBalanced` rejects the free that keeps `0x80`'s count** (`H₂`):
the reference from the freed `0x40` is gone, and the count must follow. -/
theorem not_rcBalanced_keep :
    ¬ RCBalanced H₀ H₂ cons₀ (fun _ => 0) := by
  rintro ⟨S, S', hS, hS', h, -, -⟩
  have := (h 0x80 (oB 2) (oB 2) (by decide) (by decide)).2.2
  rw [edges₀_any hS, edgesFrom_support hS' supp₂] at this
  revert this; decide

/-- `0x40` at count 1, its one reference its own field: a cycle nothing
outside refers to. -/
def oS : Obj := (⟨1, 24, 1, 0⟩, .ctor [0x40] [])
def lS₀ : List (Nat × Obj) := [(0x40, oS)]
def HS₀ : LeanHeap := LeanHeap.ofList lS₀
def HS₁ : LeanHeap := LeanHeap.ofList []
theorem suppS₀ : Support HS₀ [0x40] := support_ofList (l := lS₀) (by decide)

/-- **`RCBalanced` rejects a free outside the deletion closure**: with
nothing consumed, the free of the self-referring `0x40` is refused,
though its count 1 is its references (its own field's) plus the consumed
ones (none), so only `DeletionClosure` excludes it. -/
theorem not_rcBalanced_unconsumed :
    (rcKind oS.1.rc).logical = some (edgesFrom HS₀ [0x40] 0x40 + 0) ∧
      ¬ RCBalanced HS₀ HS₁ (fun _ => 0) (fun _ => 0) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨S, S', hS, hS', -, h, -⟩
  have hc := (h 0x40 oS (by decide) (by decide)).1
  have key : ∀ a, DeletionClosure HS₀ (fun _ => 0) a → False := by
    intro a h
    induction h with
    | root h => exact absurd h (by decide)
    | child _ _ _ ih => exact ih
  exact key _ hc

/-- `H₀` with `0x40` at count 2: a reference besides the consumed one. -/
def lc : List (Nat × Obj) := [(0x40, (⟨2, 24, 1, 0⟩, .ctor [0x80] [])), (0x80, oB 2)]
def Hc : LeanHeap := LeanHeap.ofList lc
theorem suppc : Support Hc [0x40, 0x80] := support_ofList (l := lc) (by decide)

/-- **`RCBalanced` rejects a free at a count above its references**: the
consumed reference to `0x40` puts it in the deletion closure, but its
count 2 is not its references (none) plus the one consumed, so the
other reference it counts forbids the free. -/
theorem not_rcBalanced_count : DeletionClosure Hc cons₀ 0x40 ∧
    ¬ RCBalanced Hc H₁ cons₀ (fun _ => 0) := by
  refine ⟨.root (by decide), ?_⟩
  rintro ⟨S, S', hS, hS', -, h, -⟩
  have := (h 0x40 (⟨2, 24, 1, 0⟩, .ctor [0x80] []) (by decide) (by decide)).2.1
  rw [edgesFrom_support hS suppc] at this
  revert this; decide

/-- A third object, out of `0x40`'s reach, and two steps: the drop of
`0x40` alone (`H₄`), and the drop with `0xC0`'s count changed too
(`H₅`). -/
def H₃ : LeanHeap := LeanHeap.ofList [(0x40, oA), (0x80, oB 2), (0xC0, oB 1)]
def H₄ : LeanHeap := LeanHeap.ofList [(0x80, oB 1), (0xC0, oB 1)]
def H₅ : LeanHeap := LeanHeap.ofList [(0x80, oB 1), (0xC0, oB 2)]

theorem reach₃ {a : Nat} (h : Reachable H₃ (· = 0x40) a) : a = 0x40 ∨ a = 0x80 := by
  induction h with
  | root h => exact .inl h
  | @edge a b o _ ho hb ih =>
    refine .inr ?_
    rcases ih with rfl | rfl
    · rw [show H₃ 0x40 = some oA from rfl] at ho; cases ho
      rw [refs_oA] at hb; exact List.mem_singleton.mp hb
    · rw [show H₃ 0x80 = some (oB 2) from rfl] at ho; cases ho
      rw [refs_oB] at hb; cases hb

/-- What a reference from `0x40` or `0x80` in `H₃` reaches is `0x80`. -/
theorem step₃ {b c : Nat} {o : Obj} (hb : b = 0x40 ∨ b = 0x80) (ho : H₃ b = some o)
    (hc : c ∈ o.2.refs) : c = 0x80 := by
  rcases hb with rfl | rfl
  · rw [show H₃ 0x40 = some oA from rfl] at ho; cases ho
    rw [refs_oA] at hc; exact List.mem_singleton.mp hc
  · rw [show H₃ 0x80 = some (oB 2) from rfl] at ho; cases ho
    rw [refs_oB] at hc; cases hc

/-- **`Reachable`** follows the field, and does not reach `0xC0`, live in
`H₃` but with no path to it from `0x40`. -/
theorem reachable_cases : Reachable H₃ (· = 0x40) 0x80 ∧ H₃ 0xC0 = some (oB 1) ∧
    ¬ Reachable H₃ (· = 0x40) 0xC0 :=
  ⟨.edge (.root rfl) (show H₃ 0x40 = some oA from rfl)
      (by rw [refs_oA]; exact List.mem_singleton_self _),
    rfl, fun h => by rcases reach₃ h with h | h <;> simp at h⟩

/-- **`DeletionClosure`**: the consumed reference to `0x40` reaches `0x80`
through `0x40`'s field, and not `0xC0`, live in `H₃` but out of reach. -/
theorem closure_cases : DeletionClosure H₃ cons₀ 0x80 ∧ H₃ 0xC0 = some (oB 1) ∧
    ¬ DeletionClosure H₃ cons₀ 0xC0 := by
  refine ⟨.child (.root (by decide)) (show H₃ 0x40 = some oA from rfl)
    (by rw [refs_oA]; exact List.mem_singleton_self _), rfl, fun h => ?_⟩
  have key : ∀ a, DeletionClosure H₃ cons₀ a → a = 0x40 ∨ a = 0x80 := by
    intro a h
    induction h with
    | @root a h =>
      left
      by_cases e : a = 0x40
      · exact e
      · simp [cons₀, e] at h
    | child _ ho hb ih => exact .inr (step₃ ih ho hb)
  rcases key _ h with h | h <;> simp at h

/-- Off the three objects, the three heaps hold nothing. -/
theorem off₃ {a : Nat} (h1 : a ≠ 0x40) (h2 : a ≠ 0x80) (h3 : a ≠ 0xC0) :
    H₃ a = none ∧ H₄ a = none := by
  have e1 : (a == 0x40) = false := by simpa using h1
  have e2 : (a == 0x80) = false := by simpa using h2
  have e3 : (a == 0xC0) = false := by simpa using h3
  simp only [H₃, H₄, LeanHeap.ofList, List.lookup, e1, e2, e3, and_self]

/-- **`FrameOK` accepts** the drop of `0x40`, which changes only what
`0x40` reaches and leaves `0xC0` as it was. -/
theorem frameOK_drop : FrameOK H₃ H₄ (Reachable H₃ (· = 0x40)) := by
  intro a ha
  left
  by_cases h1 : a = 0x40
  · exact absurd (.root h1) ha
  · by_cases h2 : a = 0x80
    · subst h2
      exact absurd (.edge (.root rfl) (show H₃ 0x40 = some oA from rfl)
        (by rw [refs_oA]; exact List.mem_singleton_self _)) ha
    · by_cases h3 : a = 0xC0
      · subst h3; rfl
      · rw [(off₃ h1 h2 h3).1, (off₃ h1 h2 h3).2]

/-- **`FrameOK` rejects** a step that also changes `0xC0`'s count, out of
`0x40`'s reach and not freed. -/
theorem not_frameOK_other : ¬ FrameOK H₃ H₅ (Reachable H₃ (· = 0x40)) := by
  intro h
  have hr : ¬ Reachable H₃ (· = 0x40) 0xC0 := fun hr => by
    rcases reach₃ hr with h | h <;> simp at h
  rcases h 0xC0 hr with e | e <;> revert e <;> decide

/-! ## The argument lists

A call `f(owned 0x40, borrowed 0x80, scalar 3)`. -/

def own₀ : List Own := [.owned, .borrowed, .scalar]
def args₀ : List AbiVal := [.obj 0x40, .obj 0x80, .u8 3]

/-- **`ownedRefs`** counts the owned object arguments; **`BorrowedArg`**
names the borrowed ones only. -/
theorem args_cases :
    ownedRefs own₀ args₀ 0x40 = 1 ∧ ownedRefs own₀ args₀ 0x80 = 0 ∧
      ownedRefs [.owned, .owned] [.obj 0x40, .obj 0x40] 0x40 = 2 ∧
      BorrowedArg own₀ args₀ 0x80 ∧ ¬ BorrowedArg own₀ args₀ 0x40 := by
  decide

/-- **`BorrowedLive`** accepts a borrowed argument live in the heap or a
tagged scalar, and rejects one with no object. -/
theorem borrowedLive_cases :
    BorrowedLive H₀ own₀ args₀ ∧ BorrowedLive H₀ [.borrowed] [.obj (box 7)] ∧
      ¬ BorrowedLive H₀ [.borrowed] [.obj 0xC0] := by
  refine ⟨borrowedLive_of_B (by decide), borrowedLive_of_B (by decide), fun h => ?_⟩
  have hn : H₀ 0xC0 = none := rfl
  rcases h (.borrowed, .obj 0xC0) (by decide) rfl 0xC0 rfl with h | h
  · exact absurd h (by decide)
  · simp [LeanHeap.Live, hn] at h

/-- **`resultRef`**: an owned object result is one reference produced; a
borrowed result, a scalar result or none produce none. -/
theorem resultRef_cases :
    resultRef .owned (some (.obj 0x40)) 0x40 = 1 ∧ resultRef .owned (some (.obj 0x40)) 0x80 = 0 ∧
      resultRef .borrowed (some (.obj 0x40)) 0x40 = 0 ∧ resultRef .owned none 0x40 = 0 ∧
      resultRef .owned (some (.u8 3)) 0x40 = 0 := by
  decide

/-! ## The other threads' count moves

`RelyCount held rc rc'` (`Interference.lean`): how another thread may
move a protected object's count while the call holds `held` references
to it. -/

/-- **`RelyCount`**: another thread's increment and its drop of its own
reference are allowed in the multi-threaded range; a drop below the
call's references, a move out of the range and any change of a
single-threaded or persistent count are not. The moves out of the range
with no reference held (to `0`, and down to `LEAN_RC_STUCK_ST`) are
rejected by the range alone. -/
theorem relyCount_cases :
    RelyCount 1 (-3) (-4) ∧ RelyCount 1 (-3) (-2) ∧ ¬ RelyCount 3 (-3) (-2) ∧
      ¬ RelyCount 1 (-3) 1 ∧ ¬ RelyCount 1 (-3) 0 ∧ ¬ RelyCount 0 (-3) 0 ∧
      ¬ RelyCount 0 (-3) Layout.rcStuckSt ∧ RelyCount 0 (-3) (Layout.rcStuckSt + 1) ∧
      ¬ RelyCount 0 2 1 ∧ ¬ RelyCount 0 0 (-1) ∧ RelyCount 0 2 2 := by
  simp [RelyCount, Layout.rcStuckSt, Layout.rcIncMax, Layout.intMin, Layout.rcStickyDrop]

/-- **`RelyCountStrict` asks more**: in the sticky-drop band `RelyCount`
lets the count fall short of the call's references (it stays at or below
`LEAN_RC_STICKY_DROP`, so is never freed), `RelyCountStrict` does not. -/
theorem relyCount_strict :
    let held := (-(Layout.rcStickyDrop - 1)).toNat
    RelyCount held (Layout.rcStickyDrop - 1) Layout.rcStickyDrop ∧
      ¬ RelyCountStrict held (Layout.rcStickyDrop - 1) Layout.rcStickyDrop ∧
      RelyCountStrict 1 (-3) (-4) ∧ ¬ RelyCountStrict 3 (-3) (-2) := by
  simp [RelyCount, RelyCountStrict, Layout.rcStickyDrop, Layout.rcStuckSt, Layout.rcIncMax,
    Layout.intMin]

/-! ## The empty heap

kim-em/lean-c-ffi-proofs reads a scalar spec at `LeanHeap.empty`: it has
no object, and a scalar's `repr` there is its `repr` at any heap. -/

theorem empty_none (a : Nat) : LeanHeap.empty a = none := rfl

theorem empty_ofList : LeanHeap.ofList [] = LeanHeap.empty := rfl

theorem empty_repr (H : LeanHeap) (v : AbiVal) :
    LeanRepr.repr LeanHeap.empty (7 : UInt64) v ↔ LeanRepr.repr H (7 : UInt64) v :=
  heapIndep_uint64 _ _ _ _

theorem empty_repr_cases :
    LeanRepr.repr LeanHeap.empty (7 : UInt64) (.u64 7) ∧
      ¬ LeanRepr.repr LeanHeap.empty (7 : UInt64) (.u64 8) ∧
      ¬ LeanRepr.repr LeanHeap.empty (7 : UInt64) (.obj (box 7)) := by
  decide

/-! ## The value domain

An object instance's domain (`LeanRepr.Dom`, from `LeanRepr.ofBoxedR`) is
its `extra` condition and representability in some encoded heap: a big
`Nat` is in it, and so represented (`LeanRepr.nonvacuous`). -/

theorem dom_big : LeanRepr.Dom (2 ^ 64 : Nat) := nat_dom _ (by decide)

theorem dom_big_repr :
    ∃ H rd v, Encodes .flat H rd ∧ LeanRepr.repr H (2 ^ 64 : Nat) v :=
  LeanRepr.nonvacuous dom_big

end LeanObjectModelTests.TrustSpecs
