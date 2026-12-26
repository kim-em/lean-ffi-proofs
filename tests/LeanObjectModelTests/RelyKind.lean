/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallLift

/-!
# The kind-keeping rely step (ASSUMED-KIND)

Non-vacuity and strictness of `OtherStepPK` (`GState.KindKept`,
RelyKind.lean), on one exclusive object another thread holds:

- `Retag`: an assumed step (`EnvStepP.assumed`) retags an exclusive
  24-byte constructor from tag 0 to tag 1, its fields kept, as
  `lean_ctor_set_tag` does on reuse. It is an `OtherStep` step
  (`retag_other`) that keeps kinds, so an `OtherStepK` step (`retag_pk`).
- `ToTask`: an assumed step turns the same constructor into a completed
  task of the same size and count. It is an `OtherStep` step
  (`toTask_other`) but no `OtherStepPK` step, at any run index
  (`toTask_not_pk`).
- `TaskValue`: an assumed step replaces a completed task's result. It is
  an `OtherStep` step (`value_other`) but no `OtherStepPK` step
  (`value_not_pk`). A null result set once is kept
  (`null_set_kept`, at the object: a null task slot is a reference to
  address 0, and the fixtures' check, `HeapListOK`, asks every reference
  live).
- `Malformed`: an update's rewrite (`UpdateAct.rewrite`) of a malformed
  array at tag 0 to a well-formed one at `Layout.tagArray`, the case
  `EnvStepP.kindKept_or_assumed_or_malformed` leaves: the rewrite is an
  update act (`retag_act`) not keeping the kind (`retag_not_kept`), from an
  object not well formed (`not_wf`).
- `Clauses`: the other clauses, each in isolation where it can be: a
  change the runtime does not make in place rejected, one it makes kept.
-/

namespace LeanObjectModelTests.RelyKind

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLift (disc_of single_heap)

private abbrev A : AddrProfile := .aarch64_va48

def hf : Nat → Nat := fun _ => 0

abbrev Q : Nat → Prop := fun _ => False

/-- Another thread holds the object's one reference. -/
def hl : List (Nat × Nat) := [(0x40, 1)]

/-- A 24-byte constructor at tag 0: no object fields, 16 scalar bytes. -/
def C₀ : Obj := (⟨1, 24, 0, 0⟩, .ctor [] (List.replicate 16 0))

/-- The one-object fixtures: the object at `0x40` in a 24-byte block,
before and after another thread's assumed step. -/
structure Fixture where
  o₀ : Obj
  o₁ : Obj

namespace Fixture

variable (F : Fixture)

def l₀ : List (Nat × Obj) := [(0x40, F.o₀)]
def l₁ : List (Nat × Obj) := [(0x40, F.o₁)]
def V₀ : AllocView := ⟨.ofList F.l₀, [], [(0x40, 24)]⟩
def V₁ : AllocView := ⟨.ofList F.l₁, [], [(0x40, 24)]⟩
def g₀ : GState := ⟨F.V₀, readerOf F.l₀, heldOf hl, [], [], [], [], [], [], []⟩
def g₁ : GState := ⟨F.V₁, readerOf F.l₁, heldOf hl, [], [], [], [], [], [], []⟩
def t₀ : RunState := ⟨F.g₀, fun _ => 0, fun _ => False, fun _ => False, none⟩
def t₁ : RunState := ⟨F.g₁, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem none₀ {x : Nat} (e : x ≠ 0x40) : F.g₀.V.heap x = none := by
  simp [g₀, V₀, l₀, LeanHeap.ofList, List.lookup, beq_false_of_ne e]

theorem none₁ {x : Nat} (e : x ≠ 0x40) : F.g₁.V.heap x = none := by
  simp [g₁, V₁, l₁, LeanHeap.ofList, List.lookup, beq_false_of_ne e]

theorem heap_ne {x : Nat} (h : F.g₁.V.heap x ≠ F.g₀.V.heap x) : x = 0x40 :=
  Classical.byContradiction fun e => h (by rw [F.none₀ e, F.none₁ e])

theorem changed {x : Nat} (hx : F.g₀.Changed F.g₁ x) : x = 0x40 :=
  Classical.byContradiction fun e => by
    rcases hx with h | hb
    · exact h (by rw [F.none₀ e, F.none₁ e])
    · have := hb.present
      rw [F.none₀ e] at this; cases this

/-- **The one-object rewrite is another thread's assumed step**, given
the fixture's checks: both heaps encoded and counted, the object after
it laid out in its block, no reference in either, the count kept. -/
theorem step (ok₀ : HeapListOK A F.l₀) (ok₁ : HeapListOK A F.l₁)
    (wf₁ : F.V₁.WF A (readerOf F.l₁))
    (gc₀ : GlobalCount F.g₀.V.heap (heldOf hl) [] [])
    (gc₁ : GlobalCount F.g₁.V.heap (heldOf hl) [] [])
    (hrc₀ : F.o₀.1.rc = 1) (hrc : F.o₁.1.rc = F.o₀.1.rc)
    (hr₁ : F.o₁.2.refs = []) :
    OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) F.t₀ F.t₁ := by
  have _ := ok₀
  have _ := ok₁
  have hstep : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) F.g₀ F.g₁ := by
    refine .assumed (own := heldOf hl) (fun _ => Nat.le_refl _) (fun x hx => .inr ?_)
      (funext fun q => by show heldOf hl q = heldOf hl q + 0 - 0; omega) (fun _ => Nat.zero_le _)
      (fun _ => ⟨gc₁, fun _ h => by cases h⟩) rfl rfl rfl (fun x o' h h' => ?_) (fun x o h => ?_)
      rfl rfl (fun x o o' h h' => ?_) (fun x o' h h' => ?_) (fun _ _ _ => wf₁.laid.laidOff)
      (fun _ h => by cases h) rfl rfl rfl rfl
    · obtain rfl := F.heap_ne hx
      exact gc₀.exclusive (fun _ => Nat.le_refl _) (by simp [heldOf, hl])
        (StaleOnly.nil _) (o := F.o₀) (by simp [g₀, V₀, l₀, LeanHeap.ofList]) (by rw [hrc₀])
    · obtain ⟨rfl, -⟩ := single_heap h'
      exact absurd h (by simp [g₀, V₀, l₀, LeanHeap.ofList])
    · obtain ⟨rfl, -⟩ := single_heap h
      exact ⟨F.o₁, by simp [g₁, V₁, l₁, LeanHeap.ofList]⟩
    · obtain ⟨rfl, rfl⟩ := single_heap h
      obtain ⟨-, rfl⟩ := single_heap (show LeanHeap.ofList F.l₁ 0x40 = some o' from h')
      exact hrc
    · obtain ⟨rfl, -⟩ := single_heap h'
      exact absurd h (by simp [g₀, V₀, l₀, LeanHeap.ofList])
  refine ⟨hstep, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun _ _ _ _ _ => rfl, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
    OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show 0 + 0 + 0 + 0 ≤ heldOf hl q; omega
  · show 0 + 0 + 0 + 0 ≤ heldOf hl q; omega
  · rcases hx with hx | hx
    · obtain rfl := F.changed hx
      exact .inr (.inl (.root (.inl (show 0 + 0 < heldOf hl 0x40 by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · obtain ⟨rfl, rfl⟩ := single_heap hx
    rw [hr₁] at hy
    exact absurd hy (Nat.not_lt_zero _)
  · obtain ⟨rfl, rfl⟩ := single_heap ho'
    rw [hr₁] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- No kind-keeping step, at any run index, when the rewrite does not
keep the object's kind. -/
theorem not_pk (hk : ¬ F.o₀.KindKept F.o₁) {P : Nat → Prop} {c p : Nat → Nat} :
    ¬ OtherStepPK A [] Q P hf c p F.t₀ F.t₁ := fun h =>
  hk (h.kinds 0x40 F.o₀ F.o₁ (by simp [t₀, g₀, V₀, l₀, LeanHeap.ofList])
    (by simp [t₁, g₁, V₁, l₁, LeanHeap.ofList]))

/-- A kind-keeping step when the rewrite keeps the object's kind. -/
theorem pk (h : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) F.t₀ F.t₁) (hk : F.o₀.KindKept F.o₁) :
    OtherStepK A [] Q hf (fun _ => 0) (fun _ => 0) F.t₀ F.t₁ :=
  ⟨h, fun x o o' ho ho' => by
    obtain ⟨rfl, rfl⟩ := single_heap (show LeanHeap.ofList [(0x40, F.o₀)] x = some o from ho)
    obtain ⟨-, rfl⟩ := single_heap (show LeanHeap.ofList [(0x40, F.o₁)] 0x40 = some o' from ho')
    exact hk⟩

end Fixture

/-! ## A constructor retagged in place -/

namespace Retag

/-- The constructor at tag 1, its fields kept. -/
def C₁ : Obj := (⟨1, 24, 0, 1⟩, .ctor [] (List.replicate 16 0))

def F : Fixture := ⟨C₀, C₁⟩

theorem ok₀ : HeapListOK A F.l₀ := by decide
theorem ok₁ : HeapListOK A F.l₁ := by decide

theorem wf₁ : F.V₁.WF A (readerOf F.l₁) := by
  refine ⟨encodes_readerOf (by simp [Fixture.l₁]) ok₁, List.nodup_nil, (fun _ h => nomatch h),
    by simp [Fixture.V₁], fun b hb => ?_, ok₁.readerOf_within⟩
  simp only [Fixture.V₁, List.mem_singleton] at hb; subst hb
  exact ⟨⟨C₁, by simp [Fixture.V₁, Fixture.l₁, F, LeanHeap.ofList], by decide⟩,
    fun c oc hc hne => absurd (single_heap hc).1 hne, (fun _ h => nomatch h), by decide⟩

theorem retag_other : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) F.t₀ F.t₁ :=
  F.step ok₀ ok₁ wf₁
    (globalCount_of_check (l := F.l₀) (hl := hl) (L := []) (D := []) (by decide))
    (globalCount_of_check (l := F.l₁) (hl := hl) (L := []) (D := []) (by decide))
    rfl rfl rfl

/-- The retag keeps the kind: a constructor retagged within the
constructor tags, its layout kept. -/
theorem retag_kept : C₀.KindKept C₁ := ⟨⟨rfl, rfl⟩, rfl, .inr ⟨rfl, by decide⟩, .inl rfl⟩

/-- **The retag is a kind-keeping step.** -/
theorem retag_pk : OtherStepK A [] Q hf (fun _ => 0) (fun _ => 0) F.t₀ F.t₁ :=
  F.pk retag_other retag_kept

end Retag

/-! ## A constructor turned into a task -/

namespace ToTask

/-- A completed task of the constructor's size, its result a boxed scalar. -/
def T : Obj := (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [1])

def F : Fixture := ⟨C₀, T⟩

theorem ok₀ : HeapListOK A F.l₀ := by decide
theorem ok₁ : HeapListOK A F.l₁ := by decide

theorem wf₁ : F.V₁.WF A (readerOf F.l₁) := by
  refine ⟨encodes_readerOf (by simp [Fixture.l₁]) ok₁, List.nodup_nil, (fun _ h => nomatch h),
    by simp [Fixture.V₁], fun b hb => ?_, ok₁.readerOf_within⟩
  simp only [Fixture.V₁, List.mem_singleton] at hb; subst hb
  exact ⟨⟨T, by simp [Fixture.V₁, Fixture.l₁, F, LeanHeap.ofList], by decide⟩,
    fun c oc hc hne => absurd (single_heap hc).1 hne, (fun _ h => nomatch h), by decide⟩

/-- **The merged rely admits it**: an assumed step, another thread's. -/
theorem toTask_other : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) F.t₀ F.t₁ :=
  F.step ok₀ ok₁ wf₁
    (globalCount_of_check (l := F.l₀) (hl := hl) (L := []) (D := []) (by decide))
    (globalCount_of_check (l := F.l₁) (hl := hl) (L := []) (D := []) (by decide))
    rfl rfl (by decide)

theorem toTask_not_kept : ¬ C₀.KindKept T := fun h => h.1

/-- **No kind-keeping step**, at any run index. -/
theorem toTask_not_pk {P : Nat → Prop} {c p : Nat → Nat} : ¬ OtherStepPK A [] Q P hf c p F.t₀ F.t₁ :=
  F.not_pk toTask_not_kept

end ToTask

/-! ## A completed task's result replaced -/

namespace TaskValue

def T₀ : Obj := (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [3])
def T₁ : Obj := (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [5])

def F : Fixture := ⟨T₀, T₁⟩

theorem ok₀ : HeapListOK A F.l₀ := by decide
theorem ok₁ : HeapListOK A F.l₁ := by decide

theorem wf₁ : F.V₁.WF A (readerOf F.l₁) := by
  refine ⟨encodes_readerOf (by simp [Fixture.l₁]) ok₁, List.nodup_nil, (fun _ h => nomatch h),
    by simp [Fixture.V₁], fun b hb => ?_, ok₁.readerOf_within⟩
  simp only [Fixture.V₁, List.mem_singleton] at hb; subst hb
  exact ⟨⟨T₁, by simp [Fixture.V₁, Fixture.l₁, F, LeanHeap.ofList], by decide⟩,
    fun c oc hc hne => absurd (single_heap hc).1 hne, (fun _ h => nomatch h), by decide⟩

theorem value_other : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) F.t₀ F.t₁ :=
  F.step ok₀ ok₁ wf₁
    (globalCount_of_check (l := F.l₀) (hl := hl) (L := []) (D := []) (by decide))
    (globalCount_of_check (l := F.l₁) (hl := hl) (L := []) (D := []) (by decide))
    rfl rfl (by decide)

/-- A result other than null and the placeholder `lean_box(0)` changed
is no task's lifecycle. -/
theorem value_not_kept : ¬ T₀.KindKept T₁ := fun ⟨⟨_, h⟩, _⟩ => by
  rcases h with h | ⟨h | h, -⟩ <;> revert h <;> decide

theorem value_not_pk {P : Nat → Prop} {c p : Nat → Nat} : ¬ OtherStepPK A [] Q P hf c p F.t₀ F.t₁ :=
  F.not_pk value_not_kept

/-- **A null result set once is kept** (`resolve_core`). -/
theorem null_set_kept :
    Obj.KindKept (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [0])
      (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [5]) :=
  ⟨⟨rfl, .inr ⟨.inl rfl, 5, by decide, rfl⟩⟩, rfl, .inl rfl, .inl rfl⟩

/-- **The placeholder `lean_box(0)` filled is kept** (`lean_runtime_deep_copy`).
The clause reads the word, not its provenance: a genuine `lean_box(0)`
result is replaced the same way. -/
theorem placeholder_kept :
    Obj.KindKept (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [1])
      (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [5]) :=
  ⟨⟨rfl, .inr ⟨.inr rfl, 5, by decide, rfl⟩⟩, rfl, .inl rfl, .inl rfl⟩

/-- A result set, then set again, is not. -/
theorem reset_not_kept :
    ¬ Obj.KindKept (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [5])
      (⟨1, 24, 0, Layout.tagTask⟩, .sealed .task 24 [0]) := fun ⟨⟨_, h⟩, _⟩ => by
  rcases h with h | ⟨h | h, -⟩ <;> simp at h

end TaskValue

/-! ## An update's rewrite of a malformed object -/

namespace Malformed

/-- An array at tag 0: not well formed. -/
def M₀ : Obj := (⟨1, 0, 0, 0⟩, .array 0 [])

/-- The same array at `Layout.tagArray`: well formed. -/
def M₁ : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 0 [])

theorem not_wf : ¬ M₀.WF := by decide

theorem wf₁ : M₁.WF := by decide

/-- **An update's rewrite admits the retag**: in place (`InPlace`), the
count and extent kept, well formed after. -/
theorem retag_act :
    UpdateAct M₀ M₁ (fun q => M₁.2.refs.count q - M₀.2.refs.count q)
      (fun q => M₀.2.refs.count q - M₁.2.refs.count q) :=
  .rewrite ⟨rfl, .inl rfl⟩ rfl rfl wf₁ fun _ _ _ _ _ _ h => nomatch h

/-- **It does not keep the kind**: a non-constructor's tag changed. -/
theorem retag_not_kept : ¬ M₀.KindKept M₁ := fun ⟨_, _, ht, _⟩ => by
  rcases ht with ht | ⟨ht, -⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)

end Malformed

/-! ## The other clauses -/

namespace Clauses

/-- An array's capacity changed: no. Its contents within it: yes. -/
example : ¬ Obj.KindKept (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [])
    (⟨1, 0, 0, Layout.tagArray⟩, .array 4 []) := fun h => by
  have h1 : (4 : Nat) = 2 := h.1
  omega

example : Obj.KindKept (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [])
    (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [3, 5]) := ⟨rfl, rfl, .inl rfl, .inl rfl⟩

/-- A string's capacity changed: no. Its size and length within it: yes. -/
example : ¬ Obj.KindKept (⟨1, 0, 0, Layout.tagString⟩, .string 8 0 [])
    (⟨1, 0, 0, Layout.tagString⟩, .string 16 0 []) := fun h => by
  have h1 : (16 : Nat) = 8 := h.1
  omega

example : Obj.KindKept (⟨1, 0, 0, Layout.tagString⟩, .string 8 0 [])
    (⟨1, 0, 0, Layout.tagString⟩, .string 8 1 [65]) := ⟨rfl, rfl, .inl rfl, .inl rfl⟩

/-- The linearity mark set: yes. Another change of `m_other`: no. -/
example : Obj.KindKept (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [])
    (⟨1, 0, 0x80, Layout.tagArray⟩, .array 2 []) :=
  ⟨rfl, rfl, .inl rfl, .inr ⟨rfl, .inr ⟨by decide, rfl⟩⟩⟩

example : ¬ Obj.KindKept (⟨1, 0, 1, Layout.tagScalarArray⟩, .sarray 2 [])
    (⟨1, 0, 2, Layout.tagScalarArray⟩, .sarray 2 []) := fun ⟨_, _, _, ho⟩ => by
  rcases ho with ho | ⟨-, ho | ⟨-, ho⟩⟩ <;> simp [Layout.linearMarkMask] at ho

/-- A closure's arity, function or fixed-argument count changed: no. Its
fixed arguments' values: yes. -/
example : ¬ Obj.KindKept (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 3 [1])
    (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 4 [1]) := fun h => absurd h.1.2.1 (by decide)

example : ¬ ObjBody.KindKept (.closure 0x1000 3 [1]) (.closure 0x2000 3 [1]) := fun h =>
  absurd h.1 (by decide)

example : ¬ ObjBody.KindKept (.closure 0x1000 3 [1]) (.closure 0x1000 3 [1, 5]) := fun h =>
  absurd h.2.2 (by decide)

example : Obj.KindKept (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 3 [1])
    (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 3 [5]) := ⟨⟨rfl, rfl, rfl⟩, rfl, .inl rfl, .inl rfl⟩

/-- A constructor's field count changed, its scalars kept: no. Its scalar
size changed, its fields kept: no. -/
example : ¬ ObjBody.KindKept (.ctor [1] []) (.ctor [1, 3] []) := fun h => absurd h.1 (by decide)

example : ¬ ObjBody.KindKept (.ctor [1] [0]) (.ctor [1] [0, 0]) := fun h => absurd h.2 (by decide)

/-- A constructor's tag beyond the constructor tags: no. -/
example : ¬ Obj.KindKept C₀ (⟨1, 24, 0, 250⟩, .ctor [] (List.replicate 16 0)) := fun ⟨_, _, ht, _⟩ => by
  rcases ht with ht | ⟨-, ht⟩ <;> simp [C₀, Layout.maxCtorTag] at ht

/-- `m_cs_sz` changed: no. -/
example : ¬ Obj.KindKept C₀ (⟨1, 32, 0, 0⟩, .ctor [] (List.replicate 16 0)) := fun h =>
  absurd h.2.1 (by decide)

/-- A thunk forced, or its placeholder value filled: yes. A forced thunk's
value replaced, or reopened: no. -/
example : Obj.KindKept (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0x80])
    (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [3, 0]) :=
  ⟨⟨rfl, .force (by decide) (by decide)⟩, rfl, .inl rfl, .inl rfl⟩

example : Obj.KindKept (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [1, 0])
    (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [3, 0]) :=
  ⟨⟨rfl, .fill (by decide)⟩, rfl, .inl rfl, .inl rfl⟩

example : ¬ Obj.KindKept (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [3, 0])
    (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [5, 0]) := fun ⟨⟨_, h⟩, _⟩ => by
  cases h

example : ¬ Obj.KindKept (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [3, 0])
    (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0x80]) := fun ⟨⟨_, h⟩, _⟩ => by
  cases h

/-- A thunk's closure taken alone, or a claimed thunk's value set alone:
yes. -/
example : Obj.KindKept (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0x80])
    (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0]) :=
  ⟨⟨rfl, .claim (by decide)⟩, rfl, .inl rfl, .inl rfl⟩

example : Obj.KindKept (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0, 0])
    (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [3, 0]) :=
  ⟨⟨rfl, .value (by decide)⟩, rfl, .inl rfl, .inl rfl⟩

/-- A scalar array's capacity changed: no. -/
example : ¬ ObjBody.KindKept (.sarray 2 []) (.sarray 4 []) := fun h => by
  have h1 : (4 : Nat) = 2 := h
  omega

/-- An opaque body's size changed: no. An external object's references
changed: no. -/
example : ¬ ObjBody.KindKept (.sealed .ref 16 [0x80]) (.sealed .ref 24 [0x80]) := fun h =>
  absurd h.1 (by decide)

example : ¬ ObjBody.KindKept (.sealed .external 24 []) (.sealed .external 24 [0x80]) := fun h =>
  absurd h.2 (by decide)

/-- A ref's value changed, to null too: yes. -/
example : Obj.KindKept (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x80])
    (⟨1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0]) := ⟨⟨rfl, rfl⟩, rfl, .inl rfl, .inl rfl⟩

/-- A body's kind changed, the header aside: no (a ref to an external
object, a constructor to a task). -/
example : ¬ ObjBody.KindKept (.sealed .ref 16 [0]) (.sealed .external 16 []) := fun h => h

example : ¬ ObjBody.KindKept (.ctor [] (List.replicate 16 0)) (.sealed .task 24 [1]) := fun h => h

/-- A non-constructor retagged within the constructor tags: no (the
retag exception is a constructor's). -/
example : ¬ Obj.KindKept (⟨1, 0, 0, Layout.tagArray⟩, .array 0 []) (⟨1, 0, 0, 5⟩, .array 0 []) :=
  fun ⟨_, _, ht, _⟩ => by
    rcases ht with ht | ⟨hc, -⟩
    · exact absurd ht (by decide)
    · exact absurd hc (by decide)

/-- The linearity mark set on a closure: no (the mark is an array's, a
scalar array's or a string's). -/
example : ¬ Obj.KindKept (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 3 [1])
    (⟨1, 0, 0x80, Layout.tagClosure⟩, .closure 0x1000 3 [1]) := fun ⟨_, _, _, ho⟩ => by
  rcases ho with ho | ⟨hm, -⟩
  · exact absurd ho (by decide)
  · exact absurd hm (by decide)

end Clauses

end LeanObjectModelTests.RelyKind
