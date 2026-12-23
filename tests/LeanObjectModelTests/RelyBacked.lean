/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallLift
import LeanObjectModelTests.LentPublished
import LeanObjectModelTests.LiftP

/-!
# The backed rely step and the allocator-backing seed (ASSUMED-BACKING)

Non-vacuity and strictness of `OtherStepPB` (`GState.BackingKept`) and
of the seed `HeapBacked` (RelyBacked.lean):

- `Shrink`: another thread's assumed step (`EnvStepP.assumed`) shrinks
  an exclusive string inside its allocator block, a string of capacity 8
  (extent 40, its block's size) to one of capacity 1 (extent 33). It is an
  `OtherStep` from a state of the discipline (`shrink_other`,
  `disc₀`), both views well formed, but it does not keep backing
  (`shrink_not_backed`). It is therefore no `OtherStepPB` step at any
  run index (`shrink_not_pb`), and it carries no seed: the heap before is
  backed and the heap after is not (`backed₀`, `not_backed₁`).
  `BackingKept` is the strengthening of the merged rely step, and it is
  what carries `HeapBacked`.
- `Blockless`: a state of the discipline whose shared string has no
  allocator record (`AllocView.ofHeap`) is not `HeapBacked`
  (`blockless_not_backed`). The discipline does not give the seed, which
  is the client's premise at a run's entry.
- `Persistent`: a state of the discipline whose objects are all
  persistent (count 0) and without allocator records, `GetWindow`'s
  loaded module, is `HeapBacked` (`persistent_backed`). The seed asks
  nothing of an object at count 0.
- `Window`: another thread's opening of a get window
  (`LentPublished.Published.other`, an `OtherStepP` step at the run
  index) keeps backing (`open_pb`). It is therefore an `OtherStepPB`
  step and carries the seed.
- `Chain`: `LiftP`'s generic lift through the copies. `IRun.iLiftsR` at
  `R = OtherStepP` is `IRun.iLiftsP`'s result (`iLiftsR_otherStepP`),
  and at the backed rely step (`R = OtherStepPB`) it holds from the same
  premises (`lift_pb`).
-/

namespace LeanObjectModelTests.RelyBacked

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLift (disc_of single_heap)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Another thread's shrink of an exclusive string in its block -/

namespace Shrink

/-- A string of capacity 8, extent 40, its block's size. -/
def S₀ : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 8 0 [])

/-- The same string at capacity 1, extent 33, in the same block. -/
def S₁ : Obj := (⟨1, 0, 0, Layout.tagString⟩, .string 1 0 [])

def l₀ : List (Nat × Obj) := [(0x40, S₀)]

def l₁ : List (Nat × Obj) := [(0x40, S₁)]

/-- Another thread holds the string's one reference. -/
def hl : List (Nat × Nat) := [(0x40, 1)]

def hf : Nat → Nat := fun _ => 0

abbrev Q : Nat → Prop := fun _ => False

def V₀ : AllocView := ⟨.ofList l₀, [], [(0x40, 40)]⟩

def V₁ : AllocView := ⟨.ofList l₁, [], [(0x40, 40)]⟩

def g₀ : GState := ⟨V₀, readerOf l₀, heldOf hl, [], [], [], [], [], [], []⟩

def g₁ : GState := ⟨V₁, readerOf l₁, heldOf hl, [], [], [], [], [], [], []⟩

/-- The call holding nothing. -/
def t₀ : RunState := ⟨g₀, fun _ => 0, fun _ => False, fun _ => False⟩

def t₁ : RunState := ⟨g₁, fun _ => 0, fun _ => False, fun _ => False⟩

theorem ok₀ : HeapListOK A l₀ := by decide

theorem ok₁ : HeapListOK A l₁ := by decide

/-- Both views are well formed: the shrunk string fits its block. -/
theorem wf₀ : V₀.WF A (readerOf l₀) := by
  refine ⟨encodes_readerOf (by simp [l₀]) ok₀, List.nodup_nil, (fun _ h => nomatch h), by simp [V₀],
    fun b hb => ?_, ok₀.readerOf_within⟩
  simp only [V₀, List.mem_singleton] at hb; subst hb
  exact ⟨⟨S₀, by simp [V₀, l₀, LeanHeap.ofList], by decide⟩,
    fun c oc hc hne => absurd (single_heap hc).1 hne, (fun _ h => nomatch h), by decide⟩

theorem wf₁ : V₁.WF A (readerOf l₁) := by
  refine ⟨encodes_readerOf (by simp [l₁]) ok₁, List.nodup_nil, (fun _ h => nomatch h), by simp [V₁],
    fun b hb => ?_, ok₁.readerOf_within⟩
  simp only [V₁, List.mem_singleton] at hb; subst hb
  exact ⟨⟨S₁, by simp [V₁, l₁, LeanHeap.ofList], by decide⟩,
    fun c oc hc hne => absurd (single_heap hc).1 hne, (fun _ h => nomatch h), by decide⟩

theorem none₀ {x : Nat} (e : x ≠ 0x40) : g₀.V.heap x = none := by
  simp [g₀, V₀, l₀, LeanHeap.ofList, List.lookup, beq_false_of_ne e]

theorem none₁ {x : Nat} (e : x ≠ 0x40) : g₁.V.heap x = none := by
  simp [g₁, V₁, l₁, LeanHeap.ofList, List.lookup, beq_false_of_ne e]

theorem heap_ne {x : Nat} (h : g₁.V.heap x ≠ g₀.V.heap x) : x = 0x40 :=
  Classical.byContradiction fun e => h (by rw [none₀ e, none₁ e])

/-- The shrink changes the string alone. -/
theorem changed {x : Nat} (hx : g₀.Changed g₁ x) : x = 0x40 :=
  Classical.byContradiction fun e => by
    rcases hx with h | hb
    · exact h (by rw [none₀ e, none₁ e])
    · have := hb.present
      rw [none₀ e] at this; cases this

theorem gc₀ : GlobalCount g₀.V.heap (heldOf hl) [] [] :=
  globalCount_of_check (l := l₀) (hl := hl) (L := []) (D := []) (by decide)

theorem inv₁ : g₁.Inv :=
  ⟨globalCount_of_check (l := l₁) (hl := hl) (L := []) (D := []) (by decide), fun _ h => by cases h⟩

/-- Before the shrink, a state of the discipline. -/
theorem disc₀ : Discipline (fun _ => False) (fun _ => 0) t₀ :=
  disc_of ⟨gc₀, fun _ h => by cases h⟩ (fun _ => Nat.zero_le _) rfl rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- **The shrink is an assumed step**: the string, at count 1, the one
reference to it another thread's (`GlobalExclusive`, with that thread's
references as `own`), rewritten at a smaller capacity, its count and
block kept, the view after it laid out. -/
theorem shrink : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) g₀ g₁ := by
  refine .assumed (own := heldOf hl) (fun _ => Nat.le_refl _) (fun x hx => .inr ?_)
    (funext fun q => by show heldOf hl q = heldOf hl q + 0 - 0; omega) (fun _ => Nat.zero_le _)
    (fun _ => inv₁) rfl rfl rfl (fun x o' h h' => ?_) (fun x o h => ?_) rfl rfl
    (fun x o o' h h' => ?_) (fun x o' h h' => ?_) (fun _ _ _ => wf₁.laid.laidOff)
    (fun _ h => by cases h) rfl rfl rfl rfl
  · obtain rfl := heap_ne hx
    exact gc₀.exclusive (fun _ => Nat.le_refl _) (by decide) (StaleOnly.nil _) (o := S₀) rfl rfl
  · obtain ⟨rfl, -⟩ := single_heap h'
    exact absurd h (by simp [g₀, V₀, l₀, LeanHeap.ofList])
  · obtain ⟨rfl, -⟩ := single_heap h
    exact ⟨S₁, rfl⟩
  · obtain ⟨rfl, rfl⟩ := single_heap h
    obtain ⟨-, rfl⟩ := single_heap (show LeanHeap.ofList l₁ 0x40 = some o' from h')
    rfl
  · obtain ⟨rfl, -⟩ := single_heap h'
    exact absurd h (by simp [g₀, V₀, l₀, LeanHeap.ofList])

/-- **The shrink is another thread's step**: the call holds nothing, and
the string is reached through another thread's reference. -/
theorem shrink_other : OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) t₀ t₁ := by
  refine ⟨shrink, fun q => ?_, RunState.notPending_of_nil rfl rfl fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun _ _ _ _ _ => rfl, fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ h => by rcases h with h | h <;> cases h),
    OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl⟩
  · show 0 + 0 + 0 + 0 ≤ heldOf hl q; omega
  · show 0 + 0 + 0 + 0 ≤ heldOf hl q; omega
  · rcases hx with hx | hx
    · obtain rfl := changed hx
      exact .inr (.inl (.root (.inl (show 0 + 0 < heldOf hl 0x40 by decide))))
    · exact absurd hx (Nat.lt_irrefl 0)
  · obtain ⟨rfl, rfl⟩ := single_heap hx
    rw [show S₁.2.refs = [] from ObjBody.refs_string _ _ _] at hy
    exact absurd hy (Nat.not_lt_zero _)
  · obtain ⟨rfl, rfl⟩ := single_heap ho'
    rw [show S₁.2.refs = [] from ObjBody.refs_string _ _ _] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- **The shrink does not keep backing**: the string was its block's
size and is no longer. -/
theorem shrink_not_backed : ¬ g₀.BackingKept g₁ := fun h => by
  have := h 0x40 S₀ S₁ rfl rfl (show (0x40, S₀.extent) ∈ V₀.blocks by decide)
  exact absurd (show (0x40, S₁.extent) ∈ V₁.blocks from this) (by decide)

/-- **So it is no backed rely step**, at any run index: `OtherStepPB` is
strictly stronger than `OtherStepP`. -/
theorem shrink_not_pb {P : Nat → Prop} {c p : Nat → Nat} : ¬ OtherStepPB A [] Q P hf c p t₀ t₁ :=
  fun h => shrink_not_backed h.backed

example : ¬ OtherStepB A [] Q hf (fun _ => 0) (fun _ => 0) t₀ t₁ := shrink_not_pb

/-- The heap before the shrink is backed. -/
theorem backed₀ : HeapBacked t₀ := fun c o h _ => by
  obtain ⟨rfl, rfl⟩ := single_heap h
  show (0x40, S₀.extent) ∈ V₀.blocks
  decide

/-- The heap after it is not: `OtherStep` does not carry the seed. -/
theorem not_backed₁ : ¬ HeapBacked t₁ := fun h =>
  absurd (show (0x40, S₁.extent) ∈ V₁.blocks from h 0x40 S₁ rfl (by decide)) (by decide)

end Shrink

/-! ## A state of the discipline with no allocator record -/

namespace Blockless

/-- A shared string, another thread's, with no allocator record. -/
def l : List (Nat × Obj) := [(0x40, strObj (-1))]

def g : GState := ⟨.ofHeap (.ofList l), readerOf l, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

def σ : RunState := ⟨g, fun _ => 0, fun _ => False, fun _ => False⟩

theorem disc : Discipline (fun _ => False) (fun _ => 0) σ :=
  disc_of ⟨globalCount_of_check (l := l) (hl := [(0x40, 1)]) (L := []) (D := []) (by decide),
    fun _ h => by cases h⟩ (fun _ => Nat.zero_le _) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem wf : g.V.WF A g.rd :=
  ⟨encodes_readerOf (by simp [l]) (by decide), List.nodup_nil, (fun _ h => nomatch h), List.nodup_nil,
    (fun _ h => nomatch h), HeapListOK.readerOf_within (by decide)⟩

/-- **The discipline does not give the seed**: the string, at a nonzero
count, has no allocator record. -/
theorem blockless_not_backed : ¬ HeapBacked σ := fun h =>
  absurd (show (0x40, (strObj (-1)).extent) ∈ g.V.blocks from h 0x40 _ rfl (by decide)) (by decide)

end Blockless

/-! ## Persistent objects without allocator records -/

namespace Persistent

open LeanObjectModelTests.GetWindow (σJ discJ sI_heap)

/-- **The seed asks nothing of an object at count 0**: `GetWindow`'s
loaded module, every object persistent and no allocator record, a state
of the discipline. -/
theorem persistent_backed : HeapBacked σJ := fun _ o h hrc => by
  rcases sI_heap h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact absurd rfl hrc

example : Discipline (fun _ => False) LeanObjectModelTests.GetWindow.hfJ σJ ∧ HeapBacked σJ :=
  ⟨discJ, persistent_backed⟩

end Persistent

/-! ## A get window's opening is a backed rely step -/

namespace Window

open LeanObjectModelTests.GetWindow (gb g0 hf)
open LeanObjectModelTests.LentPublished.Published (Q σ₁ σ₂ p₂ other V₂_ne)

/-- **The opening keeps backing**: the blocks are kept and `g` keeps its
extent and its backing class, a ref of size 16 both before and after. -/
theorem open_backed : σ₁.g.BackingKept σ₂.g :=
  GState.BackingKept.of_blocks_extent rfl fun x o o' ho ho' => by
    by_cases e : x = 0x100
    · subst e
      have h1 : σ₁.g.V.heap 0x100 = some gb := rfl
      have h2 : σ₂.g.V.heap 0x100 = some g0 := rfl
      rw [h1] at ho; rw [h2] at ho'; cases ho; cases ho'
      exact ⟨rfl, rfl⟩
    · rw [V₂_ne e, ho] at ho'; cases ho'; exact ⟨rfl, rfl⟩

/-- **So it is a backed rely step** at the run index. -/
theorem open_pb : OtherStepPB A [] Q Q hf (fun _ => 0) p₂ σ₁ σ₂ := ⟨other, open_backed⟩

/-- It carries the seed. -/
example (h : HeapBacked σ₁) : HeapBacked σ₂ := open_pb.heapBacked h

end Window

/-! ## The generic lift through the copies -/

namespace Chain

open LeanObjectModelTests.RelySteps.RefSwapRetained (hf)
open LeanObjectModelTests.EnvStepP.NonVacuousRef (Q₃ P₃)
open LeanObjectModelTests.LiftP (Q₀ σ σ' cs irun hQ₀ hA disc laid ht)

/-- The restart asking nothing past the change, at any rely step. -/
theorem restarts {R : RelyStep} {G : Nat → Prop} :
    IRestartsR A [] Q₀ Q₃ P₃ hf R G (fun _ _ => True) σ cs [.env σ'.g.V σ'.g.rd] :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨(fun _ _ h => nomatch h), trivial⟩

/-- **The lift at `R = OtherStepP`** (`IRun.iLiftsR`). -/
theorem lift_r {E : RuntimeEnv A} {G : Nat → Prop} :
    ILiftsR A [] Q₀ Q₃ P₃ hf (OtherStepP A [] Q₃ P₃ hf) G (fun _ _ => True) σ cs
      [.env σ'.g.V σ'.g.rd] :=
  irun.iLiftsR (E := E) (fun _ _ _ _ h => h) hQ₀ hA disc laid ht (fun _ => GState.callIdle_nil rfl)
    (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h) restarts

/-- **It is the merged lift** (`iLiftsR_otherStepP`): `IRun.iLiftsP`'s
conclusion. -/
theorem lift_eq (E : RuntimeEnv A) {G : Nat → Prop} :
    ILiftsP A [] Q₀ Q₃ P₃ hf G (fun _ _ => True) σ cs [.env σ'.g.V σ'.g.rd] := by
  rw [← iLiftsR_otherStepP]; exact lift_r (E := E)

/-- **The lift at the backed rely step** from the same premises. -/
theorem lift_pb {E : RuntimeEnv A} {G : Nat → Prop} :
    ILiftsR A [] Q₀ Q₃ P₃ hf (OtherStepPB A [] Q₃ P₃ hf) G (fun _ _ => True) σ cs
      [.env σ'.g.V σ'.g.rd] :=
  irun.iLiftsR (E := E) (fun _ _ _ _ h => h.otherStepP) hQ₀ hA disc laid ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h) restarts

end Chain

end LeanObjectModelTests.RelyBacked
