/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallLift
import LeanObjectModelTests.LentPublished
import LeanObjectModelTests.LiftP
import LeanObjectModelTests.MarkSpill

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
  step, and it carries the seed from the backed heap before it
  (`backed₁`).
- `Scope`: why the seed is heap-wide. Under an `.incd` get window on a
  persistent ref, the saved word, a box at `-2` with no allocator record
  held only by the window, is not `OtherAccessible`, so a seed scoped to
  what the other threads reach holds (`narrow₂`). The window's close is
  a backed rely step (`close_pb`) after which the box is reached and not
  backed (`not_narrow₃`). The heap-wide seed excludes the state
  (`not_backed₂`).
- `Busy`: another thread's step inside the call's busy mark segment.
  `MarkSpill`'s spilling mark with a stutter after its iteration is a
  `MarkSegmentR` at the backed rely step (`segmentPB`), and so a merged
  `MarkSegmentP`.
- `Chain`: `LiftP`'s generic lift through the copies. `IRun.iLiftsR` at
  `R = OtherStepP` is `IRun.iLiftsP`'s result (`iLiftsR_otherStepP`).
  At the backed rely step (`R = OtherStepPB`) the other thread's ref write
  is a backed step (`step_pb`), the lift's other-threads clause
  (`envs_pb`, `trace_pb`), and the run lifts to the change's call state
  (`run_pb`). `Shrink.not_envs_pb` is that clause failing at a step
  `OtherStepP` admits (`Shrink.envs_p`).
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
def t₀ : RunState := ⟨g₀, fun _ => 0, fun _ => False, fun _ => False, none⟩

def t₁ : RunState := ⟨g₁, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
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
theorem not_backed_to {g' : GState} (hV : g'.V = V₁) : ¬ g₀.BackingKept g' := fun h => by
  have := h 0x40 S₀ S₁ rfl (by rw [hV]; rfl) (show (0x40, S₀.extent) ∈ V₀.blocks by decide)
  rw [hV] at this
  exact absurd (show (0x40, S₁.extent) ∈ V₁.blocks from this) (by decide)

theorem shrink_not_backed : ¬ g₀.BackingKept g₁ := not_backed_to rfl

/-- **So it is no backed rely step**, at any run index: `OtherStepPB` is
strictly stronger than `OtherStepP`. -/
theorem shrink_not_pb {P : Nat → Prop} {c p : Nat → Nat} : ¬ OtherStepPB A [] Q P hf c p t₀ t₁ :=
  fun h => shrink_not_backed h.backed

example : ¬ OtherStepB A [] Q hf (fun _ => 0) (fun _ => 0) t₀ t₁ := shrink_not_pb

/-- **The shrink is the case `EnvStepP.backingKept_or_assumed` leaves**:
not keeping backing, it is a private rewrite keeping the allocator
records. -/
theorem shrink_assumed : g₁.V.blocks = g₀.V.blocks :=
  ((EnvStepP.backingKept_or_assumed shrink).resolve_left shrink_not_backed).1

/-- **The lift's other-threads clause tells the rely steps apart**: the
shrink's view is reached by an `OtherStepP` step (`IEnvStepsR` at the
merged rely holds), and by no backed one, whatever the state after it
(`IEnvStepsR` at `OtherStepPB` fails). -/
theorem envs_p (s : CallState) :
    IEnvStepsR A [] Q Q (fun _ => False) hf (OtherStepP A [] Q (fun _ => False) hf) t₀ s
      [.env V₁ (readerOf l₁)] :=
  ⟨_, _, t₁, shrink_other, rfl, rfl, fun _ _ _ => trivial⟩

theorem not_envs_pb (s : CallState) :
    ¬ IEnvStepsR A [] Q Q (fun _ => False) hf (OtherStepPB A [] Q (fun _ => False) hf) t₀ s
      [.env V₁ (readerOf l₁)] :=
  fun ⟨_, _, _, h, hV, _, _⟩ => not_backed_to hV h.backed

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

def σ : RunState := ⟨g, fun _ => 0, fun _ => False, fun _ => False, none⟩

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
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.LentPublished.Published (Q σ₁ σ₂ p₂ other V₂_ne tH T₁)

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

/-- Before the opening the heap is backed: the box, `g` and the thunk
`T`, a constructor, a ref and a thunk, each have an allocator record. -/
theorem backed₁ : HeapBacked σ₁ := fun c o h _ => by
  by_cases e1 : c = 0x40
  · subst e1
    rw [show σ₁.g.V.heap 0x40 = some (box (-1)) from rfl] at h; cases h
    exact ⟨16, by decide⟩
  by_cases e2 : c = 0x100
  · subst e2
    rw [show σ₁.g.V.heap 0x100 = some gb from rfl] at h; cases h
    exact ⟨16, by decide⟩
  by_cases e3 : c = 0x200
  · subst e3
    rw [show σ₁.g.V.heap 0x200 = some (tH, T₁.2) from rfl] at h; cases h
    exact ⟨24, by decide⟩
  · exfalso
    have : σ₁.g.V.heap c = none := by
      simp [σ₁, LeanObjectModelTests.LentPublished.Published.V₁,
        LeanObjectModelTests.LentPublished.Published.V₀, LeanObjectModelTests.LentPublished.Published.l,
        LeanHeap.set, LeanHeap.ofList, List.lookup, e1, e2, e3, beq_false_of_ne]
    rw [this] at h; cases h

/-- **It carries the seed**: the heap after the opening is backed. -/
example : HeapBacked σ₂ := open_pb.heapBacked backed₁

end Window

/-! ## The generic lift through the copies -/

namespace Chain

open LeanObjectModelTests.RelySteps.RefSwapRetained (hf)
open LeanObjectModelTests.EnvStepP.NonVacuousRef (Q₃ P₃)
open LeanObjectModelTests.LiftP (Q₀ σ σ' cs irun hQ₀ hM hA disc laid ht step heap_ne')
open LeanObjectModelTests.RelySteps.RefSwapRetained (g₀)
open LeanObjectModelTests.RelySteps.RefSet (g₁ c p)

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

/-- The lift's clause at the backed rely step from the same premises (a
single other threads' event, its end asking nothing: what the run takes
is in `envs_pb`, `trace_pb`, `run_pb`). -/
theorem lift_pb {E : RuntimeEnv A} {G : Nat → Prop} :
    ILiftsR A [] Q₀ Q₃ P₃ hf (OtherStepPB A [] Q₃ P₃ hf) G (fun _ _ => True) σ cs
      [.env σ'.g.V σ'.g.rd] :=
  irun.iLiftsR (E := E) (fun _ _ _ _ h => h.otherStepP) hQ₀ hA disc laid ht
    (fun _ => GState.callIdle_nil rfl) (fun _ _ h => nomatch h) (fun ⟨_, h⟩ => nomatch h) restarts

/-- **The other thread's ref write keeps backing**: `g` stays a ref of
size 16, and the blocks are kept. -/
theorem step_pb : OtherStepPB A [] Q₃ P₃ hf c p σ σ' :=
  ⟨step, GState.BackingKept.of_blocks_extent rfl fun x o o' ho ho' => by
    by_cases e : x = 0x100
    · subst e
      rw [show σ.g.V.heap 0x100 = some g₀ from rfl] at ho
      rw [show σ'.g.V.heap 0x100 = some (g₀.1, g₁.2) from rfl] at ho'
      cases ho; cases ho'; decide
    · rw [heap_ne' e, ho] at ho'; cases ho'; exact ⟨rfl, rfl⟩⟩

/-- **The write is the lift's other-threads step at the backed rely**
(`IEnvStepsR`, `ILiftTraceR`), to the change's view and bytes. -/
theorem envs_pb :
    IEnvStepsR A [] Q₀ Q₃ P₃ hf (OtherStepPB A [] Q₃ P₃ hf) σ cs [.env σ'.g.V σ'.g.rd] :=
  ⟨c, p, σ', step_pb, rfl, rfl, fun _ _ _ => trivial⟩

theorem trace_pb : ILiftTraceR A [] Q₀ Q₃ P₃ hf (OtherStepPB A [] Q₃ P₃ hf) σ cs
    [.env σ'.g.V σ'.g.rd] σ' :=
  .env step_pb rfl rfl (.nil _ _)

/-- **The run lifts at the backed rely step** (`ILiftsR.run`): a run of
the call's own steps and backed steps of the other threads, from `σ` to a
state at the call state the change leaves. -/
theorem run_pb {E : RuntimeEnv A} : ∃ c p τ,
    GRun (OwnStepM A [] Q₀ Q₃ hf) (OtherStepPB A [] Q₃ P₃ hf) c p σ τ ∧
      τ.At (cs.withView σ'.g.V σ'.g.rd) := by
  obtain ⟨c, p, τ, hr, hτ, -⟩ := ILiftsR.run (E := E) (G := fun _ => False) (fun _ _ _ _ h => h.otherStepP)
    hQ₀ hM irun (lift_pb (E := E)) envs_pb hA disc laid ht
  exact ⟨c, p, τ, hr, hτ⟩

/-- The trace's run reaches the changed state. -/
example : ∃ c p, GRun (OwnStepM A [] Q₀ Q₃ hf) (OtherStepPB A [] Q₃ P₃ hf) c p σ σ' := trace_pb.grun

end Chain

/-! ## The seed's scope: a get window's close makes a blockless word reachable

A persistent global ref `x` (`0x100`) whose slot is null under an `.incd`
get window, its saved word `w` (`0x40`) a box at `-2` with no allocator
record, held only by the window (its two references parked). The other
threads reach `x` alone (`reach₂`): `w` is not `OtherAccessible`, so a
seed scoped to what the other threads reach (`OtherBacked`) holds
(`narrow₂`). The close, another thread's step keeping backing (`close_pb`),
stores `w` back into `x`'s slot and hands the getter its reference: after
it `w` is reached and not backed (`not_narrow₃`). A seed narrower than
the heap is not carried by the backed rely step; the heap-wide one rules
the state out at the entry (`not_backed₂`). -/

namespace Scope

open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.GetWindow (gPHdr gbP g0P)

/-- Only `x`'s allocator record: `w` has none. -/
def blk : List (Nat × Nat) := [(0x100, 16)]

def VK (l : List (Nat × Obj)) : AllocView := ⟨.ofList l, [], blk⟩

/-- The window incremented: `x`'s slot null, `w` at `-2`. -/
def l₂ : List (Nat × Obj) := [(0x40, box (-2)), (0x100, g0P)]

/-- The close: `w` back in `x`'s slot. -/
def l₃ : List (Nat × Obj) := [(0x40, box (-2)), (0x100, gbP)]

def hf : Nat → Nat := fun _ => 0

abbrev Q : Nat → Prop := fun _ => False

def g₂ : GState :=
  { (⟨VK l₂, readerOf l₂, heldOf [(0x40, 2)], [], [], [], [], [], [], []⟩ : GState) with
    pend := [.refGet 0x100 0x40 .incd (.persistent [])] }

def g₃ : GState := { g₂ with V := VK l₃, rd := readerOf l₃, held := heldOf [(0x40, 1)], pend := [] }

def σ₂ : RunState := ⟨g₂, fun _ => 0, fun _ => False, fun _ => False, none⟩

def σ₃ : RunState := ⟨g₃, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem heap_cases {a b : Obj} {x : Nat} {o : Obj}
    (h : LeanHeap.ofList [(0x40, a), (0x100, b)] x = some o) :
    (x = 0x40 ∧ o = a) ∨ (x = 0x100 ∧ o = b) := by
  simp only [LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem wfK {a b : Obj} (hok : HeapListOK A [(0x40, a), (0x100, b)]) (ha : a.extent ≤ 16)
    (hb : b.extent ≤ 16) : (VK [(0x40, a), (0x100, b)]).WF A (readerOf [(0x40, a), (0x100, b)]) := by
  refine ⟨encodes_readerOf (by simp) hok, List.nodup_nil, (fun _ h => nomatch h), by simp [VK, blk],
    fun bl hbl => ?_, hok.readerOf_within⟩
  simp only [VK, blk, List.mem_cons, List.not_mem_nil, or_false] at hbl
  subst hbl
  refine ⟨⟨b, rfl, hb⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
  rcases heap_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (by omega)
  · exact absurd rfl hne

theorem wf₂ : (VK l₂).WF A (readerOf l₂) := wfK (a := box (-2)) (b := g0P) (by decide) (by decide) (by decide)
theorem wf₃ : (VK l₃).WF A (readerOf l₃) := wfK (a := box (-2)) (b := gbP) (by decide) (by decide) (by decide)

theorem laid₂ : σ₂.Laid A hf := RunState.Laid.of_laid wf₂.laid

theorem VK₃_eq : VK l₃ = { VK l₂ with heap := (VK l₂).heap.set 0x100 gbP } := by
  simp only [VK]
  congr 1
  funext x
  by_cases e : x = 0x100
  · subst e; rfl
  · by_cases e1 : x = 0x40
    · subst e1; rfl
    · simp [l₂, l₃, LeanHeap.set, LeanHeap.ofList, List.lookup, e, beq_false_of_ne e,
        beq_false_of_ne e1]

theorem writes₂₃ : WritesOnly (readerOf l₂) (readerOf l₃) 0x100 (Obj.extent g0P) := fun x hx => by
  have e0 : (box (-2)).encode.length = 16 := by decide
  have e1 : gbP.encode.length = 16 := by decide
  have e2 : g0P.encode.length = 16 := by decide
  have e3 : g0P.extent = 16 := by decide
  show readerOf l₃ x = readerOf l₂ x
  rw [e3] at hx
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, l₂, l₃, List.find?, h]
  · have h0 : ¬ x < 64 + 16 := by omega
    have h1 : ¬ x < 256 + 16 := by omega
    simp [readerOf, l₂, l₃, List.find?, e0, e1, e2, h0, h1]

/-- The close: `w` back in `x`'s slot, the getter keeping the
increment's reference. -/
theorem closeK :
    PendStep A (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (fun _ => 0) g₂ g₃ := by
  refine PendStep.getClose (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    (List.mem_singleton_self _) rfl List.not_mem_nil (by decide)
    (fun _ => ⟨List.not_mem_nil, rfl, by decide⟩) VK₃_eq ?_ rfl rfl rfl rfl rfl rfl ?_ writes₂₃
    (fun _ => wf₃.1.1 0x100 gbP rfl) (by decide)
    (fun _ => ⟨box (-2), rfl, by decide, GState.not_marked_nil rfl _⟩)
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [g₃, g₂, heldOf, List.lookup, e, beq_false_of_ne e]
  · simp [g₃, g₂]

theorem changed₂₃ {x : Nat} (hx : g₂.Changed g₃ x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := g₃) laid₂.1 (a := 0x100) rfl (Nat.le_refl _) writes₂₃ hx
    with h | h
  · refine Classical.byContradiction fun e => h ?_
    show (VK l₃).heap x = (VK l₂).heap x
    rw [VK₃_eq]; simp [LeanHeap.set, e]
  · exact h

/-- `x`, persistent, is a root every thread reaches. -/
theorem x_other (σ : RunState) (o : Obj) (ho : σ.g.V.heap 0x100 = some o) (h0 : o.1.rc = 0)
    (hD : 0x100 ∉ σ.g.D) : OtherAccessible hf σ 0x100 :=
  .root (.inr ⟨⟨o, ho, h0⟩, hD⟩)

theorem win_reach (g : GState) : g.OpReach (.refGet 0x100 0x40 .incd (.persistent [])) 0x40 :=
  .root (.inl (by decide))

/-- **The close is another thread's step**: it changes the persistent
`x`, storing into its slot the word its window reaches. -/
theorem otherClose : OtherStep A [] Q hf (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0)
    (fun _ => 0) σ₂ σ₃ := by
  have hop : ∃ op ∈ g₂.pend, g₃.pend.count op ≠ g₂.pend.count op ∧ g₂.OpReach op 0x40 :=
    ⟨_, List.mem_singleton_self _, by decide, win_reach g₂⟩
  refine ⟨.pending closeK (fun _ _ _ _ _ hq => hq.elim),
    RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σ₂, g₂, GState.writers, PendingOp.writer?]), rfl, .inr (.inl closeK),
    fun op hop y hy => ?_, fun op h => by
      have hz : ∀ l : List PendingOp, (∀ o ∈ l, o.callLent = false) → l.count op = 0 :=
        fun l hl => List.count_eq_zero.mpr fun hm => by rw [hl _ hm] at h; cases h
      rw [hz _ (by simp [σ₃, g₃, PendingOp.callLent]), hz _ (by simp [σ₂, g₂, PendingOp.callLent])]⟩
  · show (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) + 0 + 0 ≤ heldOf [(0x40, 2)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [e]
  · rw [GState.markHeld_nil rfl]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [σ₂, σ₃, g₂, g₃, hf, GState.pendHeld, GState.winHeld, PendingOp.parked,
        PendingOp.winParked, Lender.parkedAt, e]
  · have hx' : x = 0x100 := by
      rcases hx with hx | hx
      · exact changed₂₃ hx
      · exact absurd hx (by decide)
    subst hx'
    exact .inr (.inl (x_other σ₂ g0P rfl rfl List.not_mem_nil))
  · by_cases e : x = 0x100
    · subst e
      have h3 : σ₃.g.V.heap 0x100 = some gbP := rfl
      have h2 : σ₂.g.V.heap 0x100 = some g0P := rfl
      rw [h3] at hx; cases hx; rw [h2] at hy
      have hy' : y = 0x40 := by
        by_cases ey : y = 0x40
        · exact ey
        · simp [gbP, g0P, ObjBody.refs, IsScalar, Ne.symm ey] at hy
      subst hy'
      exact .inr (.inr ⟨closeK, hop⟩)
    · have : σ₃.g.V.heap x = σ₂.g.V.heap x := by
        show (VK l₃).heap x = (VK l₂).heap x
        rw [VK₃_eq]; simp [LeanHeap.set, e]
      rw [this] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changed₂₃ hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · have : σ₃.g.V.heap x = σ₂.g.V.heap x := by
        show (VK l₃).heap x = (VK l₂).heap x
        rw [VK₃_eq]; simp [LeanHeap.set, e]
      rw [this, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)
  · simp only [σ₂, g₂, List.mem_singleton] at hop; subst hop
    simp [PendingOp.keptAt, σ₃, g₃, g₂, Lender.nodes] at hy

/-- **The close keeps backing**: `x` keeps its extent and kind, `w` its
box. -/
theorem close_pb : OtherStepB A [] Q hf (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0)
    (fun _ => 0) σ₂ σ₃ :=
  ⟨otherClose, GState.BackingKept.of_blocks_extent rfl fun x o o' ho ho' => by
    rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ho' <;> decide⟩

/-- A seed narrower than the heap: every object at a nonzero count the
other threads reach (`OtherAccessible`) is allocator-backed. -/
def OtherBacked (σ : RunState) : Prop :=
  ∀ c o, σ.g.V.heap c = some o → o.1.rc ≠ 0 → OtherAccessible hf σ c → AllocBacked σ.g.V c o

/-- Before the close the other threads reach `x` alone: `w`'s two
references are the window's, parked, and `x`'s slot is null. -/
theorem reach₂ {x : Nat} (h : OtherAccessible hf σ₂ x) : x = 0x100 := by
  induction h with
  | root h =>
    rename_i r
    rcases h with h | ⟨⟨o, ho, h0⟩, -⟩
    · by_cases e : r = 0x40
      · subst e; exact absurd h (by decide)
      · have : heldOf [(0x40, 2)] r = 0 := by simp [heldOf, List.lookup, beq_false_of_ne e]
        exact absurd h (by show ¬ (_ < heldOf [(0x40, 2)] r); rw [this]; exact Nat.not_lt_zero _)
    · rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h0 (by decide)
      · rfl
  | edge _ hy hlt _ ih =>
    subst ih
    rw [show σ₂.g.V.heap 0x100 = some g0P from rfl] at hy; cases hy
    rw [show g0P.2.refs = [] by decide] at hlt; simp at hlt

theorem narrow₂ : OtherBacked σ₂ := fun c o hc hrc hacc => by
  obtain rfl := reach₂ hacc
  rw [show σ₂.g.V.heap 0x100 = some g0P from rfl] at hc; cases hc
  exact absurd rfl hrc

/-- **After the close, `w` is reached and not backed**: the getter holds
its reference, and `w` has no allocator record. -/
theorem not_narrow₃ : ¬ OtherBacked σ₃ := fun h => by
  obtain ⟨n, hn⟩ := h 0x40 (box (-2)) rfl (by decide) (.root (.inl (by decide)))
  simp [σ₃, g₃, VK, blk] at hn

/-- The heap-wide seed rules the state out before the close. -/
theorem not_backed₂ : ¬ HeapBacked σ₂ := fun h => by
  obtain ⟨n, hn⟩ := h 0x40 (box (-2)) rfl (by decide)
  simp [σ₂, g₂, VK, blk] at hn

end Scope

/-! ## Another thread's step inside the call's busy mark segment

`MarkSpill`'s spilling mark (the call's start, iteration, 17 skips and
finish), with another thread's stutter after the iteration, while the
call's marking is in progress: a busy `MarkSegmentR` at the backed rely
step. -/

namespace Busy

open LeanObjectModelTests.MarkSplit LeanObjectModelTests.MarkSpill

/-- **A stutter is another thread's step** at a state with no operation
in flight, its references beside the call's, the frame's, the markings'
and the operations' parked ones. -/
theorem stutter_of {Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) (hp : s.g.pend = [])
    (hle : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q) :
    OtherStep A [] Q hf (fun _ => 0) (fun _ => 0) s s := by
  have hE : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s.g s.g :=
    .assumed (own := fun _ => 0) (fun _ => Nat.zero_le _) (fun x h => absurd rfl h)
      (funext fun q => by simp) (fun _ => Nat.zero_le _) id
      rfl rfl rfl (fun _ _ h h' => by rw [h] at h'; cases h') (fun x o h => ⟨o, h⟩) rfl rfl
      (fun x o o' h h' => by rw [h] at h'; cases h'; rfl) (fun _ _ h h' => by rw [h] at h'; cases h')
      (fun _ _ h => h) (fun _ _ _ _ _ => rfl) rfl rfl rfl rfl
  refine ⟨hE, fun q => ?_, fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x _ _ _ hx => absurd hx (GState.not_changed rfl rfl x),
    fun x o o' y ho ho' hlt _ _ => ?_,
    rfl, rfl, (fun _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩),
    OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun x _ h => ?_, fun _ h h' => absurd h h',
    fun _ hw _ => absurd hw (by rw [GState.writers_nil hp]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil hp, fun _ _ => by simp [hp]⟩
  · have := hle q; omega
  · have := hle q
    simp only [Nat.sub_self, Nat.add_zero, Nat.min_self]; omega
  · rcases hx with hx | hx
    · exact absurd hx (GState.not_changed rfl rfl x)
    · exact absurd hx (Nat.lt_irrefl 0)
  · rw [hx] at hy; exact absurd hy (Nat.lt_irrefl _)
  · rw [ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)
  · rcases h with h | ⟨z, hz⟩ | ⟨h1, h2⟩
    · exact absurd h (GState.not_changed rfl rfl x)
    · exact absurd rfl hz
    · exact absurd h1 h2

/-- The stutter at the busy states of the spilling mark, backed. -/
theorem busy_pb (rd' : ByteReader) (n : Nat) :
    OtherStepPB A [] (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (crf (gk rd' n)) (crf (gk rd' n)) :=
  ⟨stutter_of _ rfl fun q => by
    have hL : (gk rd' n).L.count (.incPending q) = 0 := by
      simp only [gk, L₁, List.nil_append]
      exact List.count_eq_zero.mpr fun h => by
        obtain ⟨_, _, _, _, he⟩ := markResetLedger_mem h
        cases he
    simp only [crf] at hL ⊢
    rw [hL]
    simp [GState.markHeld, Marking.foreign, GState.pendHeld, gk, rk, r0],
    GState.BackingKept.refl _⟩

/-- The skips at any rely step: the call's own steps alone. -/
theorem skipsR {R : RelyStep} (rd' : ByteReader) : ∀ n, ∃ c p,
    GRun (fun c p a b => OwnStepM A [] (fun _ => False) (fun _ => False) (fun _ => 0) c p a b ∧
      ¬ b.g.CallIdle) R c p (crf (gk rd' n)) (crf (gk rd' 0))
  | 0 => ⟨_, _, .done _⟩
  | n + 1 => by
    obtain ⟨c, p, h⟩ := skipsR rd' n
    refine ⟨_, _, .own ⟨walkF (skipF rd' n) rfl (fun r hr _ => ?_) (by simp [gk, rk, r0]), busy_gk rd' n⟩ h⟩
    simp only [gk, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, fun _ => Nat.le_refl _⟩

/-- **A busy mark segment at the backed rely step**, another thread's
step inside it: the call's start, its iteration, the other thread's
stutter, the 17 skips and the finish. -/
theorem segmentPB : ∃ rd rd', MarkSegmentR A [] (fun _ => False) (fun _ => False) (fun _ => 0)
    (OtherStepPB A [] (fun _ => False) (fun _ => False) (fun _ => 0)) 0x100 [256] (crf (g0 rd))
    (crf (gend rd')) := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  have h01 := walkF (startF hV) rfl (fun r hr _ => by
      simp only [g0, g1, List.nil_append, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [g1, r0])
  have h12 := walkF (markF hV hw) rfl (fun r hr _ => by
      simp only [g1, gk, g0, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [gk, rk, r0])
  have h23 := walkF (finishF hV') rfl (fun r hr _ => by
      simp only [gk, gend, List.append_nil, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [gend])
  obtain ⟨c, p, hsk⟩ := skipsR (R := OtherStepPB A [] (fun _ => False) (fun _ => False) (fun _ => 0)) rd' 17
  refine ⟨rd, rd', GState.callIdle_nil rfl, GState.callIdle_nil rfl, .inr ⟨_, _, _, _, _, _, _, _, h01,
    busy_g1 rd, ⟨r0, List.mem_singleton_self _, rfl, rfl⟩,
    .own ⟨h12, busy_gk rd' 17⟩ (.env (busy_pb rd' 17) hsk), h23, fun r hr _ => ?_⟩⟩
  simp only [crf, gk, List.mem_singleton] at hr
  subst hr
  exact tf1_reqs

/-- It is a merged `MarkSegmentP` (`MarkSegmentR.toP`). -/
example : ∃ rd rd', MarkSegmentP A [] (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => 0)
    0x100 [256] (crf (g0 rd)) (crf (gend rd')) := by
  obtain ⟨rd, rd', h⟩ := segmentPB
  exact ⟨rd, rd', h.toP fun _ _ _ _ h => h.otherStepP⟩

/-- Its run is a `GRun` at the backed rely step (`MarkSegmentR.grun`),
from the entry to the marked end. -/
example : ∃ rd rd' c p, GRun (OwnStepM A [] (fun _ => False) (fun _ => False) (fun _ => 0))
    (OtherStepPB A [] (fun _ => False) (fun _ => False) (fun _ => 0)) c p (crf (g0 rd)) (crf (gend rd')) := by
  obtain ⟨rd, rd', h⟩ := segmentPB
  obtain ⟨c, p, hr⟩ := h.grun
  exact ⟨rd, rd', c, p, hr⟩

end Busy

end LeanObjectModelTests.RelyBacked
