/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefSTApply
import LeanObjectModelTests.CallGlobal
import LeanObjectModelTests.FreshSwap

/-!
# Applications with ref exchanges over the global invariant (REFST-APPLY-2a)

`ApplyGlobalX.lean`'s application chain on concrete fixtures:

- the devices on concrete tables: an operations-only table meets all
  three at a nonempty ledger (`CodeSpecs.OpsOnly.swapsKeepKept` and its
  siblings), any table the Kept device on the empty ledger, and on the
  ledger `Lf` of one pending drop of a funded root (`keepsKept_f`), and
  a table exchanging scalars at any ledger
  (`CodeSpecs.swapsKeepKept_of_refs`, `ScalarSet.keepsKept`); a table
  whose code exchanges a ref it allocated (`FreshSwap.lean`) meets both
  frame devices, `SwapsUnprotectedLaid` at the nonempty ledger `Lf`,
  through `CodeSpecs.swapsUnprotectedLaid_of_absent` and
  `CodeSpecs.swapsUnprotected_of_absent`, each applied to the code's
  actual exchange at an admissible entry (`FreshSwap.laid_at_entry`,
  `FreshSwap.seq_at_entry`);
- test 2: `ApplyRefSet.lean`'s `refSetSpec` applied, the exchanged ref
  `g` held by the caller: the application's cut frame holds
  (`Apply.globalFrame_cut`, every premise discharged) and the full frame
  fails at `g`'s slot;
- test 12: `Apply.keeps_repr_global_cut`'s exclusion of the entry's refs
  from the footprint is needed, on two applications at the nonempty
  ledger `Lf` (another thread's pending drop of the closure, a funded
  root the exchange leaves untouched): `refSetSpec`'s, and a scalar
  `Ref.set` (`ScalarSet`, a one-entry table whose code exchanges the
  scalar `lean_box(1)` for `lean_box(2)`). In each, the exchanged ref is
  in its own footprint and in the cut part (an exterior root), so the
  exclusion is the only premise that fails, and a representation reading
  its slot is lost;
- test 13: `Apply.keeps_repr_global_cut`'s Kept device is needed
  (`PostSwapApp`, `RefSTApply.lean`'s `PostSwapDrop` full-frame run as a
  one-entry table's code, applied through a persistent closure): every
  other premise holds, the footprint `{c}` an exterior root off the
  entry's refs, the device fails, and `c` is deleted, so the frames fail
  and a representation reading `c`'s presence is lost;
- the operations-only branch of `Apply.keeps_repr_global_or`, its
  `LegalLaid` disjunct from `CodeSpecs.LegalLaidX.legalLaid_of_opsOnly`.
-/
namespace LeanObjectModelTests.RefSTApply2

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The devices on concrete tables -/

/-- A ledger with a pending drop on the identity closure: a kept target. -/
def L₁ : List InFlight := [.decPending 0x40]

/-- **An operations-only table meets every device**, here at a nonempty
ledger. -/
example : CodeSpecs.SwapsKeepKept (A := A) idSpecs (fun _ => 0) L₁ [] ∧
    CodeSpecs.SwapsUnprotectedLaid (A := A) idSpecs (fun _ => 0) L₁ [] ∧
    CodeSpecs.SwapsUnprotected (A := A) idSpecs :=
  ⟨idSpecs_opsOnly.swapsKeepKept _ _ _, idSpecs_opsOnly.swapsUnprotectedLaid _ _ _,
    idSpecs_opsOnly.swapsUnprotected⟩

/-- **Every table meets the Kept device on the empty ledger**, an
exchanging one too. -/
example : CodeSpecs.SwapsKeepKept (A := A) ApplyRefSet.rSpecs (fun _ => 0) [] [] :=
  CodeSpecs.swapsKeepKept_nil _ _ _

/-! ## A ledger whose one target is a funded root -/

/-- Another thread's pending drop of the closure at `0x180`. -/
def Lf : List InFlight := [.decPending 0x180]

/-- The closure is a funded root on `Lf`, on any heap: its balance is
the pending drop's credit. -/
theorem kept_f (H : LeanHeap) : Kept (fun _ => 0) Lf [] H 0x180 :=
  .root List.not_mem_nil (by decide)

/-- **`CallReads` on `Lf`**, at every state: the entry has no source, and
its target is kept (`kept_f`). -/
theorem callReads_f {G : Nat → Prop} (s : CallState) : CallReads G (fun _ => 0) Lf [] s where
  cleanSource e he _ _ := by
    simp only [Lf, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [Lf] at h
  target e he c _ hc _ _ _ := by
    simp only [Lf, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr (kept_f _)

/-- **Every table meets the Kept device on `Lf`**: its one target is a
funded root on every heap, which no exchange can cut. -/
theorem keepsKept_f (S : CodeSpecs) : CodeSpecs.SwapsKeepKept (A := A) S (fun _ => 0) Lf [] :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ io _ _ =>
    CallEvent.swapsAll_of (fun _ _ _ _ e he _ _ _ _ _ => by
      simp only [Lf, List.mem_singleton] at he; subst he; exact kept_f _) _ io.events

/-- The counts of the two test-12 applications on `Lf`: the closure's
`-2` is the call's reference and the pending drop. -/
def heldf : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x100, 2), (0x180, 1)]

/-- **A table exchanging a ref it allocated meets the frame device**
at the nonempty ledger `Lf` (`CodeSpecs.swapsUnprotectedLaid_of_absent`):
every ref its executions exchange is absent at the entry
(`FreshSwap.absent`), and its execution is a real exchange
(`FreshSwap.post`). -/
example : CodeSpecs.SwapsUnprotectedLaid (A := A) FreshSwap.specs (fun _ => 0) Lf [] :=
  CodeSpecs.swapsUnprotectedLaid_of_absent FreshSwap.absent

/-- **The sequential frame device of the same table**
(`CodeSpecs.swapsUnprotected_of_absent`). -/
example : CodeSpecs.SwapsUnprotected (A := A) FreshSwap.specs :=
  CodeSpecs.swapsUnprotected_of_absent FreshSwap.absent

/-- The table is not operations-only: its execution from a fresh block
exchanges the allocated ref. -/
example (E : RuntimeEnv A) (P : CallPolicy) {V : AllocView} {rd : ByteReader} {p : Nat}
    (hfresh : V.FreshBlock E 16 p) (hn : V.heap p = none) (hpk : Packable p)
    (hu : p + 16 ≤ A.top) :
    ∃ io out, FreshSwap.spec.Exec [box 0] V rd io out ∧
      ICallPost E FreshSwap.G₀ P [box 0] V rd io out ∧ p ∈ CallEvent.refs io.events :=
  have h := FreshSwap.post E P hfresh hn hpk hu
  ⟨_, _, h.1, h.2.1, by rw [h.2.2]; exact List.mem_singleton_self _⟩

/-! ## The application's cut frame (test 2) -/

namespace RefSetApp

open LeanObjectModelTests.ApplyRefSet

/-- The table is legal at the layout with exchanges admitted. -/
theorem legalLaidX (E : RuntimeEnv A) : CodeSpecs.LegalLaidX E rSpecs := by
  intro fn spec h args V rd _ _ _ _ _
  simp only [rSpecs] at h
  split at h
  · cases h; exact (rLegal E args V rd).legalX
  · cases h

/-- The references outside the application: the other thread's to `w`,
`g` and `f`. -/
def ext : Nat → Nat := heldOf [(0x40, 1), (0x100, 1), (0x180, 1)]

theorem held_eq : (fun q => ext q + argRefs (0x180 :: rxs) q) = heldOf rheldL := funext fun q => by
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x80
  · subst h2; decide
  by_cases h3 : q = 0x100
  · subst h3; decide
  by_cases h4 : q = 0x180
  · subst h4; decide
  have hm : q ∉ 0x180 :: rxs := by simp [rxs, h2, h3, h4]
  simp [ext, heldOf, rheldL, argRefs, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
    beq_false_of_ne h3, beq_false_of_ne h4, List.count_eq_zero_of_not_mem hm]

theorem inv : GlobalInv V₀ (fun q => ext q + argRefs (0x180 :: rxs) q) ([] ++ []) [] := by
  rw [held_eq]
  exact ⟨globalCount_of_check (l := rl (-2) (-1) (-2) (-2) 0x40) (by decide), fun _ h => nomatch h⟩

theorem readsLaid : (CallState.entry (0x180 :: rxs) V₀ rd₀).ReadsLaid A (fun _ => False) [] :=
  CallState.ReadsLaid.of_laid rwf.laid RefSTApply.ApplyX.storage (fun _ h => by cases h)
    fun _ h => by cases h

theorem hargs : ∀ w ∈ rxs, w < addrSpace := by decide

/-- **The application's cut frame** (`Apply.globalFrame_cut`), every
premise discharged: the code's exchange of `g`, a ref of the entry
heap, rewrites only its slot. -/
theorem frame_cut (E : RuntimeEnv A) :
    GlobalFrameCut (IsRefAt V₀.heap) ext [] [] V₀ rd₀ V₄ rd₄ :=
  Apply.globalFrame_cut (B := fun _ => 0) (legalLaidX E) (E.packable_of_le (by decide))
    RefSTApply.ApplyX.hSG (fun _ h => h.elim) (fun _ => Nat.zero_le _) hargs readsLaid inv
    (UntrackedSkips.nil _) (fun c o ho => Obj.rcRange (rwf.1.1 c o ho).2.1) CallReads.nil
    (CodeSpecs.swapsKeepKept_nil _ _ _) (RefSTApply.ApplyX.applyRS E)

theorem protected_g : GlobalProtected ext [] V₀.heap 0x100 := .root (by decide)

theorem isRef_g : IsRefAt V₀.heap 0x100 := ⟨(gO (-2) 0x40).1, 16, 0x40, rfl⟩

/-- **The full frame fails at the application's end**: `g`'s slot changed. -/
theorem not_frame : ¬ GlobalFrame ext [] [] V₀ rd₀ V₄ rd₄ := fun h => by
  have := h.shape 0x100 protected_g
  unfold SameShape at this
  rw [V₄_heap] at this
  revert this; decide

/-- **Test 2**: where the full frame fails at the exchanged ref, the cut
frame holds. -/
theorem test2 (E : RuntimeEnv A) :
    GlobalFrameCut (IsRefAt V₀.heap) ext [] [] V₀ rd₀ V₄ rd₄ ∧
      ¬ GlobalFrame ext [] [] V₀ rd₀ V₄ rd₄ :=
  ⟨frame_cut E, not_frame⟩

/-! ## The footprint's exclusion of the entry's refs is needed (test 12) -/

open LeanObjectModelTests.RefSTApply.SeqCut (InSlot)

/-- The references outside the application on `Lf`: the other thread's
to `w` and `g`; its reference to `f` is the pending drop. -/
def extf : Nat → Nat := heldOf [(0x40, 1), (0x100, 1)]

theorem held_eqf : (fun q => extf q + argRefs (0x180 :: rxs) q) = heldOf heldf := funext fun q => by
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x80
  · subst h2; decide
  by_cases h3 : q = 0x100
  · subst h3; decide
  by_cases h4 : q = 0x180
  · subst h4; decide
  have hm : q ∉ 0x180 :: rxs := by simp [rxs, h2, h3, h4]
  simp [extf, heldOf, heldf, argRefs, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
    beq_false_of_ne h3, beq_false_of_ne h4, List.count_eq_zero_of_not_mem hm]

theorem invf : GlobalInv V₀ (fun q => extf q + argRefs (0x180 :: rxs) q) (Lf ++ []) [] := by
  rw [held_eqf]
  exact ⟨globalCount_of_check (l := rl (-2) (-1) (-2) (-2) 0x40) (by decide), fun _ h => nomatch h⟩

/-- The cut frame on `Lf`, every premise discharged (`callReads_f`,
`keepsKept_f`). -/
theorem frame_cutf (E : RuntimeEnv A) :
    GlobalFrameCut (IsRefAt V₀.heap) extf Lf [] V₀ rd₀ V₄ rd₄ :=
  Apply.globalFrame_cut (B := fun _ => 0) (legalLaidX E) (E.packable_of_le (by decide))
    RefSTApply.ApplyX.hSG (fun _ h => h.elim) (fun _ => Nat.zero_le _) hargs readsLaid invf
    (UntrackedSkips.nil _) (fun c o ho => Obj.rcRange (rwf.1.1 c o ho).2.1) (callReads_f _)
    (keepsKept_f _) (RefSTApply.ApplyX.applyRS E)

/-- **Test 12, `Apply.keeps_repr_global_cut`'s exclusion is needed**, on
`refSetSpec`'s application at the nonempty ledger `Lf`: every premise of
the theorem but the footprint's holds (the cut frame above, its premises
discharged, `Lf`'s Kept entry the closure, which the exchange leaves
untouched), `g` is in its own footprint and in the cut part (an exterior
root), so the footprint premise fails only at `¬ IsRefAt`, and a
representation reading `g`'s slot is lost. The slot is non-empty (the
exchange is `.swap`), and the exchange cuts no kept path; the test claims
no uniformity over every entry ref. -/
theorem test12 (E : RuntimeEnv A) :
    GlobalFrameCut (IsRefAt V₀.heap) extf Lf [] V₀ rd₀ V₄ rd₄ ∧
      LeanRepr.boxed V₀.heap (⟨0x40⟩ : InSlot) 0x100 ∧ Footprint V₀.heap 0x100 0x100 ∧
      GlobalProtectedCut (IsRefAt V₀.heap) extf Lf V₀.heap 0x100 ∧ IsRefAt V₀.heap 0x100 ∧
      ¬ LeanRepr.boxed V₄.heap (⟨0x40⟩ : InSlot) 0x100 := by
  refine ⟨frame_cutf E, ⟨by decide, (gO (-2) 0x40).1, 16, rfl⟩, Reachable.root ⟨rfl, by decide⟩,
    .root (by decide), isRef_g, ?_⟩
  rintro ⟨-, hd, size, h⟩
  rw [V₄_heap] at h
  simp [rH, rl, gO, LeanHeap.ofList, List.lookup] at h

end RefSetApp

/-! ## Test 12 on a scalar exchange (`ScalarSet`)

`lean_apply_2(f, g, lean_box(2))`, `f` (`0x180`) the closure of the
code at `0x5000` (`Ref.set g v` on a scalar `v`), `g` (`0x100`) a
multi-threaded ref (`-2`, the call's and another thread's) holding the
scalar `lean_box(1)` (`3`), `w` and `v` (`0x40`, `0x80`) bystanders at
`-1`, another thread's. The release of the shared `f` is
`lean_dec_ref(f)`; the code exchanges `lean_box(1)` for `lean_box(2)`
(`5`) on `g`'s atomic path, its drop of the old scalar word writes
nothing (`lean_dec` of a scalar returns at once, no event), and it
drops `g`. The exchange takes no edge out of `g`
(`CodeSpecs.swapsKeepKept_of_refs`). `ExecI` is a hand-written
transcript, as `ApplyRefSet.lean`'s. -/

namespace ScalarSet

open LeanObjectModelTests.ApplyRefSet (wO gO fO rl rH rH_some rH_setRc180 rH_set100 rH_setRc100
  rblocks taskFree_of)
open LeanObjectModelTests.RefSTApply.SeqCut (InSlot)

def sl : List (Nat × Obj) := rl (-1) (-1) (-2) (-2) 3

/-- At the application's start: `g` holding `lean_box(1)`. -/
def W₀ : AllocView := ⟨rH (-1) (-1) (-2) (-2) 3, [], rblocks⟩

def sd₀ : ByteReader := readerOf sl

/-- After the release's `lean_dec_ref(f)` (`-1`): the code's entry. -/
def W₁ : AllocView := { W₀ with heap := W₀.heap.setRc 0x180 (-1) }

def sd₁ : ByteReader := writeBytes sd₀ 0x180 (rcBytes (-1))

/-- After the exchange: `g` holds `lean_box(2)`. -/
def W₂ : AllocView := { W₁ with heap := W₁.heap.set 0x100 (gO (-2) 5) }

def sd₂ : ByteReader := writeBytes sd₁ 0x100 (gO (-2) 5).encode

/-- After the code's drop of `g` (`-1`). -/
def W₃ : AllocView := { W₂ with heap := W₂.heap.setRc 0x100 (-1) }

def sd₃ : ByteReader := writeBytes sd₂ 0x100 (rcBytes (-1))

theorem W₁_heap : W₁.heap = rH (-1) (-1) (-2) (-1) 3 := rH_setRc180 _ _ _ _ _ _

theorem W₂_heap : W₂.heap = rH (-1) (-1) (-2) (-1) 5 := by
  show W₁.heap.set 0x100 (gO (-2) 5) = _
  rw [W₁_heap, rH_set100]

theorem W₃_heap : W₃.heap = rH (-1) (-1) (-1) (-1) 5 := by
  show W₂.heap.setRc 0x100 (-1) = _
  rw [W₂_heap, rH_setRc100]

/-- The code's arguments: `g`, then `lean_box(2)`. -/
def sxs : List Nat := [0x100, 5]

theorem refs_s3 : (gO (-2) 3).2.refs = [] := by decide

theorem refs_s5 : (ObjBody.sealed .ref 16 [5]).refs = [] := by decide

theorem argRefs_sxs {q : Nat} (h : q ≠ 0x100) : argRefs sxs q = 0 := by
  unfold argRefs
  split
  · rfl
  · next hs =>
    exact List.count_eq_zero.mpr (by
      simp only [sxs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h, fun e => hs (by subst e; decide)⟩)

/-- After the exchange: the call still holds `g`; neither word is a
reference. -/
def u₁ : CallState :=
  ⟨W₂, sd₂, fun q => argRefs sxs q + (gO (-2) 3).2.refs.count q -
    (ObjBody.sealed .ref 16 [5]).refs.count q, [], []⟩

/-- After the code's drop of `g`: the call holds nothing. -/
def u₂ : CallState := ⟨W₃, sd₃, fun q => u₁.held q - if q = 0x100 then 1 else 0, [], []⟩

def sEvents : List CallEvent := [.refSwap .swap 0x100 u₁, .own u₂]

def sIo : ICallObs := ⟨sEvents, none⟩

/-- **`fun g v => g.set v` on a scalar `v`**: the one execution `sIo`
from the entry at `W₁` and `sd₁`, returning `box 0`. -/
def sSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = sxs ∧ V = W₁ ∧ rd = sd₁ ∧ io = sIo ∧ out = .ok (box 0, W₃, sd₃)

def sSpecs : CodeSpecs := fun fn => if fn = 0x5000 then some sSpec else none

theorem swapWrites : WritesOnly sd₁ sd₂ 0x100 (gO (-2) 3).extent := fun x hx =>
  writeBytes_writesOnly sd₁ 0x100 _ x (by
    have : (gO (-2) 5).encode.length = 16 := by decide
    have : (gO (-2) 3).extent = 16 := by decide
    omega)

/-- **The exchange of `lean_box(1)` for `lean_box(2)`** on `g`'s atomic
path (a scalar new word). -/
theorem effect : RefSwapEffect A (fun _ => False) .swap (CallState.entry sxs W₁ sd₁) 0x100 u₁ :=
  ⟨gO (-2) 3, 16, 3, 5, sd₂, .root (.inl (show 0 < argRefs sxs 0x100 by decide)), rfl, rfl,
    ⟨by decide, by decide⟩, .inl ⟨by decide, .inr (.inl (by decide))⟩, fun q => by
      show (ObjBody.sealed .ref 16 [5]).refs.count q ≤ argRefs sxs q
      rw [refs_s5]; exact Nat.zero_le _,
    swapWrites, by decide, rfl⟩

theorem dec100 : DecRef 0x100 W₂ sd₂ (.ok (W₃, sd₃)) :=
  ⟨gO (-2) 5, rfl, by
    rw [show decRef (gO (-2) 5).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨gO (-2) 5, rfl, rfl, fun x hx =>
      writeBytes_writesOnly sd₂ 0x100 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem run {E : RuntimeEnv A} : IRun E (fun _ => False) (CallState.entry sxs W₁ sd₁) sEvents u₂ :=
  .refSwap effect
    (.own (.drop (show 0 < u₁.held 0x100 by decide) (LeanObjectModelTests.ApplyRefSet.taskFree_of W₂_heap) dec100) (.nil _))

theorem u₂_held : u₂.held = resultRefs (box 0) := funext fun q => by
  have hr : resultRefs (box 0) q = 0 := by simp [resultRefs, box_isScalar]
  rw [hr]
  show argRefs sxs q + (gO (-2) 3).2.refs.count q - (ObjBody.sealed .ref 16 [5]).refs.count q -
    (if q = 0x100 then 1 else 0) = 0
  rw [refs_s3, refs_s5]
  by_cases h : q = 0x100
  · subst h; decide
  · rw [argRefs_sxs h]; simp

/-- **The code is legal among other threads**: its one execution is
sequential with its exchange, and ends as `ICallPost` asks. -/
theorem legal (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    sSpec.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨trivial, fun _ h => nomatch h⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, u₂, run, rfl, rfl, u₂_held, rfl, rfl⟩, by decide⟩

theorem legalLaidX (E : RuntimeEnv A) : CodeSpecs.LegalLaidX E sSpecs := by
  intro fn spec h args V rd _ _ _ _ _
  simp only [sSpecs] at h
  split at h
  · cases h; exact (legal E args V rd).legalX
  · cases h

theorem hSG : ∀ fn spec, sSpecs fn = some spec → ∀ q, spec.globals q → (fun _ => False) q := by
  intro fn spec h q hq
  simp only [sSpecs] at h
  split at h
  · cases h; exact hq
  · cases h

/-- **The table meets the Kept device at every ledger**
(`CodeSpecs.swapsKeepKept_of_refs`): its exchange takes no edge out of
`g`, both words scalars. -/
theorem keepsKept (B : Nat → Nat) (L : List InFlight) (D : List Nat) :
    CodeSpecs.SwapsKeepKept (A := A) sSpecs B L D := by
  refine CodeSpecs.swapsKeepKept_of_refs (A := A) fun fn spec h args V rd io out hx => ?_
  simp only [sSpecs] at h
  split at h
  · cases h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    refine ⟨⟨effect, fun o ho _ _ a => ?_⟩, trivial⟩
    have : o = gO (-2) 3 := Option.some.inj (ho.symm.trans rfl)
    subst this
    rw [refs_s3]; exact Nat.zero_le _
  · cases h

/-- The release's `lean_dec_ref(f)`, `-2` to `-1`. -/
theorem decf : DecRef 0x180 W₀ sd₀ (.ok (W₁, sd₁)) :=
  ⟨fO (-2), rfl, by
    rw [show decRef (fO (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨fO (-2), rfl, rfl, fun x hx =>
      writeBytes_writesOnly sd₀ 0x180 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

/-- **The application**: `f` released by `lean_dec_ref`, then the code's
execution `sIo`. -/
theorem applyS (E : RuntimeEnv A) : Apply sSpecs E 0x180 sxs W₀ sd₀ (.ok (box 0, W₃, sd₃)) := by
  refine ⟨by simp [sxs], ?_⟩
  have ho : W₀.heap 0x180 = some ((fO (-2)).1, .closure 0x5000 2 []) := rfl
  have hc : applyCase ([] : List Nat).length 2 sxs.length = .exact := by decide
  show ApplyAux sSpecs E (2 + 1) 0x180 sxs W₀ sd₀ _
  rw [applyAux_closure ho (by decide), hc]
  refine ⟨sSpec, rfl, W₁, sd₁, ⟨(fO (-2)).1, 0x5000, 2, [], ho, ?_⟩, trivial,
    ⟨sIo, show sxs = sxs ∧ W₁ = W₁ ∧ sd₁ = sd₁ ∧ sIo = sIo ∧ _ = _ from ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  exact ⟨W₀, sd₀, by rw [show (ObjBody.closure 0x5000 2 []).refs = [] by decide]; exact IncEach.nil _ _,
    decf⟩

theorem wf : W₀.WF A sd₀ := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ W₀.blocks, ((LeanHeap.ofList sl b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ sl, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList sl b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [W₀] at hq

theorem storage : DropStorage W₀ (fun q => 0 < argRefs (0x180 :: sxs) q ∨ (fun _ => False) q) :=
  fun c _ o ho _ => by
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨by show (0x180, (fO (-2)).extent) ∈ W₀.blocks; decide, by unfold Packable; decide⟩

theorem readsLaid : (CallState.entry (0x180 :: sxs) W₀ sd₀).ReadsLaid A (fun _ => False) [] :=
  CallState.ReadsLaid.of_laid wf.laid storage (fun _ h => by cases h) fun _ h => by cases h

/-- The references outside the application: the other thread's to `w`,
`v` and `g`; its reference to `f` is the pending drop of `Lf`. -/
def ext : Nat → Nat := heldOf [(0x40, 1), (0x80, 1), (0x100, 1)]

theorem held_eq : (fun q => ext q + argRefs (0x180 :: sxs) q) = heldOf heldf := funext fun q => by
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x80
  · subst h2; decide
  by_cases h3 : q = 0x100
  · subst h3; decide
  by_cases h4 : q = 0x180
  · subst h4; decide
  have ha : argRefs (0x180 :: sxs) q = 0 := by
    unfold argRefs
    split
    · rfl
    · next hs =>
      exact List.count_eq_zero.mpr (by
        simp only [sxs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨h4, h3, fun e => hs (by subst e; decide)⟩)
  rw [ha]
  simp [ext, heldOf, heldf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2,
    beq_false_of_ne h3, beq_false_of_ne h4]

theorem inv : GlobalInv W₀ (fun q => ext q + argRefs (0x180 :: sxs) q) (Lf ++ []) [] := by
  rw [held_eq]
  exact ⟨globalCount_of_check (l := sl) (by decide), fun _ h => nomatch h⟩

theorem hargs : ∀ w ∈ sxs, w < addrSpace := by decide

/-- The application's cut frame on `Lf`, every premise discharged, the
Kept device by the scalar route (`keepsKept`). -/
theorem frame_cut (E : RuntimeEnv A) :
    GlobalFrameCut (IsRefAt W₀.heap) ext Lf [] W₀ sd₀ W₃ sd₃ :=
  Apply.globalFrame_cut (B := fun _ => 0) (legalLaidX E) (E.packable_of_le (by decide))
    hSG (fun _ h => h.elim) (fun _ => Nat.zero_le _) hargs readsLaid inv
    (UntrackedSkips.nil _) (fun c o ho => Obj.rcRange (wf.1.1 c o ho).2.1) (callReads_f _)
    (keepsKept _ _ _) (applyS E)

/-- **Test 12 on a scalar exchange**: every premise of
`Apply.keeps_repr_global_cut` but the footprint's holds at `Lf`, `g` is
in its own footprint and an exterior root of the cut part, and the
representation of `g`'s slot word `lean_box(1)` is lost. The slot is
non-empty and the new word differs from it (`3`, `5`); the exchange cuts
no kept path, its words being scalars. -/
theorem test12 (E : RuntimeEnv A) :
    GlobalFrameCut (IsRefAt W₀.heap) ext Lf [] W₀ sd₀ W₃ sd₃ ∧
      LeanRepr.boxed W₀.heap (⟨3⟩ : InSlot) 0x100 ∧ Footprint W₀.heap 0x100 0x100 ∧
      GlobalProtectedCut (IsRefAt W₀.heap) ext Lf W₀.heap 0x100 ∧ IsRefAt W₀.heap 0x100 ∧
      ¬ LeanRepr.boxed W₃.heap (⟨3⟩ : InSlot) 0x100 := by
  refine ⟨frame_cut E, ⟨by decide, (gO (-2) 3).1, 16, rfl⟩, Reachable.root ⟨rfl, by decide⟩,
    .root (by decide), ⟨(gO (-2) 3).1, 16, 3, rfl⟩, ?_⟩
  rintro ⟨-, hd, size, h⟩
  rw [W₃_heap] at h
  simp [rH, rl, gO, LeanHeap.ofList, List.lookup] at h

end ScalarSet

/-! ## The Kept device is needed (test 13, `PostSwapApp`)

`RefSTApply.lean`'s `PostSwapDrop` full-frame run as the code of a
one-entry table, applied by `lean_apply_1(f, x)`: `f` (`0x180`) a
persistent closure of the code at `0x6000` (arity 1, nothing captured),
whose release is a drop that writes nothing; `x` (`0x100`) a persistent
ref holding the box `c` (`0x40`, at `-1`), passed owned. One reference
to `c` is outside the call, acquired with its increment pending (the
ledger `LZ`), so `c`'s count is that reference and `x`'s edge, less
one, and before the exchange `c` is kept by `x`'s edge (balance `0`).
The code exchanges `x`'s word for `lean_box(0)` (`1`), taking `x`'s
reference to `c`, drops `c` (its count `1`, so `c` is deleted), and
drops `x` (persistent, nothing written). The exchange cuts `c`'s only
kept path, so the Kept device fails, and the deletion of `c`, an
exterior root off the entry's refs, falsifies both frames and the
representation reading `c`'s presence. `ExecI` is a hand-written
transcript. -/

namespace PostSwapApp

/-- The box `c`, at the multi-threaded count `1`. -/
def cO : Obj := (⟨-1, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The persistent ref `x`, holding `c`. -/
def xR : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

/-- It, holding `lean_box(0)`. -/
def xR' : Obj := (xR.1, .sealed .ref 16 [1])

/-- The persistent closure `f`: the code at `0x6000`, arity 1, nothing
captured. -/
def fP : Obj := (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x6000 1 [])

def zl (b : Obj) : List (Nat × Obj) := [(0x40, cO), (0x100, b), (0x180, fP)]

/-- The heaps of the run before `c`'s deletion, `x`'s object `b`. -/
def zH (b : Obj) : LeanHeap := .ofList (zl b)

theorem zH_some {b : Obj} {y : Nat} {o : Obj} (h : zH b y = some o) :
    (y = 0x40 ∧ o = cO) ∨ (y = 0x100 ∧ o = b) ∨ (y = 0x180 ∧ o = fP) := by
  simp only [zH, zl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem zH_set (b b' : Obj) : (zH b).set 0x100 b' = zH b' := by
  funext y
  unfold LeanHeap.set
  split
  · next h => subst h; rfl
  · next h =>
    have b3 : (y == 0x100) = false := beq_false_of_ne h
    simp [zH, zl, LeanHeap.ofList, List.lookup, b3]

def zblocks : List (Nat × Nat) := [(0x40, 16), (0x100, 16), (0x180, fP.extent)]

/-- At the application's start, which is the code's entry (the release
writes nothing). -/
def Z₀ : AllocView := ⟨zH xR, [], zblocks⟩

def zd₀ : ByteReader := readerOf (zl xR)

/-- After the exchange: `x` holds `lean_box(0)`. -/
def Z₁ : AllocView := { Z₀ with heap := Z₀.heap.set 0x100 xR' }

def zd₁ : ByteReader := writeBytes zd₀ 0x100 xR'.encode

/-- After the drop of `c`: freed, its block with it. -/
def Z₂ : AllocView :=
  { Z₁ with
    heap := Z₁.heap.erase 0x40
    blocks := Z₁.blocks.filter fun b => b.1 ∉ [0x40] }

theorem Z₁_heap : Z₁.heap = zH xR' := zH_set _ _

/-- The ledger: the reference to `c` outside the call, its increment
pending. -/
def LZ : List InFlight := [.incPending 0x40]

/-- The references outside the call: the other thread's to `c`, all of
them the base. -/
def extZ : Nat → Nat := heldOf [(0x40, 1)]

def BZ : Nat → Nat := heldOf [(0x40, 1)]

abbrev G₀ : Nat → Prop := fun _ => False

/-- After the exchange: the call holding `x`'s token and `x`'s reference
to `c`. -/
def tZ : CallState :=
  ⟨Z₁, zd₁, fun q => argRefs [0x100] q + xR.2.refs.count q - (ObjBody.sealed .ref 16 [1]).refs.count q,
    [], []⟩

/-- After the drop of `c`. -/
def uZ₁ : CallState := ⟨Z₂, zd₁, fun q => tZ.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After the drop of `x`'s token. -/
def uZ₂ : CallState := ⟨Z₂, zd₁, fun q => uZ₁.held q - if q = 0x100 then 1 else 0, [], []⟩

def zIo : ICallObs := ⟨[.refSwap .swap 0x100 tZ, .own uZ₁, .own uZ₂], none⟩

/-- **`Ref.set x (lean_box 0)` with `x` passed owned**: the one execution
`zIo` from the entry at `Z₀` and `zd₀`, returning `box 0`. -/
def zSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = [0x100] ∧ V = Z₀ ∧ rd = zd₀ ∧ io = zIo ∧ out = .ok (box 0, Z₂, zd₁)

def zSpecs : CodeSpecs := fun fn => if fn = 0x6000 then some zSpec else none

theorem writes : WritesOnly zd₀ zd₁ 0x100 xR.extent := fun x hx =>
  writeBytes_writesOnly zd₀ 0x100 _ x (by
    have : xR'.encode.length = 16 := by decide
    have : xR.extent = 16 := by decide
    omega)

/-- The exchange of `c` for `lean_box(0)` on the atomic path (a persistent
receiver). -/
theorem effect : RefSwapEffect A G₀ .swap (CallState.entry [0x100] Z₀ zd₀) 0x100 tZ :=
  ⟨xR, 16, 0x40, 1, zd₁, .root (.inl (by decide)), rfl, rfl, ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inl (by decide))⟩,
    fun q => by simp [show ObjBody.refs (.sealed .ref 16 [1]) = [] by decide],
    writes, by decide, rfl⟩

/-- `c`'s deletion at the multi-threaded count 1. -/
theorem delc : Deletion Z₁.heap 0x40 [0x40] (Z₁.heap.erase 0x40) where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨_, rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    have hc' : zH xR' c = some o := by rw [← Z₁_heap]; exact hc
    rcases zH_some hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  absent c hc := by
    show (if c = 0x40 then none else Z₁.heap c) = none
    split
    · rfl
    · exact hc

theorem decc : DecRef 0x40 Z₁ zd₁ (.ok (Z₂, zd₁)) :=
  ⟨cO, rfl, by
    rw [show decRef cO.1.rc = none by decide]
    refine ⟨[0x40], _, delc, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    have hc'' : Z₁.heap c = some o' := by
      have : c ≠ 0x40 := by rintro rfl; cases hc'
      simpa [LeanHeap.erase, this] using hc'
    rw [hc] at hc''; cases hc''; exact absurd rfl hne⟩

theorem taskFreeC : TaskFree Z₁.heap 0x40 := fun c _ o ho _ => by
  have ho' : zH xR' c = some o := by rw [← Z₁_heap]; exact ho
  rcases zH_some ho' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem taskFreeX : TaskFree Z₂.heap 0x100 := fun c _ o ho _ => by
  simp only [Z₂, LeanHeap.erase] at ho
  split at ho
  · cases ho
  · have ho' : zH xR' c = some o := by rw [← Z₁_heap]; exact ho
    rcases zH_some ho' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

/-- The drop of the persistent `x` changes nothing. -/
theorem decx : DecRef 0x100 Z₂ zd₁ (.ok (Z₂, zd₁)) :=
  ⟨xR', by simp [Z₂, Z₁, LeanHeap.erase, LeanHeap.set], by
    rw [show decRef xR'.1.rc = some 0 by decide]
    exact (ite_eq_left_of_eq_true _ _ (eq_true (by decide : (0 : Int) = xR'.1.rc))).mpr ⟨rfl, rfl⟩⟩

theorem uZ₂_held : uZ₂.held = resultRefs (box 0) := funext fun q => by
  show (argRefs [0x100] q + xR.2.refs.count q - (ObjBody.sealed .ref 16 [1]).refs.count q -
      (if q = 0x40 then 1 else 0)) - (if q = 0x100 then 1 else 0) = resultRefs (box 0) q
  rw [show xR.2.refs = [0x40] by decide, show (ObjBody.sealed .ref 16 [1]).refs = [] by decide]
  have h0 : resultRefs (box 0) q = 0 := by simp [resultRefs, box_isScalar 0]
  rw [h0]
  by_cases h1 : q = 0x40
  · subst h1; decide
  · by_cases h2 : q = 0x100
    · subst h2; decide
    · simp [argRefs, h1, h2, Ne.symm h1, Ne.symm h2]

theorem run {E : RuntimeEnv A} : IRun E G₀ (CallState.entry [0x100] Z₀ zd₀) zIo.events uZ₂ :=
  .refSwap effect (.own (.drop (show 0 < tZ.held 0x40 by decide) taskFreeC decc)
    (.own (.drop (show 0 < uZ₁.held 0x100 by decide) taskFreeX decx) (.nil _)))

/-- **The code is legal among other threads**: its one execution is
sequential with its exchange, and ends as `ICallPost` asks. -/
theorem legal (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    zSpec.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨trivial, fun _ h => nomatch h⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, uZ₂, run, rfl, rfl, uZ₂_held, rfl, rfl⟩, by decide⟩

theorem legalLaidX (E : RuntimeEnv A) : CodeSpecs.LegalLaidX E zSpecs := by
  intro fn spec h args V rd _ _ _ _ _
  simp only [zSpecs] at h
  split at h
  · cases h; exact (legal E args V rd).legalX
  · cases h

theorem hSG : ∀ fn spec, zSpecs fn = some spec → ∀ q, spec.globals q → G₀ q := by
  intro fn spec h q hq
  simp only [zSpecs] at h
  split at h
  · cases h; exact hq
  · cases h

/-- The release of the persistent `f` writes nothing. -/
theorem decf : DecRef 0x180 Z₀ zd₀ (.ok (Z₀, zd₀)) :=
  ⟨fP, rfl, by
    rw [show decRef fP.1.rc = some 0 by decide]
    exact (ite_eq_left_of_eq_true _ _ (eq_true (by decide : (0 : Int) = fP.1.rc))).mpr ⟨rfl, rfl⟩⟩

/-- **The application**: the persistent `f` released (nothing written),
then the code's execution `zIo`. -/
theorem applyZ (E : RuntimeEnv A) : Apply zSpecs E 0x180 [0x100] Z₀ zd₀ (.ok (box 0, Z₂, zd₁)) := by
  refine ⟨by simp, ?_⟩
  have ho : Z₀.heap 0x180 = some (fP.1, .closure 0x6000 1 []) := rfl
  have hc : applyCase ([] : List Nat).length 1 [0x100].length = .exact := by decide
  show ApplyAux zSpecs E (1 + 1) 0x180 [0x100] Z₀ zd₀ _
  rw [applyAux_closure ho (by decide), hc]
  refine ⟨zSpec, rfl, Z₀, zd₀, ⟨fP.1, 0x6000, 1, [], ho, ?_⟩, trivial,
    ⟨zIo, show [0x100] = [0x100] ∧ Z₀ = Z₀ ∧ zd₀ = zd₀ ∧ zIo = zIo ∧ _ = _ from
      ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  exact ⟨Z₀, zd₀, by rw [show (ObjBody.closure 0x6000 1 []).refs = [] by decide]; exact IncEach.nil _ _,
    decf⟩

theorem wf : Z₀.WF A zd₀ := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ Z₀.blocks, ((LeanHeap.ofList (zl xR) b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ zl xR, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (zl xR) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [Z₀] at hq

theorem storage (args : List Nat) : DropStorage Z₀ (fun q => 0 < argRefs args q ∨ G₀ q) :=
  fun c _ o ho hl => by
    rcases zH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
    · exact absurd hl (by decide)
    · exact absurd hl (by decide)

theorem readsLaid (args : List Nat) : (CallState.entry args Z₀ zd₀).ReadsLaid A G₀ [] :=
  CallState.ReadsLaid.of_laid wf.laid (storage args) (fun _ h => by cases h) fun _ h => by cases h

/-- Before the exchange `c` is kept by `x`'s edge (`x` untracked). -/
theorem kept_c : Kept BZ LZ [] Z₀.heap 0x40 :=
  .edge (y := 0x100) (.untracked rfl (by decide)) rfl (by decide) (by simp) (by decide)

/-- **`CallReads` at every entry on `Z₀`**: the ledger's one entry, about
`c`, is about a kept object. -/
theorem reads (args : List Nat) : CallReads G₀ BZ LZ [] (CallState.entry args Z₀ zd₀) where
  cleanSource e he _ _ := by
    simp only [LZ, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [LZ] at h
  target e he c _ hc o _ _ := by
    simp only [LZ, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr kept_c

/-- `c` is not kept after the exchange: no edge to it remains, and its
balance `1 - 1` funds no root. -/
theorem not_kept : ¬ Kept BZ LZ [] Z₁.heap 0x40 := fun h => by
  rw [Z₁_heap] at h
  cases h with
  | root _ hb => exact absurd hb (by decide)
  | untracked ho hu =>
    rcases zH_some ho with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd hu (by decide)
    · cases h
    · cases h
  | edge _ hy hlt _ _ =>
    rcases zH_some hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (by decide)

/-- **The code's state over the global invariant** at its entry. -/
theorem callGlobal : CallGlobal extZ (LZ ++ []) [] (CallState.entry [0x100] Z₀ zd₀) [] where
  inv := by
    have hh : (fun q => extZ q + (CallState.entry [0x100] Z₀ zd₀).held q) =
        heldOf [(0x40, 1), (0x100, 1)] :=
      funext fun q => by
        show extZ q + argRefs [0x100] q = _
        by_cases h1 : q = 0x40
        · subst h1; decide
        · by_cases h2 : q = 0x100
          · subst h2; decide
          · simp [extZ, heldOf, List.lookup, argRefs, beq_false_of_ne h1, beq_false_of_ne h2,
              Ne.symm h2]
    rw [hh]
    exact ⟨globalCount_of_check (l := zl xR) (by decide), fun _ h => nomatch h⟩
  skips := UntrackedSkips.nil _
  objs c o ho := by
    rcases zH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by unfold RcRange; decide, by decide⟩
  raw_pending _ h := nomatch h
  raw_pos _ h := nomatch h
  raw_free _ h := nomatch h
  raw_nodup := List.nodup_nil
  resv_pending _ h := nomatch h
  resv_nodup := List.nodup_nil
  resv_raw _ h := nomatch h

theorem held_eq : (fun q => extZ q + argRefs (0x180 :: [0x100]) q) =
    heldOf [(0x40, 1), (0x100, 1), (0x180, 1)] := funext fun q => by
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x100
  · subst h2; decide
  by_cases h3 : q = 0x180
  · subst h3; decide
  simp [extZ, heldOf, List.lookup, argRefs, beq_false_of_ne h1, beq_false_of_ne h2,
    beq_false_of_ne h3, Ne.symm h2, Ne.symm h3]

/-- The application's entry invariant. -/
theorem inv : GlobalInv Z₀ (fun q => extZ q + argRefs (0x180 :: [0x100]) q) (LZ ++ []) [] := by
  rw [held_eq]
  exact ⟨globalCount_of_check (l := zl xR) (by decide), fun _ h => nomatch h⟩

/-- **The Kept device fails on `LZ`**: at the code's entry, in the
admissible context (`callGlobal`, `reads`), the exchange cuts `c`'s only
kept path. -/
theorem not_keepsKept : ¬ CodeSpecs.SwapsKeepKept (A := A) zSpecs BZ LZ [] := fun h => by
  have hs := h 0x6000 zSpec rfl [0x100] Z₀ zd₀ G₀ extZ [] [] [] (by decide) (fun _ h => h.elim)
    (fun _ => Nat.le_refl _) callGlobal (UntrackedResets.nil _) (reads _) (fun _ h => h)
    (readsLaid _) trivial zIo
    (.ok (box 0, Z₂, zd₁)) ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact not_kept (hs.1 (.incPending 0x40) (List.mem_singleton_self _) rfl _ rfl (by decide) kept_c)

/-- The value read at `w`: an object is there. -/
structure Presence where

/-- `w` holds an object: the instance reads `w`'s presence, in its
footprint. -/
instance : LeanRepr Presence where
  repr _ _ _ := False
  boxed H _ w := ¬ IsScalar w ∧ (H w).isSome

instance : LeanRepr.Local Presence where
  frame {H H' x w} hfp hx := by
    obtain ⟨hns, ha⟩ := hx
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨hd', ho', -, -⟩ := (hfp w (Reachable.root ⟨rfl, hns⟩)).some
      (show H w = some (o.1, o.2) from ho)
    exact ⟨hns, by rw [ho']; rfl⟩

/-- `c`'s footprint is `c`: it has no field. -/
theorem footprint_c {a : Nat} (h : Footprint Z₀.heap 0x40 a) : a = 0x40 := by
  unfold Footprint at h
  induction h with
  | root h => exact h.1
  | edge _ ho hm ih =>
    subst ih
    rw [show Z₀.heap 0x40 = some cO from rfl] at ho
    cases ho
    rw [show cO.2.refs = [] by decide] at hm
    exact absurd hm List.not_mem_nil

theorem not_ref_c : ¬ IsRefAt Z₀.heap 0x40 := fun ⟨_, _, _, h⟩ => by
  rw [show Z₀.heap 0x40 = some cO from rfl] at h
  simp [cO] at h

/-- **Test 13, `Apply.keeps_repr_global_cut`'s Kept device is needed**:
the table is legal at the layout with exchanges admitted, the
application's entry invariant, `CallReads`, layout and base bound hold,
the application returns, and the footprint of `c`'s presence is `{c}`,
an exterior root of the cut part off the entry's refs; the device fails
(`not_keepsKept`), and `c` is deleted, so the cut frame, the full frame
and the representation fail. -/
theorem test13 (E : RuntimeEnv A) :
    CodeSpecs.LegalLaidX E zSpecs ∧
      GlobalInv Z₀ (fun q => extZ q + argRefs (0x180 :: [0x100]) q) (LZ ++ []) [] ∧
      CallReads G₀ BZ LZ [] (CallState.entry (0x180 :: [0x100]) Z₀ zd₀) ∧
      (CallState.entry (0x180 :: [0x100]) Z₀ zd₀).ReadsLaid A G₀ [] ∧ (∀ q, BZ q ≤ extZ q) ∧
      Apply zSpecs E 0x180 [0x100] Z₀ zd₀ (.ok (box 0, Z₂, zd₁)) ∧
      (∀ a, Footprint Z₀.heap 0x40 a →
        GlobalProtectedCut (IsRefAt Z₀.heap) extZ LZ Z₀.heap a ∧ ¬ IsRefAt Z₀.heap a) ∧
      LeanRepr.boxed Z₀.heap (⟨⟩ : Presence) 0x40 ∧
      ¬ CodeSpecs.SwapsKeepKept (A := A) zSpecs BZ LZ [] ∧
      ¬ GlobalFrameCut (IsRefAt Z₀.heap) extZ LZ [] Z₀ zd₀ Z₂ zd₁ ∧
      ¬ GlobalFrame extZ LZ [] Z₀ zd₀ Z₂ zd₁ ∧
      ¬ LeanRepr.boxed Z₂.heap (⟨⟩ : Presence) 0x40 := by
  refine ⟨legalLaidX E, inv, reads _, readsLaid _, fun _ => Nat.le_refl _, applyZ E,
    fun a ha => ?_, ⟨by decide, rfl⟩, not_keepsKept, fun h => ?_, fun h => ?_,
    fun ⟨_, h⟩ => absurd h (by decide)⟩
  · obtain rfl := footprint_c ha
    exact ⟨.root (by decide), not_ref_c⟩
  · have := h.shape 0x40 (.root (by decide)) not_ref_c
    unfold SameShape at this
    revert this; decide
  · have := h.shape 0x40 (.root (by decide))
    unfold SameShape at this
    revert this; decide

end PostSwapApp

/-! ## The operations-only branch of `Apply.keeps_repr_global_or` -/

/-- **The operations-only branch**: the identity closure applied to
`lean_box(3)`, the table legal at the layout with exchanges admitted and
its exchange-free disjunct from `OpsOnly`
(`CodeSpecs.LegalLaidX.legalLaid_of_opsOnly`); the scalar's
representation is kept. -/
example (E : RuntimeEnv A) :
    LeanRepr.boxed (idView.freeObj 0x40).heap (3 : UInt8) (box 3) := by
  have hX : CodeSpecs.LegalLaidX E idSpecs := CallGlobal.idSpecs_legalLaid.legalLaidX
  exact Apply.keeps_repr_global_or (B := fun _ => 0) (L := []) (K := []) (D := []) (resv := [])
    hX (E.packable_of_le (by decide)) CallGlobal.idSpecs_globals (fun _ h => h.elim)
    (fun _ => Nat.zero_le _)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; decide)
    (CallState.ReadsLaid.of_laid (resv := []) CallGlobal.id_entry3.wf.laid CallGlobal.id_entry3.storage
      (fun _ h => by cases h) fun _ h => by cases h) CallGlobal.id_inv
    (UntrackedSkips.nil _) (CallGlobal.rcRange_of_wf CallGlobal.id_entry3.wf) CallReads.nil
    (CallGlobal.id_apply E _)
    (.inr ⟨hX.legalLaid_of_opsOnly idSpecs_opsOnly, fun _ ha =>
      Footprint.globalProtected (L := []) (fun hns => absurd (box_isScalar 3) hns)
        (fun _ _ _ he => absurd he List.not_mem_nil) ha⟩) rfl

end LeanObjectModelTests.RefSTApply2
