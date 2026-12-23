/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.FreshSwap
import LeanObjectModelTests.CallGlobal

/-!
# Thunks with ref exchanges over the global invariant (REFST-APPLY-2b)

Tests of `LeanObjectModel/ThunkGlobalX.lean`.

- **(b) `ForceFresh`**: forcing a thunk whose closure runs
  `FreshSwap.lean`'s code on `lean_box(0)`, which allocates a ref and
  exchanges its word: `ThunkForce.globalFrame_cut` with every premise
  discharged, over a nonempty ledger with a kept target, the exchanged
  ref absent at the forcing's entry. The test is conditional on
  `E.Fresh p 16`, as `RefSTApply2`'s `CutFrom` is: freshness of the
  block the code allocates is a property of the allocator environment
  `E`, which the test quantifies over, not of the fixture's view.
- **(c) `KeptAcross`**: `lean_thunk_get_own` on a thunk whose code
  exchanges its global ref `q`'s word, beside a kept target `k`, present
  at the entry, kept by another ref `x`'s edge alone:
  `ThunkGetOwn.globalFrame_cut` with every premise discharged, the Kept
  device carrying `k` across the actual exchange, and the full frame off
  the thunk failing at `q`.
- **(a) `OverFresh`**: an over-application across two code entries: the
  first code allocates a ref `p` and a closure `g` with `p` fixed, the
  second, `g`'s, exchanges `p`'s word: `Apply.globalFrame_cut` with
  every premise discharged, `p` absent at the application's entry and a
  ref at the second code's entry. Conditional on the freshness of the
  two blocks, for the reason given for (b).
-/

namespace LeanObjectModelTests.RefSTThunk

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallGlobal (rcRange_of_wf)
open LeanObjectModelTests.RefSTApply.CutFrom (Va gS3)
open LeanObjectModelTests.MarkEvent.SwapLiftST (gS)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## (b) Forcing through a fresh ref's exchange (`ForceFresh`)

An unforced thunk `t` (`0xC0`, at count 1, the caller's reference)
whose closure `c` (`0x80`) is persistent, onto the code at `0x7000`
(arity 1, nothing captured): forcing it applies `c` to `lean_box(0)`,
which is `FreshSwap.lean`'s code at its entry, allocating the ref `p`
(`0x100`) holding `lean_box(0)`, exchanging it for `lean_box(1)` and
returning `p`, stored as the thunk's value. Beside them the box `k`
(`0x40`, at the multi-threaded count 2): one reference to it is another
thread's, outside, the other a pending drop (the ledger `L`), so `k` is
a kept target. The table is the code at its one execution from the
cleared view, the block at `p` fresh in the environment (`E.Fresh`, a
hypothesis: freshness is the allocator environment's property, not the
view's), with the allocation's budget of 16 bytes. -/

namespace ForceFresh

/-- The kept target `k`: a box at the multi-threaded count 2. -/
def kO : Obj := (⟨-2, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The persistent closure `c`: the code at `0x7000`, arity 1. -/
def cP : Obj := (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x7000 1 [])

/-- The unforced thunk `t`, its closure `c`. -/
def tO : Obj := (thunkHdr, .sealed .thunk 24 [0, 0x80])

def fl : List (Nat × Obj) := [(0x40, kO), (0x80, cP), (0xC0, tO)]

def V₀ : AllocView := ⟨.ofList fl, [], [(0x40, 16), (0x80, cP.extent), (0xC0, 24)]⟩

def rd₀ : ByteReader := readerOf fl

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) :
    (c = 0x40 ∧ o = kO) ∨ (c = 0x80 ∧ o = cP) ∨ (c = 0xC0 ∧ o = tO) := by
  simp only [V₀, fl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem wf : V₀.WF A rd₀ := by
  have hok : HeapListOK A fl := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₀_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

/-- The ledger: another thread's pending drop of `k`. -/
def L : List InFlight := [.decPending 0x40]

/-- The references outside: the other thread's to `k`, the caller's to `t`. -/
def ext : Nat → Nat := heldOf [(0x40, 1), (0xC0, 1)]

def B : Nat → Nat := fun _ => 0

/-- `k` is a funded root on `L`, on any heap. -/
theorem keptK (H : LeanHeap) : Kept B L [] H 0x40 :=
  .root List.not_mem_nil (by decide)

theorem reads {G : Nat → Prop} (s : CallState) : CallReads G B L [] s where
  cleanSource e he _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [L] at h
  target e he c _ hc _ _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr (keptK _)

theorem keptOff : ThunkKeptOff B L [] 0xC0 V₀ := fun _ _ _ _ x hx _ _ _ _ _ => by
  simp only [L, List.mem_singleton] at hx; subst hx; exact keptK _

/-- The caller's roots: the thunk. -/
abbrev R : Nat → Prop := (· = 0xC0)

theorem storage {G : Nat → Prop} : DropStorage V₀ G := fun c _ o ho _ => by
  rcases V₀_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
  · exact ⟨show (0x80, cP.extent) ∈ V₀.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩

theorem readsLaid : (CallState.entry [] V₀ rd₀).ReadsLaid A R [] :=
  CallState.ReadsLaid.of_laid (resv := []) wf.laid storage (fun _ h => by cases h)
    fun _ h => by cases h

/-- The entry invariant: `k`'s count 2 is its reference outside and the
pending drop; `t`'s 1 the caller's; `c` persistent. -/
theorem inv : GlobalInv V₀ ext (L ++ []) [] :=
  ⟨globalCount_of_check (l := fl) (by decide), fun _ h => nomatch h⟩

theorem callGlobal : CallGlobal ext L [] (CallState.entry [] V₀ rd₀) [] :=
  CallGlobal.entry_laid readsLaid (inv.congr_held fun q => by
    show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) (UntrackedSkips.nil _)
    (rcRange_of_wf wf)

/-- The cleared view and bytes: the code's entry. -/
abbrev Vc : AllocView := V₀.setThunk 0xC0 thunkHdr 24 0 0

def rdc : ByteReader := writeBytes rd₀ (0xC0 + 16) (leBytes 8 0)

theorem Vc_heap {c : Nat} {o : Obj} (h : Vc.heap c = some o) :
    (c = 0x40 ∧ o = kO) ∨ (c = 0x80 ∧ o = cP) ∨
      (c = 0xC0 ∧ o = (thunkHdr, .sealed .thunk 24 [0, 0])) := by
  simp only [AllocView.setThunk, LeanHeap.set] at h
  split at h
  · next he => cases h; exact .inr (.inr ⟨he, rfl⟩)
  · next he =>
    rcases V₀_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact absurd rfl he

/-- The fresh ref's address. -/
abbrev p : Nat := 0x100

theorem apart : Vc.Apart p 16 := by
  refine ⟨fun a o ho => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rcases Vc_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp [AllocView.setThunk, V₀] at hb
  · simp only [AllocView.setThunk, V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide

theorem absent : Vc.heap p = none := by
  cases h : Vc.heap p with
  | none => rfl
  | some o => rcases Vc_heap h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- The code's end: `FreshSwap`'s exchange from the cleared view. -/
abbrev sEnd : CallState := FreshSwap.swapEnd Vc rdc p

/-- **The code at its one execution**: `FreshSwap`'s, from the cleared
view, its allocation's 16 bytes budgeted. -/
def fSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = [box 0] ∧ V = Vc ∧ rd = rdc ∧ io = FreshSwap.obs Vc rdc p ∧
    out = .ok (p, sEnd.view, sEnd.bytes)
  bound _ _ := 16

def fSpecs : CodeSpecs := fun fn => if fn = 0x7000 then some fSpec else none

theorem legal {E : RuntimeEnv A} (hE : E.Fresh p 16) (xs : List Nat) (V : AllocView)
    (rd : ByteReader) : fSpec.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨trivial, fun _ h => nomatch h⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨(FreshSwap.post E _ ⟨by decide, hE, by decide, apart⟩ absent
      (by unfold Packable; decide) (by decide)).2.1, by decide⟩

theorem legalLaidX {E : RuntimeEnv A} (hE : E.Fresh p 16) : CodeSpecs.LegalLaidX E fSpecs := by
  intro fn spec h args V rd _ _ _ _ _
  simp only [fSpecs] at h
  split at h
  · cases h; exact (legal hE args V rd).legalX
  · cases h

theorem hSG : ∀ fn spec, fSpecs fn = some spec → ∀ q, spec.globals q → R q := by
  intro fn spec h q hq
  simp only [fSpecs] at h
  split at h
  · cases h; exact hq.elim
  · cases h

/-- **The Kept device**: the code's one exchange, of the fresh ref's
scalar word, takes no edge out of it (`CodeSpecs.swapsKeepKept_of_refs`). -/
theorem keepsKept : CodeSpecs.SwapsKeepKept (A := A) fSpecs B L [] := by
  refine CodeSpecs.swapsKeepKept_of_refs fun fn spec h args V rd io out hx => ?_
  simp only [fSpecs] at h
  split at h
  · cases h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    refine ⟨⟨FreshSwap.effect (by decide), fun o ho o' _ a => ?_⟩, trivial⟩
    simp [CallEvent.next, FreshSwap.a₃, AllocView.publish] at ho
    subst ho; simp [show gS.2.refs = [] by decide]
  · cases h

/-- The release of the persistent closure writes nothing. -/
theorem decc : DecRef 0x80 Vc rdc (.ok (Vc, rdc)) :=
  ⟨cP, by simp [AllocView.setThunk, LeanHeap.set, V₀, LeanHeap.ofList, fl]; rfl, by
    rw [show decRef cP.1.rc = some 0 by decide]
    exact (ite_eq_left_of_eq_true _ _ (eq_true (by decide : (0 : Int) = cP.1.rc))).mpr ⟨rfl, rfl⟩⟩

/-- **The application**: the persistent closure released, then the
code's execution. -/
theorem apply (E : RuntimeEnv A) : Apply1 fSpecs E 0x80 (box 0) Vc rdc (.ok (p, sEnd.view, sEnd.bytes)) := by
  refine ⟨by simp, ?_⟩
  have ho : Vc.heap 0x80 = some (cP.1, .closure 0x7000 1 []) := by
    simp [AllocView.setThunk, LeanHeap.set, V₀, LeanHeap.ofList, fl]; rfl
  have hc : applyCase ([] : List Nat).length 1 [box 0].length = .exact := by decide
  show ApplyAux fSpecs E (1 + 1) 0x80 [box 0] Vc rdc _
  rw [applyAux_closure ho (by decide), hc]
  refine ⟨fSpec, rfl, Vc, rdc, ⟨cP.1, 0x7000, 1, [], ho, ?_⟩, trivial,
    ⟨FreshSwap.obs Vc rdc p, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  exact ⟨Vc, rdc, by rw [show (ObjBody.closure 0x7000 1 []).refs = [] by decide]; exact IncEach.nil _ _,
    decc⟩

/-- The forced view: the fresh ref stored in the thunk. -/
abbrev V' : AllocView := sEnd.view.setThunk 0xC0 thunkHdr 24 p 0

def rd' : ByteReader := writeBytes sEnd.bytes (0xC0 + 8) (leBytes 8 p)

/-- **The forcing has an actual return**: `p`, stored in the thunk. -/
theorem force (E : RuntimeEnv A) : ThunkForce fSpecs E 0xC0 V₀ rd₀ (.ok (p, V', rd')) := by
  have hw1 : WritesOnly rd₀ rdc (0xC0 + 16) 8 := by
    have := writeBytes_writesOnly rd₀ (0xC0 + 16) (leBytes 8 0); simpa [rdc] using this
  have hw2 : WritesOnly sEnd.bytes rd' (0xC0 + 8) 8 := by
    have := writeBytes_writesOnly sEnd.bytes (0xC0 + 8) (leBytes 8 p); simpa [rd'] using this
  refine ⟨thunkHdr, 24, 0x80, rfl, by decide, rdc, hw1, writeBytes_bytesAt _ _ _,
    sEnd.view, sEnd.bytes, thunkHdr, apply E, ?_, rfl, hw2, writeBytes_bytesAt _ _ _⟩
  simp [FreshSwap.swapEnd, FreshSwap.a₃, AllocView.publish, Va, AllocView.setThunk, LeanHeap.set, p]

/-- **Test (b)**: forcing the thunk keeps the cut frame off it
(`ThunkForce.globalFrame_cut`, every premise discharged), with the
exchanged ref `p` absent at the forcing's entry and holding
`lean_box(1)` at its return; the kept target `k`, reached by the
reference outside, keeps its shape, and the forcing's one exchange keeps
it kept (`RefSwapKeepsKept` at the actual swap).

Conditional on `hE : E.Fresh p 16`: whether the block at `p` is fresh is
a property of the allocator environment `E`, not of the fixture's view,
so it is a hypothesis here, as in `RefSTApply2`'s `CutFrom`. -/
theorem test_b (E : RuntimeEnv A) (hE : E.Fresh p 16) :
    ThunkForce fSpecs E 0xC0 V₀ rd₀ (.ok (p, V', rd')) ∧
      HeapFrameCut (IsRefAt V₀.heap) (GlobalProtectedOffCut (IsRefAt V₀.heap) 0xC0 ext L V₀.heap)
        [] V₀ rd₀ V' rd' ∧
      V₀.heap p = none ∧ V'.heap p = some gS3 ∧ SameShape V₀.heap V'.heap 0x40 ∧
      Kept B L [] sEnd.view.heap 0x40 := by
  have hf := ThunkForce.globalFrame_cut (R := R) (legalLaidX hE)
    (RuntimeEnv.packable_of_le E (by decide)) hSG (fun g hg => by subst hg; decide)
    (fun _ => Nat.zero_le _) keepsKept readsLaid rfl callGlobal (reads _) keptOff (force E)
  have hk : GlobalProtectedOffCut (IsRefAt V₀.heap) 0xC0 ext L V₀.heap 0x40 :=
    .root ⟨by decide, by decide⟩
  have hnk : ¬ IsRefAt V₀.heap 0x40 := fun ⟨_, _, _, h⟩ => by
    rw [show V₀.heap 0x40 = some kO from rfl] at h
    simp [kO] at h
  refine ⟨force E, hf, rfl, ?_, hf.shape 0x40 hk hnk, ?_⟩
  · simp [FreshSwap.swapEnd, FreshSwap.a₃, AllocView.publish, AllocView.setThunk, LeanHeap.set, p]
  · exact (FreshSwap.effect (V := Vc) (rd := rdc) (by decide)).keepsKept_of_refs
      (fun o ho o' _ a => by
        simp [FreshSwap.a₃, AllocView.publish] at ho
        subst ho; simp [show gS.2.refs = [] by decide])
      (.decPending 0x40) List.mem_cons_self rfl kO
      (by simp [FreshSwap.a₃, AllocView.publish, Va, AllocView.setThunk, LeanHeap.set, V₀,
        LeanHeap.ofList, fl, InFlight.target, p])
      (by decide) (keptK _)

end ForceFresh

/-! ## (c) A kept target carried across another ref's exchange (`KeptAcross`)

An unforced thunk `t` (`0xC0`, the caller's reference) whose closure `c`
(`0x80`) is persistent, onto the code at `0x7000` (arity 1, nothing
captured), which declares the persistent ref `q` (`0x140`, holding
`lean_box(0)`) its one global and exchanges `q`'s word for
`lean_box(1)` on the atomic path, returning `lean_box(0)`. Beside them
the box `k` (`0x40`, at the multi-threaded count 1) held by the
persistent ref `x` (`0x100`): the one reference outside to `k` is
another thread's, its increment pending (the ledger `L`), so `k`'s
balance funds no root and `k` is kept by `x`'s edge alone. `k` and `x`
are present at the entry, the run keeps them, and another ref, `q`, is
exchanged: `lean_thunk_get_own` (`ThunkGetOwn.globalFrame_cut`) with the
Kept device discharged at a ledger entry it constrains. -/

namespace KeptAcross

/-- The kept target `k`: a box at the multi-threaded count 1. -/
def kO : Obj := (⟨-1, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The persistent ref `x`, holding `k`. -/
def xR : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0x40])

/-- It, holding `lean_box(0)` (a heap without `x`'s edge). -/
def xR' : Obj := (xR.1, .sealed .ref 16 [1])

/-- The persistent ref `q`, holding `lean_box(0)`. -/
def qR : Obj := (⟨0, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [1])

/-- It, holding `lean_box(1)`: after the exchange. -/
def qR' : Obj := (qR.1, .sealed .ref 16 [3])

/-- The persistent closure `c`: the code at `0x7000`, arity 1. -/
def cP : Obj := (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x7000 1 [])

/-- The unforced thunk `t`, its closure `c`. -/
def tO : Obj := (thunkHdr, .sealed .thunk 24 [0, 0x80])

def fl : List (Nat × Obj) := [(0x40, kO), (0x80, cP), (0xC0, tO), (0x100, xR), (0x140, qR)]

def V₀ : AllocView :=
  ⟨.ofList fl, [], [(0x40, 16), (0x80, cP.extent), (0xC0, 24), (0x100, 16), (0x140, 16)]⟩

def rd₀ : ByteReader := readerOf fl

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) :
    (c = 0x40 ∧ o = kO) ∨ (c = 0x80 ∧ o = cP) ∨ (c = 0xC0 ∧ o = tO) ∨ (c = 0x100 ∧ o = xR) ∨
      (c = 0x140 ∧ o = qR) := by
  simp only [V₀, fl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr (.inl ⟨by simpa using he, rfl⟩))
      · split at h
        · next he => cases h; exact .inr (.inr (.inr (.inl ⟨by simpa using he, rfl⟩)))
        · split at h
          · next he => cases h; exact .inr (.inr (.inr (.inr ⟨by simpa using he, rfl⟩)))
          · cases h

theorem wf : V₀.WF A rd₀ := by
  have hok : HeapListOK A fl := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₀_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

/-- The ledger: another thread's increment of `k`, pending. -/
def L : List InFlight := [.incPending 0x40]

/-- The references outside: the other thread's to `k`, the caller's to
`t` and to the global `q`. -/
def ext : Nat → Nat := heldOf [(0x40, 1), (0xC0, 1), (0x140, 1)]

/-- The base: the other thread's reference to `k`. -/
def B : Nat → Nat := heldOf [(0x40, 1)]

theorem hB : ∀ q, B q ≤ ext q := fun q => by
  by_cases h : q = 0x40
  · subst h; decide
  · simp [B, heldOf, List.lookup, beq_false_of_ne h]

/-- **`k` is kept by `x`'s edge** on any heap with `x` holding it. -/
theorem keptK {H : LeanHeap} (h : H 0x100 = some xR) : Kept B L [] H 0x40 :=
  .edge (y := 0x100) (.untracked h (by decide)) h (by decide) (by simp) (by decide)

/-- The heap with `x`'s edge cleared. -/
abbrev Hx : LeanHeap := V₀.heap.set 0x100 xR'

theorem Hx_some {c : Nat} {o : Obj} (h : Hx c = some o) :
    (c = 0x40 ∧ o = kO) ∨ (c = 0x80 ∧ o = cP) ∨ (c = 0xC0 ∧ o = tO) ∨ (c = 0x100 ∧ o = xR') ∨
      (c = 0x140 ∧ o = qR) := by
  simp only [Hx, LeanHeap.set] at h
  split at h
  · next he => cases h; exact .inr (.inr (.inr (.inl ⟨he, rfl⟩)))
  · next he =>
    rcases V₀_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact absurd rfl he
    · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))

/-- **Non-vacuity: `x`'s edge is what keeps `k`**: on the heap with it
cleared, `k` is not kept (its balance `1 - 1` funds no root). -/
theorem not_kept_Hx : ¬ Kept B L [] Hx 0x40 := fun h => by
  cases h with
  | root _ hb => exact absurd hb (by decide)
  | untracked ho hu =>
    rcases Hx_some ho with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd hu (by decide)
    all_goals cases h
  | edge _ hy hlt _ _ =>
    rcases Hx_some hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact absurd hlt (by decide)

theorem reads {G : Nat → Prop} (args : List Nat) :
    CallReads G B L [] (CallState.entry args V₀ rd₀) where
  cleanSource e he _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [L] at h
  target e he c _ hc _ _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr (keptK rfl)

theorem keptOff : ThunkKeptOff B L [] 0xC0 V₀ := fun _ _ _ _ x hx _ _ _ _ _ => by
  simp only [L, List.mem_singleton] at hx; subst hx
  exact keptK (by simp [AllocView.setThunk, LeanHeap.set, V₀, LeanHeap.ofList, fl]; rfl)

/-- The caller's roots: the thunk and the global `q`. -/
abbrev R : Nat → Prop := fun g => g = 0xC0 ∨ g = 0x140

theorem storage {G : Nat → Prop} : DropStorage V₀ G := fun c _ o ho _ => by
  rcases V₀_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
  · exact ⟨show (0x80, cP.extent) ∈ V₀.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
  · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
  · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩

theorem readsLaid : (CallState.entry [] V₀ rd₀).ReadsLaid A R [] :=
  CallState.ReadsLaid.of_laid (resv := []) wf.laid storage (fun _ h => by cases h)
    fun _ h => by cases h

/-- The entry invariant: `k`'s count 1 is `x`'s edge, its increment
pending; `t`'s 1 the caller's; `c`, `x` and `q` persistent. -/
theorem inv : GlobalInv V₀ ext (L ++ []) [] :=
  ⟨globalCount_of_check (l := fl) (by decide), fun _ h => nomatch h⟩

theorem callGlobal : CallGlobal ext L [] (CallState.entry [] V₀ rd₀) [] :=
  CallGlobal.entry_laid readsLaid (inv.congr_held fun q => by
    show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) (UntrackedSkips.nil _)
    (rcRange_of_wf wf)

/-- The cleared view and bytes: the code's entry. -/
abbrev Vc : AllocView := V₀.setThunk 0xC0 thunkHdr 24 0 0

def rdc : ByteReader := writeBytes rd₀ (0xC0 + 16) (leBytes 8 0)

theorem Vc_q : Vc.heap 0x140 = some qR := by
  simp [AllocView.setThunk, LeanHeap.set, V₀, LeanHeap.ofList, fl]; rfl

/-- The bytes after the exchange. -/
def rdq : ByteReader := writeBytes rdc 0x140 qR'.encode

/-- After the exchange: `q` holds `lean_box(1)`. -/
def tZ : CallState :=
  ⟨{ Vc with heap := Vc.heap.set 0x140 qR' }, rdq,
    fun a => argRefs [box 0] a + qR.2.refs.count a - qR'.2.refs.count a, [], []⟩

theorem writes : WritesOnly rdc rdq 0x140 qR.extent := fun a ha =>
  writeBytes_writesOnly rdc 0x140 _ a (by
    have : qR'.encode.length = 16 := by decide
    have : qR.extent = 16 := by decide
    omega)

/-- **The exchange of `q`'s word** on the atomic path (a persistent
receiver), `q` read as the code's global. -/
theorem effect : RefSwapEffect A (· = 0x140) .swap (CallState.entry [box 0] Vc rdc) 0x140 tZ :=
  ⟨qR, 16, 1, 3, rdq, .root (.inr rfl), Vc_q, rfl, ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inl (by decide))⟩,
    fun _ => by simp [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide],
    writes, by decide, rfl⟩

theorem tZ_held : tZ.held = resultRefs (box 0) := funext fun a => by
  show argRefs [box 0] a + qR.2.refs.count a - qR'.2.refs.count a = resultRefs (box 0) a
  rw [show qR.2.refs = [] by decide, show qR'.2.refs = [] by decide]
  simp only [resultRefs, box_isScalar 0, not_true_eq_false, and_false, ite_false, argRefs,
    List.count_nil, Nat.add_zero, Nat.sub_zero]
  split
  · rfl
  · next h =>
    have hne : a ≠ box 0 := fun e => h (e ▸ box_isScalar 0)
    exact List.count_eq_zero.mpr (by simpa using hne)

def zIo : ICallObs := ⟨[.refSwap .swap 0x140 tZ], none⟩

theorem run {E : RuntimeEnv A} :
    IRun E (· = 0x140) (CallState.entry [box 0] Vc rdc) zIo.events tZ :=
  .refSwap effect (.nil _)

/-- **The code at its one execution**: the exchange of its global `q`'s
word, from the cleared view, returning `lean_box(0)`. -/
def gSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = [box 0] ∧ V = Vc ∧ rd = rdc ∧ io = zIo ∧
    out = .ok (box 0, tZ.view, tZ.bytes)
  globals := (· = 0x140)

def gSpecs : CodeSpecs := fun fn => if fn = 0x7000 then some gSpec else none

theorem legal (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    gSpec.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨trivial, fun _ h => nomatch h⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, tZ, run, rfl, rfl, tZ_held, rfl, rfl⟩, by decide⟩

theorem legalLaidX (E : RuntimeEnv A) : CodeSpecs.LegalLaidX E gSpecs := by
  intro fn spec h args V rd _ _ _ _ _
  simp only [gSpecs] at h
  split at h
  · cases h; exact (legal E args V rd).legalX
  · cases h

theorem hSG : ∀ fn spec, gSpecs fn = some spec → ∀ q, spec.globals q → R q := by
  intro fn spec h q hq
  simp only [gSpecs] at h
  split at h
  · cases h; exact .inr hq
  · cases h

theorem hle : ∀ o, (CallState.entry [box 0] Vc rdc).view.heap 0x140 = some o →
    ∀ o', tZ.view.heap 0x140 = some o' → ∀ a, o.2.refs.count a ≤ o'.2.refs.count a :=
  fun o ho _ _ a => by
    obtain rfl : o = qR := Option.some.inj (ho.symm.trans Vc_q)
    rw [show qR.2.refs = [] by decide]; exact Nat.zero_le _

/-- **The Kept device**: the code's one exchange, of `q`'s scalar word,
takes no edge out of `q` (`CodeSpecs.swapsKeepKept_of_refs`). -/
theorem keepsKept : CodeSpecs.SwapsKeepKept (A := A) gSpecs B L [] := by
  refine CodeSpecs.swapsKeepKept_of_refs fun fn spec h args V rd io out hx => ?_
  simp only [gSpecs] at h
  split at h
  · cases h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨effect, hle⟩, trivial⟩
  · cases h

/-- The release of the persistent closure writes nothing. -/
theorem decc : DecRef 0x80 Vc rdc (.ok (Vc, rdc)) :=
  ⟨cP, by simp [AllocView.setThunk, LeanHeap.set, V₀, LeanHeap.ofList, fl]; rfl, by
    rw [show decRef cP.1.rc = some 0 by decide]
    exact (ite_eq_left_of_eq_true _ _ (eq_true (by decide : (0 : Int) = cP.1.rc))).mpr ⟨rfl, rfl⟩⟩

/-- **The application**: the persistent closure released, then the
code's execution. -/
theorem apply (E : RuntimeEnv A) :
    Apply1 gSpecs E 0x80 (box 0) Vc rdc (.ok (box 0, tZ.view, tZ.bytes)) := by
  refine ⟨by simp, ?_⟩
  have ho : Vc.heap 0x80 = some (cP.1, .closure 0x7000 1 []) := by
    simp [AllocView.setThunk, LeanHeap.set, V₀, LeanHeap.ofList, fl]; rfl
  have hc : applyCase ([] : List Nat).length 1 [box 0].length = .exact := by decide
  show ApplyAux gSpecs E (1 + 1) 0x80 [box 0] Vc rdc _
  rw [applyAux_closure ho (by decide), hc]
  refine ⟨gSpec, rfl, Vc, rdc, ⟨cP.1, 0x7000, 1, [], ho, ?_⟩, trivial,
    ⟨zIo, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  exact ⟨Vc, rdc, by rw [show (ObjBody.closure 0x7000 1 []).refs = [] by decide]; exact IncEach.nil _ _,
    decc⟩

/-- The forced view: `lean_box(0)` stored in the thunk. -/
abbrev V' : AllocView := tZ.view.setThunk 0xC0 thunkHdr 24 (box 0) 0

def rd' : ByteReader := writeBytes tZ.bytes (0xC0 + 8) (leBytes 8 (box 0))

theorem force (E : RuntimeEnv A) : ThunkForce gSpecs E 0xC0 V₀ rd₀ (.ok (box 0, V', rd')) := by
  have hw1 : WritesOnly rd₀ rdc (0xC0 + 16) 8 := by
    have := writeBytes_writesOnly rd₀ (0xC0 + 16) (leBytes 8 0); simpa [rdc] using this
  have hw2 : WritesOnly tZ.bytes rd' (0xC0 + 8) 8 := by
    have := writeBytes_writesOnly tZ.bytes (0xC0 + 8) (leBytes 8 (box 0)); simpa [rd'] using this
  refine ⟨thunkHdr, 24, 0x80, rfl, by decide, rdc, hw1, writeBytes_bytesAt _ _ _,
    tZ.view, tZ.bytes, thunkHdr, apply E, ?_, rfl, hw2, writeBytes_bytesAt _ _ _⟩
  simp [tZ, AllocView.setThunk, LeanHeap.set]

/-- **`lean_thunk_get_own` has an actual return**: the forcing, then the
increment of the scalar result, which writes nothing. -/
theorem getOwn (E : RuntimeEnv A) : ThunkGetOwn gSpecs E 0xC0 V₀ rd₀ (.ok (box 0, V', rd')) := by
  refine ⟨V', rd', ⟨thunkHdr, 24, 0, 0x80, rfl, ?_⟩, ?_⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact force E
  · simp [Inc, box_isScalar 0]

theorem V'_q : V'.heap 0x140 = some qR' := by
  simp [tZ, AllocView.setThunk, LeanHeap.set]

/-- **Test (c)**: `lean_thunk_get_own` on the thunk keeps the cut frame
off it (`ThunkGetOwn.globalFrame_cut`, every premise discharged, the Kept
device at a ledger entry it constrains). The kept target `k`, present at
the entry, is kept by `x`'s edge alone (`not_kept_Hx`); the run's one
exchange, of the other ref `q`'s word, keeps it kept (`RefSwapKeepsKept`
at the actual swap), and `k` keeps its shape. `q`, a ref at the entry
and a root of the cut part, keeps its shape as a ref there but not its
slot word, which the cut frame omits; the full frame off the thunk, which
keeps its whole shape, fails at it. -/
theorem test_c (E : RuntimeEnv A) :
    ThunkGetOwn gSpecs E 0xC0 V₀ rd₀ (.ok (box 0, V', rd')) ∧
      HeapFrameCut (IsRefAt V₀.heap) (GlobalProtectedOffCut (IsRefAt V₀.heap) 0xC0 ext L V₀.heap)
        [] V₀ rd₀ V' rd' ∧
      Kept B L [] V₀.heap 0x40 ∧ ¬ Kept B L [] Hx 0x40 ∧
      Kept B L [] tZ.view.heap 0x40 ∧ SameShape V₀.heap V'.heap 0x40 ∧
      IsRefAt V₀.heap 0x140 ∧
      ¬ HeapFrame (GlobalProtectedOff 0xC0 ext L V₀.heap) [] V₀ rd₀ V' rd' := by
  have hf := ThunkGetOwn.globalFrame_cut (R := R) (legalLaidX E)
    (RuntimeEnv.packable_of_le E (by decide)) hSG (by rintro g (rfl | rfl) <;> decide)
    hB keepsKept readsLaid (.inl rfl) callGlobal (reads _) keptOff (getOwn E)
  have hk : GlobalProtectedOffCut (IsRefAt V₀.heap) 0xC0 ext L V₀.heap 0x40 :=
    .root ⟨by decide, by decide⟩
  have hnk : ¬ IsRefAt V₀.heap 0x40 := fun ⟨_, _, _, h⟩ => by
    rw [show V₀.heap 0x40 = some kO from rfl] at h
    simp [kO] at h
  refine ⟨getOwn E, hf, keptK rfl, not_kept_Hx, ?_, hf.shape 0x40 hk hnk, ⟨qR.1, 16, 1, rfl⟩,
    fun h => ?_⟩
  · exact effect.keepsKept_of_refs hle (.incPending 0x40) List.mem_cons_self rfl kO
      (by simp [AllocView.setThunk, V₀, fl, InFlight.target]; rfl)
      (by decide)
      (keptK (by simp [AllocView.setThunk, V₀, fl]; rfl))
  · have := h.shape 0x140 (.root ⟨by decide, by decide⟩)
    unfold SameShape at this
    rw [show V₀.heap 0x140 = some qR from rfl, V'_q] at this
    revert this; decide

end KeptAcross

/-! ## (a) An over-application across two code entries (`OverFresh`)

The persistent closure `f` (`0x80`, onto the code at `0x7000`, arity 1,
nothing captured) applied to `lean_box(0)` and `lean_box(0)`: an
over-application (`apply_oversat`). Its code, on the first argument,
allocates the single-threaded ref `p` (`0x200`) holding `lean_box(0)`
and then the closure `g` (`0x240`, onto the code at `0x8000`, arity 2,
`p` fixed, `p`'s token moved into it), and returns `g`. `f`'s release
writes nothing, and `g`, applied to the second argument, is exclusive:
it is freed and its fixed `p` passed on (`ReleaseClosure`). `g`'s code
exchanges `p`'s word for `lean_box(1)` on the single-threaded path and
returns `p`. So `p` is absent at the application's entry and a ref at
the second code's entry. Beside them the box `k` (`0x40`, at the
multi-threaded count 2), as in (b), a kept target on a nonempty ledger.
The test is conditional on the freshness of the two blocks the first code
allocates (`E.Fresh p 16`, `E.Fresh g 32`): as in (b), freshness is a
property of the allocator environment `E`, not of the fixture's view. -/

namespace OverFresh

open LeanObjectModelTests.RefSTApply.CutFrom (gS_extent gS_refs refs3 argRefs_box)

/-- The kept target `k`: a box at the multi-threaded count 2. -/
def kO : Obj := (⟨-2, 16, 0, 0⟩, .ctor [] (leBytes 8 7))

/-- The persistent closure `f`: the code at `0x7000`, arity 1. -/
def fP : Obj := (⟨0, 0, 0, Layout.tagClosure⟩, .closure 0x7000 1 [])

def fl : List (Nat × Obj) := [(0x40, kO), (0x80, fP)]

def V₀ : AllocView := ⟨.ofList fl, [], [(0x40, 16), (0x80, fP.extent)]⟩

def rd₀ : ByteReader := readerOf fl

theorem V₀_heap {c : Nat} {o : Obj} (h : V₀.heap c = some o) :
    (c = 0x40 ∧ o = kO) ∨ (c = 0x80 ∧ o = fP) := by
  simp only [V₀, fl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem wf : V₀.WF A rd₀ := by
  have hok : HeapListOK A fl := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V₀_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

/-- The ledger: another thread's pending drop of `k`. -/
def L : List InFlight := [.decPending 0x40]

/-- The references outside: the other thread's to `k`. -/
def ext : Nat → Nat := heldOf [(0x40, 1)]

def B : Nat → Nat := fun _ => 0

/-- `k` is a funded root on `L`, on any heap. -/
theorem keptK (H : LeanHeap) : Kept B L [] H 0x40 :=
  .root List.not_mem_nil (by decide)

theorem reads {G : Nat → Prop} (s : CallState) : CallReads G B L [] s where
  cleanSource e he _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [L] at h
  target e he c _ hc _ _ _ := by
    simp only [L, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr (keptK _)

/-- The caller's roots: none. -/
abbrev R : Nat → Prop := fun _ => False

theorem storage {G : Nat → Prop} : DropStorage V₀ G := fun c _ o ho _ => by
  rcases V₀_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
  · exact ⟨show (0x80, fP.extent) ∈ V₀.blocks by decide, by unfold Packable; decide⟩

theorem readsLaid : (CallState.entry (0x80 :: [box 0, box 0]) V₀ rd₀).ReadsLaid A R [] :=
  CallState.ReadsLaid.of_laid (resv := []) wf.laid storage (fun _ h => by cases h)
    fun _ h => by cases h

theorem held_eq : (fun q => ext q + argRefs (0x80 :: [box 0, box 0]) q) =
    heldOf [(0x40, 1), (0x80, 1)] := funext fun q => by
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x80
  · subst h2; decide
  have h3 : argRefs (0x80 :: [box 0, box 0]) q = 0 := by
    unfold argRefs; split
    · rfl
    · next hs =>
      have : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      simp [Ne.symm h2, Ne.symm this]
  rw [h3]; simp [ext, heldOf, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

/-- The application's entry invariant: `k`'s count 2 is its reference
outside and the pending drop; `f` persistent, the application's. -/
theorem inv : GlobalInv V₀ (fun q => ext q + argRefs (0x80 :: [box 0, box 0]) q) (L ++ []) [] := by
  rw [held_eq]
  exact ⟨globalCount_of_check (l := fl) (by decide), fun _ h => nomatch h⟩

/-- The fresh ref's address. -/
abbrev p : Nat := 0x200

/-- The fresh closure's address. -/
abbrev gA : Nat := 0x240

/-- The closure the first code allocates: `p` fixed, onto `0x8000`. -/
def gC : Obj := fixArgsObj 0x8000 2 [p]

theorem gC_extent : gC.extent = 32 := by decide

/-! ### The first code: allocate `p`, then `g` -/

def rdA : ByteReader := writeBytes rd₀ p gS.encode

def rdB : ByteReader := writeBytes rdA gA gC.encode

/-- After the allocation of `p`'s block. -/
def s₁ : CallState := ⟨Va V₀ p, rd₀, argRefs [box 0], [(p, 16)], []⟩

/-- After the write of the ref's bytes. -/
def s₂ : CallState := ⟨Va V₀ p, rdA, argRefs [box 0], [(p, 16)], []⟩

/-- After `p`'s publication: the call holds `p`. -/
def s₃ : CallState :=
  ⟨(Va V₀ p).publish p gS, rdA,
    fun q => argRefs [box 0] q - gS.2.refs.count q + if q = p then 1 else 0,
    [(p, 16)].erase (p, gS.extent), []⟩

/-- After the allocation of `g`'s block. -/
def s₄ : CallState :=
  ⟨{ s₃.view with pending := (gA, 32) :: s₃.view.pending }, rdA, s₃.held, (gA, 32) :: s₃.raw, []⟩

/-- After the write of the closure's bytes. -/
def s₅ : CallState := ⟨s₄.view, rdB, s₄.held, s₄.raw, []⟩

/-- After `g`'s publication: `p`'s token moved into `g`, the call
holding `g`. -/
def s₆ : CallState :=
  ⟨s₅.view.publish gA gC, rdB, fun q => s₅.held q - gC.2.refs.count q + if q = gA then 1 else 0,
    s₅.raw.erase (gA, gC.extent), []⟩

def io₁ : ICallObs := ⟨[.own s₁, .own s₂, .own s₃, .own s₄, .own s₅, .own s₆], none⟩

theorem apart₁ : V₀.Apart p 16 := by
  refine ⟨fun a o ho => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rcases V₀_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp [V₀] at hb
  · simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide

theorem s₃_heap {c : Nat} {o : Obj} (h : s₃.view.heap c = some o) :
    (c = p ∧ o = gS) ∨ V₀.heap c = some o := by
  simp only [s₃, AllocView.publish, Va] at h
  split at h
  · next he => cases h; exact .inl ⟨he, rfl⟩
  · exact .inr h

theorem apart₂ : s₃.view.Apart gA 32 := by
  refine ⟨fun a o ho => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rcases s₃_heap ho with ⟨rfl, rfl⟩ | ho
    · decide
    · rcases V₀_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp [s₃, AllocView.publish, Va, V₀, gS_extent] at hb
  · simp only [s₃, AllocView.publish, Va, V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide

theorem held₆ : s₆.held = resultRefs gA := funext fun q => by
  show argRefs [box 0] q - gS.2.refs.count q + (if q = p then 1 else 0) - gC.2.refs.count q +
    (if q = gA then 1 else 0) = resultRefs gA q
  rw [show gC.2.refs = [p] from rfl, argRefs_box, gS_refs]
  by_cases h1 : q = p
  · subst h1; decide
  by_cases h2 : q = gA
  · subst h2; decide
  simp [resultRefs, h1, h2, Ne.symm h1]

/-- The first code's run: the two allocations, writes and publications. -/
theorem run₁ {E : RuntimeEnv A} (hE : E.Fresh p 16 ∧ E.Fresh gA 32) :
    IRun E (fun _ => False) (CallState.entry [box 0] V₀ rd₀) io₁.events s₆ :=
  .own (.alloc (n := 16) (p := p) (by unfold Packable; decide) (by decide) (by decide)
      ⟨by decide, hE.1, by decide, apart₁, rfl, fun _ _ => rfl⟩) <|
    .own (.init (p := p) (n := 16) (q := p) (m := gS.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by rw [show gS.encode.length = 16 by decide]; exact Nat.le_refl _)
      (writeBytes_writesOnly rd₀ p _)) <|
    .own (.publish (p := p) (o := gS) (by rw [gS_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [gS_extent]; decide) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl ⟨rfl, rfl, by decide⟩ (fun _ _ h => by cases h)
        (by simp [gS]) (by rw [gS_refs]; simp)) <|
    .own (.alloc (n := 32) (p := gA) (by unfold Packable; decide) (by decide) (by decide)
      ⟨by decide, hE.2, by decide, apart₂, rfl, fun _ _ => rfl⟩) <|
    .own (.init (p := gA) (n := 32) (q := gA) (m := gC.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by rw [show gC.encode.length = 32 by decide]; exact Nat.le_refl _)
      (writeBytes_writesOnly rdA gA _)) <|
    .own (.publish (p := gA) (o := gC)
      (show (gA, gC.extent) ∈ s₅.raw by rw [gC_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [gC_extent]; decide) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl ⟨rfl, rfl⟩ (fun _ _ h => by cases h)
        (by simp [gC, fixArgsObj]) (fun q => by
          rw [show gC.2.refs = [p] from rfl]
          by_cases h : q = p
          · subst h; decide
          · simp [Ne.symm h])) <|
    .nil _

/-- **The first code at its one execution**: from the application's
entry, the two allocations' 48 bytes budgeted, returning `g`. -/
def spec₁ : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = [box 0] ∧ V = V₀ ∧ rd = rd₀ ∧ io = io₁ ∧
    out = .ok (gA, s₆.view, rdB)
  bound _ _ := 48

/-! ### The second code: exchange `p`'s word -/

/-- The second code's entry view: `g` freed. -/
abbrev V₄ : AllocView := s₆.view.freeObj gA

theorem V₄_p : V₄.heap p = some gS := by
  simp [AllocView.freeObj, LeanHeap.erase, s₆, s₅, s₄, s₃, AllocView.publish, Va]
  exact ⟨by decide, fun h => absurd h (by decide)⟩

def rdC : ByteReader := writeBytes rdB p gS3.encode

/-- After the exchange: `p` holds `lean_box(1)`. -/
def c₁ : CallState :=
  ⟨{ V₄ with heap := V₄.heap.set p gS3 }, rdC,
    fun q => argRefs [p, box 0] q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    [], []⟩

/-- `lean_st_ref_swap(p, 3)` on the single-threaded path. -/
theorem effect₂ : RefSwapEffect A (fun _ => False) .swap (CallState.entry [p, box 0] V₄ rdB) p c₁ :=
  ⟨gS, 16, 1, 3, rdC, .root (.inl (by decide)), V₄_p, rfl, ⟨by decide, by decide⟩,
    .inr (by decide), fun q => by rw [refs3]; exact Nat.zero_le _,
    by have := writeBytes_writesOnly rdB p gS3.encode
       rwa [show gS3.encode.length = gS.extent by decide] at this,
    ObjAt.of_encode (o := gS3) (by rw [show gS3.extent = 16 by decide]; decide) (by decide)
      (by decide) (writeBytes_bytesAt _ _ _),
    rfl⟩

theorem held_c₁ : c₁.held = resultRefs p := funext fun q => by
  show argRefs [p, box 0] q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q =
    resultRefs p q
  rw [gS_refs, refs3]
  simp only [List.count_nil, Nat.add_zero, Nat.sub_zero]
  by_cases h : q = p
  · subst h; decide
  · have h0 : resultRefs p q = 0 := by simp [resultRefs, h]
    rw [h0]; unfold argRefs; split
    · rfl
    · next hs =>
      have : q ≠ box 0 := fun e => hs (e ▸ box_isScalar 0)
      simp [Ne.symm h, Ne.symm this]

def io₂ : ICallObs := ⟨[.refSwap .swap p c₁], none⟩

/-- **The second code at its one execution**: from its entry on `p` and
`lean_box(0)`, the exchange, returning `p`. -/
def spec₂ : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = [p, box 0] ∧ V = V₄ ∧ rd = rdB ∧ io = io₂ ∧
    out = .ok (p, c₁.view, rdC)

def specs : CodeSpecs := fun fn =>
  if fn = 0x7000 then some spec₁ else if fn = 0x8000 then some spec₂ else none

theorem legal₁ {E : RuntimeEnv A} (hE : E.Fresh p 16 ∧ E.Fresh gA 32) (xs : List Nat)
    (V : AllocView) (rd : ByteReader) : spec₁.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨trivial, fun _ h => nomatch h⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, s₆, run₁ hE, rfl, rfl, held₆, by decide, rfl⟩, by decide⟩

theorem legal₂ (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    spec₂.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨trivial, fun _ h => nomatch h⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, c₁, .refSwap effect₂ (.nil _), rfl, rfl, held_c₁, rfl, rfl⟩, by decide⟩

theorem legalLaidX {E : RuntimeEnv A} (hE : E.Fresh p 16 ∧ E.Fresh gA 32) :
    CodeSpecs.LegalLaidX E specs := by
  intro fn spec h args V rd _ _ _ _ _
  simp only [specs] at h
  split at h
  · cases h; exact (legal₁ hE args V rd).legalX
  · split at h
    · cases h; exact (legal₂ E args V rd).legalX
    · cases h

theorem hSG : ∀ fn spec, specs fn = some spec → ∀ q, spec.globals q → R q := by
  intro fn spec h q hq
  simp only [specs] at h
  split at h
  · cases h; exact hq
  · split at h
    · cases h; exact hq
    · cases h

theorem hle₂ : ∀ o, (CallState.entry [p, box 0] V₄ rdB).view.heap p = some o →
    ∀ o', c₁.view.heap p = some o' → ∀ a, o.2.refs.count a ≤ o'.2.refs.count a :=
  fun o ho _ _ a => by
    obtain rfl : o = gS := Option.some.inj (ho.symm.trans V₄_p)
    rw [gS_refs]; exact Nat.zero_le _

/-- **The Kept device**: the first code exchanges nothing; the second's
one exchange, of `p`'s scalar word, takes no edge out of it
(`CodeSpecs.swapsKeepKept_of_refs`). -/
theorem keepsKept : CodeSpecs.SwapsKeepKept (A := A) specs B L [] := by
  refine CodeSpecs.swapsKeepKept_of_refs fun fn spec h args V rd io out hx => ?_
  simp only [specs] at h
  split at h
  · cases h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    trivial
  · split at h
    · cases h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
      exact ⟨⟨effect₂, hle₂⟩, trivial⟩
    · cases h

/-! ### The application -/

/-- The release of the persistent `f` after the first code's return
writes nothing. -/
theorem decf : DecRef 0x80 s₆.view rdB (.ok (s₆.view, rdB)) :=
  ⟨fP, by simp [s₆, s₅, s₄, s₃, AllocView.publish, Va, V₀, LeanHeap.ofList, fl]; rfl, by
    rw [show decRef fP.1.rc = some 0 by decide]
    exact (ite_eq_left_of_eq_true _ _ (eq_true (by decide : (0 : Int) = fP.1.rc))).mpr ⟨rfl, rfl⟩⟩

theorem s₆_g : s₆.view.heap gA = some (gC.1, .closure 0x8000 2 [p]) := by
  simp [s₆, AllocView.publish]; rfl

/-- **The over-application**: `f`'s code on the first argument, `f`
released, then `g` on the second: released (freed, exclusive) and its
code called on `p` and the second argument. -/
theorem apply (E : RuntimeEnv A) :
    Apply specs E 0x80 [box 0, box 0] V₀ rd₀ (.ok (p, c₁.view, rdC)) := by
  refine ⟨by simp, ?_⟩
  have ho : V₀.heap 0x80 = some (fP.1, .closure 0x7000 1 []) := rfl
  have hc : applyCase ([] : List Nat).length 1 [box 0, box 0].length = .over false := by decide
  show ApplyAux specs E (2 + 1) 0x80 [box 0, box 0] V₀ rd₀ _
  rw [applyAux_closure ho (by decide), hc]
  refine ⟨spec₁, rfl, 0, V₀, rd₀, ?_, trivial,
    .inr ⟨gA, s₆.view, rdB, s₆.view, rdB, ⟨io₁, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩⟩
  · simp only [OverCall, Bool.false_eq_true, ite_false]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), show (ObjBody.closure 0x7000 1 []).refs = [] by decide]
    exact IncEach.nil _ _
  · simp only [OverReturn, Bool.false_eq_true, ite_false]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    exact decf
  · have hc₂ : applyCase [p].length 2 [box 0].length = .exact := by decide
    show ApplyAux specs E (1 + 1) gA [box 0] s₆.view rdB _
    rw [applyAux_closure s₆_g (by decide), hc₂]
    refine ⟨spec₂, rfl, V₄, rdB, ⟨gC.1, 0x8000, 2, [p], s₆_g, ?_⟩, trivial,
      ⟨io₂, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show gC.1.rc = 1 from rfl))]
    exact ⟨_, 32, s₆_g, by rw [← gC_extent]; exact List.mem_cons_self, rfl, fun _ _ => rfl⟩

theorem not_ref_k : ¬ IsRefAt V₀.heap 0x40 := fun ⟨_, _, _, h⟩ => by
  rw [show V₀.heap 0x40 = some kO from rfl] at h
  simp [kO] at h

theorem absent : V₀.heap p = none := by
  cases h : V₀.heap p with
  | none => rfl
  | some o => rcases V₀_heap h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- **Test (a)**: the over-application keeps the cut frame
(`Apply.globalFrame_cut`, every premise discharged, over a nonempty
ledger with a kept target): the ref `p` the second code exchanges is
absent at the application's entry, a ref at the second code's entry,
holding `lean_box(1)` at the return; `k`, reached by the reference
outside, keeps its shape.

Conditional on `hE`: whether the blocks at `p` and `g` are fresh is a
property of the allocator environment `E`, not of the fixture's view. -/
theorem test_a (E : RuntimeEnv A) (hE : E.Fresh p 16 ∧ E.Fresh gA 32) :
    Apply specs E 0x80 [box 0, box 0] V₀ rd₀ (.ok (p, c₁.view, rdC)) ∧
      GlobalFrameCut (IsRefAt V₀.heap) ext L [] V₀ rd₀ c₁.view rdC ∧
      V₀.heap p = none ∧ V₄.heap p = some gS ∧ c₁.view.heap p = some gS3 ∧
      SameShape V₀.heap c₁.view.heap 0x40 := by
  have hf := Apply.globalFrame_cut (R := R) (legalLaidX hE)
    (RuntimeEnv.packable_of_le E (by decide)) hSG (fun _ h => h.elim) (fun _ => Nat.zero_le _)
    (by decide) readsLaid inv (UntrackedSkips.nil _) (rcRange_of_wf wf) (reads _) keepsKept
    (apply E)
  refine ⟨apply E, hf, absent, V₄_p, by simp [c₁, LeanHeap.set], hf.shape 0x40 (.root (by decide))
    not_ref_k⟩

end OverFresh

end LeanObjectModelTests.RefSTThunk
