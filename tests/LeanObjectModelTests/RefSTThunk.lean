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
  ref absent at the forcing's entry.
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
cleared view, the block at `p` fresh in the environment (`E.Fresh`),
with the allocation's budget of 16 bytes. -/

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
it kept (`RefSwapKeepsKept` at the actual swap). -/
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

end LeanObjectModelTests.RefSTThunk
