/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefSTThunk

/-!
# Cached gets asking each premise only where it is used (THUNK-GLOBAL-W)

Tests of `LeanObjectModel/ThunkGlobalW.lean`.

- **`Hit`, a cache hit where the premises are not available**: a forced
  thunk, whose value is a string at count 1, and a table whose one code
  declares every address a global. At the get's entry the codes' globals
  are not among the roots (`not_hSG`), the base exceeds what is held
  outside (`not_hB`), the thunk is not a root (`not_hRt`), and, for one
  reserved list, the layout fails (`not_hW`). So no old name applies there.
  The `W` forms do, and their gated premise `hU` is discharged because the
  thunk is forced:
  - `lean_thunk_get`'s frames (merged, with exchanges, cut) hold even at
    the reserved list where the layout fails;
  - `lean_thunk_get_own`'s frames hold from the layout and `CallGlobal`
    alone, the whole `GlobalFrame` included, while the value's count moves
    from 1 to 2;
  - a string the caller holds apart from the thunk, protected off it,
    keeps its shape, read off the full and cut `W` frames of each get.
  - at a second entry, with one root, a one-entry ledger and a deletion
    of an empty address, neither `CallGlobal` (`not_hC`) nor `CallReads`
    (`not_hR`) holds; `lean_thunk_get`'s full and cut `W` frames still do,
    the string's shape read off each (`test_hit_get`).
- **`Miss`, the unforced case**: `RefSTThunk`'s `KeptAcross`, whose owned
  get forces the thunk through a code exchanging its global ref:
  `ThunkGetOwn.globalFrame_cutW` with `hU` discharged by the old name's
  premises, the Kept device among them.
-/

namespace LeanObjectModelTests.ThunkGlobalW

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallGlobal (rcRange_of_wf)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A cache hit where the premises are not available (`Hit`) -/

namespace Hit

/-- The forced thunk `t` (`0xC0`), its value the string at `0x40`. -/
def tO : Obj := (thunkHdr, .sealed .thunk 24 [0x40, 0])

def fl : List (Nat × Obj) := [(0x40, strObj 1), (0xC0, tO), (0x100, strObj 1)]

def V : AllocView :=
  ⟨.ofList fl, [], [(0x40, (strObj 1).extent), (0xC0, 24), (0x100, (strObj 1).extent)]⟩

def rd : ByteReader := readerOf fl

theorem V_heap {c : Nat} {o : Obj} (h : V.heap c = some o) :
    (c = 0x40 ∧ o = strObj 1) ∨ (c = 0xC0 ∧ o = tO) ∨ (c = 0x100 ∧ o = strObj 1) := by
  simp only [V, fl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem V_C0 : V.heap 0xC0 = some (thunkHdr, .sealed .thunk 24 [0x40, 0]) := rfl

theorem V_40 : V.heap 0x40 = some (strObj 1) := rfl

theorem wf : V.WF A rd := by
  have hok : HeapListOK A fl := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases V_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

/-- The references outside: the caller's to `t` and to the string `s`
(`0x100`), held apart from the thunk. -/
def ext : Nat → Nat := heldOf [(0xC0, 1), (0x100, 1)]

/-- No roots: the thunk is not one. -/
abbrev R : Nat → Prop := fun _ => False

/-- A base of 1 at every address, above what is held outside. -/
def B : Nat → Nat := fun _ => 1

/-- A code declaring every address a global, with no execution. -/
def gSpec : CodeSpec where
  Pre _ _ _ := True
  Exec _ _ _ _ _ := False
  globals _ := True

def S : CodeSpecs := fun fn => if fn = 0x7000 then some gSpec else none

/-- **The codes' globals are not among the roots.** -/
theorem not_hSG : ¬ ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q :=
  fun h => h 0x7000 gSpec rfl 0 trivial

/-- **The base exceeds what is held outside**, at the value. -/
theorem not_hB : ¬ ∀ q, B q ≤ ext q := fun h => absurd (h 0x40) (by decide)

/-- **The thunk is not a root.** -/
theorem not_hRt : ¬ R 0xC0 := id

theorem storage {G : Nat → Prop} : DropStorage V G := fun c _ o ho _ => by
  rcases V_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨show (0x40, (strObj 1).extent) ∈ V.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩
  · exact ⟨show (0x100, (strObj 1).extent) ∈ V.blocks by decide, by unfold Packable; decide⟩

/-- The layout, with no reserved block. -/
theorem hW : (CallState.entry [] V rd).ReadsLaid A R [] :=
  CallState.ReadsLaid.of_laid (resv := []) wf.laid storage (fun _ h => by cases h)
    fun _ h => by cases h

/-- A reserved block that is not pending. -/
abbrev resvBad : List (Nat × Nat) := [(0x200, 16)]

/-- **The layout fails at `resvBad`**: its block is not pending. -/
theorem not_hW : ¬ (CallState.entry [] V rd).ReadsLaid A R resvBad := fun h => by
  have := (h.reserved (0x200, 16) List.mem_cons_self).1
  simp [CallState.entry, V] at this

theorem inv : GlobalInv V ext ([] ++ []) [] :=
  ⟨globalCount_of_check (l := fl) (by decide), fun _ h => nomatch h⟩

theorem hC : CallGlobal ext [] [] (CallState.entry [] V rd) [] :=
  CallGlobal.entry_laid hW (inv.congr_held fun q => by
    show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) (UntrackedSkips.nil _)
    (rcRange_of_wf wf)

/-- The thunk is forced: no lookup at `[0, c]`. -/
theorem forced {hdr : ObjHdr} {size c : Nat}
    (h : V.heap 0xC0 = some (hdr, .sealed .thunk size [0, c])) : False := by
  rw [V_C0] at h; simp at h

/-- `lean_thunk_get` of the forced thunk: its value, nothing written. -/
theorem getAny (E : RuntimeEnv A) : ThunkGetAny S E 0xC0 V rd (.ok (0x40, V, rd)) := by
  refine ⟨thunkHdr, 24, 0x40, 0, V_C0, ?_⟩
  simp only [show (0x40 : Nat) ≠ 0 by decide, ite_false]
  exact ⟨_, 24, 0, V_C0, by decide, rfl, rfl⟩

/-- The owned view: the value retained for the caller. -/
abbrev Vo : AllocView := { V with heap := V.heap.setRc 0x40 2 }

def rdo : ByteReader := writeBytes rd 0x40 (rcBytes 2)

/-- `lean_thunk_get_own` of the forced thunk: the value read, then its
increment, to count 2. -/
theorem getOwn (E : RuntimeEnv A) : ThunkGetOwn S E 0xC0 V rd (.ok (0x40, Vo, rdo)) := by
  refine ⟨V, rd, getAny E, ?_⟩
  simp only [Inc, show ¬ IsScalar 0x40 by decide, ite_false]
  refine ⟨strObj 1, V_40, by rfl, fun x hx => writeBytes_writesOnly rd 0x40 _ x
    (by simpa [rcBytes] using hx), ?_⟩
  show BytesAt _ _ (rcBytes (incRefN 1 1))
  rw [show incRefN 1 1 = 2 by decide]; exact writeBytes_bytesAt _ _ _

/-- The string `s` the caller holds apart from the thunk: a root of the
part off the thunk, cut or not, and not a ref. -/
theorem prot : GlobalProtectedOff 0xC0 ext [] V.heap 0x100 := .root ⟨by decide, by decide⟩

theorem protCut : GlobalProtectedOffCut (IsRefAt V.heap) 0xC0 ext [] V.heap 0x100 :=
  .root ⟨by decide, by decide⟩

theorem not_ref : ¬ IsRefAt V.heap 0x100 := fun ⟨_, _, _, h⟩ => by
  rw [show V.heap 0x100 = some (strObj 1) from rfl] at h
  simp [strObj] at h

/-- **The cache hit**: at an entry where the codes' globals are not among
the roots, the base exceeds what is held outside, the thunk is not a
root and (at `resvBad`) the layout fails, so that no old name applies,
the `W` forms hold. `lean_thunk_get`'s frames (merged, with exchanges,
cut) hold at `resvBad`. `lean_thunk_get_own`'s frames hold from the layout
and `CallGlobal`, the whole `GlobalFrame` included, while the value's
count moves from 1 to 2. Off the thunk, the string `s` the caller holds
apart keeps its shape, read off both `lean_thunk_get` frames (full and
cut) and both `lean_thunk_get_own` frames. -/
theorem test_hit (E : RuntimeEnv A) :
    (¬ ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (¬ ∀ q, B q ≤ ext q) ∧
      ¬ R 0xC0 ∧ ¬ (CallState.entry [] V rd).ReadsLaid A R resvBad ∧
      ThunkGetAny S E 0xC0 V rd (.ok (0x40, V, rd)) ∧
      HeapFrame (GlobalProtectedOff 0xC0 ext [] V.heap) resvBad V rd V rd ∧
      HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) 0xC0 ext [] V.heap)
        resvBad V rd V rd ∧
      ThunkGetOwn S E 0xC0 V rd (.ok (0x40, Vo, rdo)) ∧
      HeapFrame (GlobalProtectedOff 0xC0 ext [] V.heap) [] V rd Vo rdo ∧
      HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) 0xC0 ext [] V.heap)
        [] V rd Vo rdo ∧
      GlobalFrame ext [] [] V rd Vo rdo ∧
      (V.heap 0x40).map (·.1.rc) = some 1 ∧ (Vo.heap 0x40).map (·.1.rc) = some 2 ∧
      GlobalProtectedOff 0xC0 ext [] V.heap 0x100 ∧ ¬ IsRefAt V.heap 0x100 ∧
      (SameShape V.heap V.heap 0x100 ∧ SameShape V.heap V.heap 0x100) ∧
      (SameShape V.heap Vo.heap 0x100 ∧ SameShape V.heap Vo.heap 0x100) := by
  have a1 := ThunkGetAny.globalFrameW (R := R) (B := B) (D := []) (K := []) (ext := ext)
    (L := []) (resv := resvBad) (fun _ _ _ h => (forced h).elim) (getAny E)
  have a2 := ThunkGetAny.globalFrame_cutW (R := R) (B := B) (D := []) (K := []) (ext := ext)
    (L := []) (resv := resvBad) (fun _ _ _ h => (forced h).elim) (getAny E)
  have o1 := ThunkGetOwn.globalFrameW (B := B) hW hC (fun _ _ _ h => (forced h).elim) (getOwn E)
  have o2 := ThunkGetOwn.globalFrame_cutW (B := B) hW hC (fun _ _ _ h => (forced h).elim)
    (getOwn E)
  refine ⟨not_hSG, not_hB, not_hRt, not_hW, getAny E, a1, a2, getOwn E, o1, o2, ?_, rfl, ?_,
    prot, not_ref, ⟨a1.shape _ prot, a2.shape _ protCut not_ref⟩,
    ⟨o1.shape _ prot, o2.shape _ protCut not_ref⟩⟩
  · exact (ThunkGetOwn.globalFrame_inv_cutW (B := B) hW inv (UntrackedSkips.nil _)
      (rcRange_of_wf wf) (fun _ _ _ h => (forced h).elim) (getOwn E)).2 _ _ _ _ V_C0 (by decide)
  · simp [LeanHeap.setRc, V_40, strObj]

/-- The `X` and `_inv` forms at the same hit (every one discharged by the
thunk being forced). -/
theorem test_hit_forms (E : RuntimeEnv A) :
    HeapFrame (GlobalProtectedOff 0xC0 ext [] V.heap) resvBad V rd V rd ∧
      HeapFrame (GlobalProtectedOff 0xC0 ext [] V.heap) [] V rd Vo rdo ∧
      GlobalFrame ext [] [] V rd Vo rdo ∧ GlobalFrame ext [] [] V rd Vo rdo :=
  ⟨ThunkGetAny.globalFrameXW (R := R) (B := B) (D := []) (K := []) (ext := ext)
      (L := []) (resv := resvBad) (fun _ _ _ h => (forced h).elim) (getAny E),
    ThunkGetOwn.globalFrameXW (B := B) hW hC (fun _ _ _ h => (forced h).elim) (getOwn E),
    (ThunkGetOwn.globalFrame_invW (B := B) hW inv (UntrackedSkips.nil _)
      (rcRange_of_wf wf) (fun _ _ _ h => (forced h).elim) (getOwn E)).2 _ _ _ _ V_C0 (by decide),
    (ThunkGetOwn.globalFrame_invXW (B := B) hW inv (UntrackedSkips.nil _)
      (rcRange_of_wf wf) (fun _ _ _ h => (forced h).elim) (getOwn E)).2 _ _ _ _ V_C0 (by decide)⟩

/-! ### `lean_thunk_get` alone: `CallGlobal` and `CallReads` false

The same heap and get, at a root set, ledger and deletion list where
neither `CallGlobal` nor `CallReads` holds. `lean_thunk_get_own`'s `W`
forms use `CallGlobal` ungated, so this state is for `lean_thunk_get`
alone. -/

/-- The string `s` is the one root. -/
abbrev Rs : Nat → Prop := (· = 0x100)

/-- One ledger entry: an edge from the root `s` to the value, its
increment pending. -/
abbrev Ls : List InFlight := [.edgeInc 0x100 0x40]

/-- A deletion at an address with no object. -/
abbrev Ds : List Nat := [0x200]

/-- **`CallGlobal` fails**: its invariant needs an object at each address
being deleted, and `0x200` has none. -/
theorem not_hC : ¬ CallGlobal ext Ls Ds (CallState.entry [] V rd) [] := fun h => by
  obtain ⟨_, _, _, _, hD, _⟩ := h.inv.1
  have := hD 0x200 List.mem_cons_self
  rw [show (CallState.entry [] V rd).view.heap 0x200 = none from rfl] at this
  exact absurd this (by decide)

/-- **`CallReads` fails**: the call reads the root `s`, and the ledger
has an edge from it whose increment is pending. -/
theorem not_hR : ¬ CallReads Rs B Ls Ds (CallState.entry [] V rd) := fun h =>
  (h.cleanSource _ List.mem_cons_self 0x100 (.root (.inr rfl))).2 0x40 rfl

theorem protS : GlobalProtectedOff 0xC0 ext Ls V.heap 0x100 := .root ⟨by decide, by decide⟩

theorem protCutS : GlobalProtectedOffCut (IsRefAt V.heap) 0xC0 ext Ls V.heap 0x100 :=
  .root ⟨by decide, by decide⟩

/-- **The cache hit without `CallGlobal` or `CallReads`**: at an entry
where neither holds, `lean_thunk_get`'s full and cut `W` frames hold, and
the string `s` keeps its shape, read off each. -/
theorem test_hit_get (E : RuntimeEnv A) :
    ¬ CallGlobal ext Ls Ds (CallState.entry [] V rd) [] ∧
      ¬ CallReads Rs B Ls Ds (CallState.entry [] V rd) ∧
      HeapFrame (GlobalProtectedOff 0xC0 ext Ls V.heap) [] V rd V rd ∧
      HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) 0xC0 ext Ls V.heap)
        [] V rd V rd ∧
      SameShape V.heap V.heap 0x100 ∧ SameShape V.heap V.heap 0x100 := by
  have a1 := ThunkGetAny.globalFrameW (R := Rs) (B := B) (D := Ds) (K := []) (ext := ext)
    (L := Ls) (resv := []) (fun _ _ _ h => (forced h).elim) (getAny E)
  have a2 := ThunkGetAny.globalFrame_cutW (R := Rs) (B := B) (D := Ds) (K := []) (ext := ext)
    (L := Ls) (resv := []) (fun _ _ _ h => (forced h).elim) (getAny E)
  exact ⟨not_hC, not_hR, a1, a2, a1.shape _ protS, a2.shape _ protCutS not_ref⟩

end Hit

/-! ## The unforced case (`Miss`) -/

namespace Miss

open LeanObjectModelTests.RefSTThunk.KeptAcross

/-- **An unforced thunk's owned get**: `KeptAcross`'s, whose code
exchanges its global ref `q`, the gated premise `hU` discharged by the old
name's premises (the Kept device among them), with the old name's
conclusion. -/
theorem test_miss (E : RuntimeEnv A) :
    HeapFrameCut (IsRefAt V₀.heap) (GlobalProtectedOffCut (IsRefAt V₀.heap) 0xC0 ext L V₀.heap)
      [] V₀ rd₀ V' rd' :=
  ThunkGetOwn.globalFrame_cutW readsLaid callGlobal
    (fun _ _ _ _ => ⟨legalLaidX E, RuntimeEnv.packable_of_le E (by decide), hSG,
      by rintro g (rfl | rfl) <;> decide, hB, keepsKept, .inl rfl, reads _, keptOff⟩) (getOwn E)

end Miss

end LeanObjectModelTests.ThunkGlobalW
